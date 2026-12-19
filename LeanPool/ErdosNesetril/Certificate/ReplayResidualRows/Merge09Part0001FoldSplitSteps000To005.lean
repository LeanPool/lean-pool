/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice007
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0003Slice083
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps022To029

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.Merge09Part0001DataProject014To021 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 6479).take 412)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 7168).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    6479).take 412) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 6144 335 412
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength012
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows_length,
          Nat.reduceAdd] using
          (show 335 + 412 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    7168).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 7168 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength014
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 967
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 6891).take 455)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 7680).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    6891).take 455) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 6656 235 455
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength013
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows_length,
          Nat.reduceAdd] using
          (show 235 + 455 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    7680).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 7680 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength015
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 967) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 7346).take 423)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 8192).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    7346).take 423) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 7168 178 423
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength014
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows_length,
          Nat.reduceAdd] using
          (show 178 + 423 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    8192).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 8192 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength016
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 7769).take 447)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 8704).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    7769).take 447) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 7680 89 447
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength015
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows_length,
          Nat.reduceAdd] using
          (show 89 + 447 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    8704).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 8704 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength017
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 8216).take 371)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 9216).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    8216).take 371) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 8192 24 371
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength016
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows_length,
          Nat.reduceAdd] using
          (show 24 + 371 ≤ 512 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    9216).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 9216 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength018
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 916
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 8587).take 404)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 9728).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    8587).take 404) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 8192 395 404
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength016
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows_length,
          Nat.reduceAdd] using
          (show 395 + 404 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    9728).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 9728 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength019
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 916) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 970
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 8991).take 458)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 10240).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    8991).take 458) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 8704 287 458
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength017
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows_length,
          Nat.reduceAdd] using
          (show 287 + 458 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    10240).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 10240 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength020
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 970) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 940
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 9449).take 428)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 10752).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    9449).take 428) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 9216 233 428
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength018
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows_length,
          Nat.reduceAdd] using
          (show 233 + 428 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    10752).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 10752 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength021
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 940) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001DataProject006To013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 962
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 2944).take 450)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 3072).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    2944).take 450) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 2560 384 450
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength005
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows_length,
          Nat.reduceAdd] using
          (show 384 + 450 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    3072).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 3072 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength006
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 962) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 906
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 3394).take 394)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 3584).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    3394).take 394) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 3072 322 394
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength006
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows_length,
          Nat.reduceAdd] using
          (show 322 + 394 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    3584).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 3584 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength007
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 906) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 3788).take 422)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 4096).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    3788).take 422) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 3584 204 422
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength007
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows_length,
          Nat.reduceAdd] using
          (show 204 + 422 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    4096).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 4096 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength008
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 951
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 4210).take 439)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 4608).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    4210).take 439) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 4096 114 439
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength008
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows_length,
          Nat.reduceAdd] using
          (show 114 + 439 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    4608).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 4608 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength009
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 951) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 4649).take 475)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 5120).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    4649).take 475) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 4608 41 475
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength009
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows_length,
          Nat.reduceAdd] using
          (show 41 + 475 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    5120).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 5120 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength010
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 992
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 5124).take 480)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 5632).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    5124).take 480) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 5120 4 480
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength010
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows_length,
          Nat.reduceAdd] using
          (show 4 + 480 ≤ 512 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    5632).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 5632 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength011
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 992) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 5604).take 422)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 6144).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    5604).take 422) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 5120 484 422
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength010
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows_length,
          Nat.reduceAdd] using
          (show 484 + 422 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    6144).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 6144 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength012
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 934) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 6026).take 453)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 6656).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    6026).take 453) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 5632 394 453
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength011
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows_length,
          Nat.reduceAdd] using
          (show 394 + 453 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    6656).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 6656 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength013
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001DataProject000To005 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 0).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 0).take 512) = rows
      := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 0).take
    512) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow ([])
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 0 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength000
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 0).take
    512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow ([])
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 0 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength000
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 512).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 512).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 512).take
    512) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 512 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength001
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    512).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 512 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength001
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1021
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 1024).take 509)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 1024).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    1024).take 509) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 1024 0 509
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength002
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows_length,
          Nat.reduceAdd] using
          (show 0 + 509 ≤ 512 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    1024).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 1024 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength002
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1021) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 1533).take 508)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 1536).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    1533).take 508) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 1024 509 508
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength002
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows_length,
          Nat.reduceAdd] using
          (show 509 + 508 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    1536).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 1536 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength003
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 984
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 2041).take 472)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 2048).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    2041).take 472) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 1536 505 472
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength003
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows_length,
          Nat.reduceAdd] using
          (show 505 + 472 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    2048).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 2048 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength004
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 984) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 2513).take 431)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 2560).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
    2513).take 431) = leftDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows, leftDataWindow,
      List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 2048 465 431
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength004
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows_length,
          EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows_length,
          Nat.reduceAdd] using
          (show 465 + 431 ≤ 1024 from by decide))
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
    2560).take 512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows)
        (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 2560 0 512
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength005
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps000To005 -/
section
/- EN.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps014To021 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit


theorem foldAt021 :
    prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 21)
      (leftInput.drop 9449) (rightInput.drop 10752) = rows := by
  change prefix021 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((428, 512) :: schedule.drop 22) (leftInput.drop 9449) (rightInput.drop 10752) = rows
  exact attachCheckedSlice leftInput rightInput prefix021
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021.rows rows
    9449 10752 428 512 9877 11264 (schedule.drop 22) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021.checked)
    foldAt022

theorem foldAt020 :
    prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 20)
      (leftInput.drop 8991) (rightInput.drop 10240) = rows := by
  change prefix020 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((458, 512) :: schedule.drop 21) (leftInput.drop 8991) (rightInput.drop 10240) = rows
  exact attachCheckedSlice leftInput rightInput prefix020
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020.rows rows
    8991 10240 458 512 9449 10752 (schedule.drop 21) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020.checked)
    foldAt021

theorem foldAt019 :
    prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 19)
      (leftInput.drop 8587) (rightInput.drop 9728) = rows := by
  change prefix019 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((404, 512) :: schedule.drop 20) (leftInput.drop 8587) (rightInput.drop 9728) = rows
  exact attachCheckedSlice leftInput rightInput prefix019
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019.rows rows
    8587 9728 404 512 8991 10240 (schedule.drop 20) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019.checked)
    foldAt020

theorem foldAt018 :
    prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 18)
      (leftInput.drop 8216) (rightInput.drop 9216) = rows := by
  change prefix018 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((371, 512) :: schedule.drop 19) (leftInput.drop 8216) (rightInput.drop 9216) = rows
  exact attachCheckedSlice leftInput rightInput prefix018
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018.rows rows
    8216 9216 371 512 8587 9728 (schedule.drop 19) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018.checked)
    foldAt019

theorem foldAt017 :
    prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 17)
      (leftInput.drop 7769) (rightInput.drop 8704) = rows := by
  change prefix017 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((447, 512) :: schedule.drop 18) (leftInput.drop 7769) (rightInput.drop 8704) = rows
  exact attachCheckedSlice leftInput rightInput prefix017
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017.rows rows
    7769 8704 447 512 8216 9216 (schedule.drop 18) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017.checked)
    foldAt018

theorem foldAt016 :
    prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 16)
      (leftInput.drop 7346) (rightInput.drop 8192) = rows := by
  change prefix016 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((423, 512) :: schedule.drop 17) (leftInput.drop 7346) (rightInput.drop 8192) = rows
  exact attachCheckedSlice leftInput rightInput prefix016
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016.rows rows
    7346 8192 423 512 7769 8704 (schedule.drop 17) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016.checked)
    foldAt017

theorem foldAt015 :
    prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 15)
      (leftInput.drop 6891) (rightInput.drop 7680) = rows := by
  change prefix015 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((455, 512) :: schedule.drop 16) (leftInput.drop 6891) (rightInput.drop 7680) = rows
  exact attachCheckedSlice leftInput rightInput prefix015
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015.rows rows
    6891 7680 455 512 7346 8192 (schedule.drop 16) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015.checked)
    foldAt016

theorem foldAt014 :
    prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 14)
      (leftInput.drop 6479) (rightInput.drop 7168) = rows := by
  change prefix014 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((412, 512) :: schedule.drop 15) (leftInput.drop 6479) (rightInput.drop 7168) = rows
  exact attachCheckedSlice leftInput rightInput prefix014
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014.rows rows
    6479 7168 412 512 6891 7680 (schedule.drop 15) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014.checked)
    foldAt015

end EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps006To013 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit


theorem foldAt013 :
    prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 13)
      (leftInput.drop 6026) (rightInput.drop 6656) = rows := by
  change prefix013 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((453, 512) :: schedule.drop 14) (leftInput.drop 6026) (rightInput.drop 6656) = rows
  exact attachCheckedSlice leftInput rightInput prefix013
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013.rows rows
    6026 6656 453 512 6479 7168 (schedule.drop 14) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013.checked)
    foldAt014

theorem foldAt012 :
    prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 12)
      (leftInput.drop 5604) (rightInput.drop 6144) = rows := by
  change prefix012 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((422, 512) :: schedule.drop 13) (leftInput.drop 5604) (rightInput.drop 6144) = rows
  exact attachCheckedSlice leftInput rightInput prefix012
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012.rows rows
    5604 6144 422 512 6026 6656 (schedule.drop 13) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012.checked)
    foldAt013

theorem foldAt011 :
    prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 11)
      (leftInput.drop 5124) (rightInput.drop 5632) = rows := by
  change prefix011 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((480, 512) :: schedule.drop 12) (leftInput.drop 5124) (rightInput.drop 5632) = rows
  exact attachCheckedSlice leftInput rightInput prefix011
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011.rows rows
    5124 5632 480 512 5604 6144 (schedule.drop 12) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011.checked)
    foldAt012

theorem foldAt010 :
    prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 10)
      (leftInput.drop 4649) (rightInput.drop 5120) = rows := by
  change prefix010 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((475, 512) :: schedule.drop 11) (leftInput.drop 4649) (rightInput.drop 5120) = rows
  exact attachCheckedSlice leftInput rightInput prefix010
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010.rows rows
    4649 5120 475 512 5124 5632 (schedule.drop 11) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010.checked)
    foldAt011

theorem foldAt009 :
    prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 9)
      (leftInput.drop 4210) (rightInput.drop 4608) = rows := by
  change prefix009 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((439, 512) :: schedule.drop 10) (leftInput.drop 4210) (rightInput.drop 4608) = rows
  exact attachCheckedSlice leftInput rightInput prefix009
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009.rows rows
    4210 4608 439 512 4649 5120 (schedule.drop 10) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009.checked)
    foldAt010

theorem foldAt008 :
    prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 8)
      (leftInput.drop 3788) (rightInput.drop 4096) = rows := by
  change prefix008 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((422, 512) :: schedule.drop 9) (leftInput.drop 3788) (rightInput.drop 4096) = rows
  exact attachCheckedSlice leftInput rightInput prefix008
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008.rows rows
    3788 4096 422 512 4210 4608 (schedule.drop 9) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008.checked)
    foldAt009

theorem foldAt007 :
    prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 7)
      (leftInput.drop 3394) (rightInput.drop 3584) = rows := by
  change prefix007 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((394, 512) :: schedule.drop 8) (leftInput.drop 3394) (rightInput.drop 3584) = rows
  exact attachCheckedSlice leftInput rightInput prefix007
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007.rows rows
    3394 3584 394 512 3788 4096 (schedule.drop 8) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007.checked)
    foldAt008

theorem foldAt006 :
    prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 6)
      (leftInput.drop 2944) (rightInput.drop 3072) = rows := by
  change prefix006 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((450, 512) :: schedule.drop 7) (leftInput.drop 2944) (rightInput.drop 3072) = rows
  exact attachCheckedSlice leftInput rightInput prefix006
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006.rows rows
    2944 3072 450 512 3394 3584 (schedule.drop 7) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006.checked)
    foldAt007

end EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge09Part0001FoldSplitSteps000To005 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit


theorem foldAt005 :
    prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 5)
      (leftInput.drop 2513) (rightInput.drop 2560) = rows := by
  change prefix005 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((431, 512) :: schedule.drop 6) (leftInput.drop 2513) (rightInput.drop 2560) = rows
  exact attachCheckedSlice leftInput rightInput prefix005
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005.rows rows
    2513 2560 431 512 2944 3072 (schedule.drop 6) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005.checked)
    foldAt006

theorem foldAt004 :
    prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 4)
      (leftInput.drop 2041) (rightInput.drop 2048) = rows := by
  change prefix004 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((472, 512) :: schedule.drop 5) (leftInput.drop 2041) (rightInput.drop 2048) = rows
  exact attachCheckedSlice leftInput rightInput prefix004
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004.rows rows
    2041 2048 472 512 2513 2560 (schedule.drop 5) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004.checked)
    foldAt005

theorem foldAt003 :
    prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 3)
      (leftInput.drop 1533) (rightInput.drop 1536) = rows := by
  change prefix003 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((508, 512) :: schedule.drop 4) (leftInput.drop 1533) (rightInput.drop 1536) = rows
  exact attachCheckedSlice leftInput rightInput prefix003
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003.rows rows
    1533 1536 508 512 2041 2048 (schedule.drop 4) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003.checked)
    foldAt004

theorem foldAt002 :
    prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 2)
      (leftInput.drop 1024) (rightInput.drop 1024) = rows := by
  change prefix002 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((509, 512) :: schedule.drop 3) (leftInput.drop 1024) (rightInput.drop 1024) = rows
  exact attachCheckedSlice leftInput rightInput prefix002
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002.rows rows
    1024 1024 509 512 1533 1536 (schedule.drop 3) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002.checked)
    foldAt003

theorem foldAt001 :
    prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 1)
      (leftInput.drop 512) (rightInput.drop 512) = rows := by
  change prefix001 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 2) (leftInput.drop 512) (rightInput.drop 512) = rows
  exact attachCheckedSlice leftInput rightInput prefix001
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001.rows rows
    512 512 512 512 1024 1024 (schedule.drop 2) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001.checked)
    foldAt002

theorem foldAt000 :
    prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 0)
      (leftInput.drop 0) (rightInput.drop 0) = rows := by
  change prefix000 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((512, 512) :: schedule.drop 1) (leftInput.drop 0) (rightInput.drop 0) = rows
  exact attachCheckedSlice leftInput rightInput prefix000
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000.rows rows
    0 0 512 512 512 512 (schedule.drop 1) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000.checked)
    foldAt001

end EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit
end
end
end
