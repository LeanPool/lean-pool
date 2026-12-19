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

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice062

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  24259).take 449) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 24064 195 449
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength047
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows_length,
        Nat.reduceAdd] using
        (show 195 + 449 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  31744).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 31744 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength062
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 961
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 24259).take 449)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 31744).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 961) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice062

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice063

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  24708).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 24576 132 512
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength048
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows_length,
        Nat.reduceAdd] using
        (show 132 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  32256).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 32256 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength063
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 24708).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 32256).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice063

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice064

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  25220).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 25088 132 512
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength049
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows_length,
        Nat.reduceAdd] using
        (show 132 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  32768).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 32768 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength064
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 25220).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 32768).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice064

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice065

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  25732).take 481) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 25600 132 481
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength050
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows_length,
        Nat.reduceAdd] using
        (show 132 + 481 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  33280).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 33280 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength065
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 25732).take 481)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 33280).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice065

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice066

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  26213).take 289) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 26112 101 289
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength051
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows_length,
        Nat.reduceAdd] using
        (show 101 + 289 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  33792).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 33792 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength066
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 801
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 26213).take 289)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 33792).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 801) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice066

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice067

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  26502).take 360) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 26112 390 360
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength051
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows_length,
        Nat.reduceAdd] using
        (show 390 + 360 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  34304).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 34304 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength067
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 872
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 26502).take 360)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 34304).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 872) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice067

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice068

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  26862).take 423) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 26624 238 423
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength052
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows_length,
        Nat.reduceAdd] using
        (show 238 + 423 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  34816).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 34816 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength068
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 26862).take 423)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 34816).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 935) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice068

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice069

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  27285).take 277) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 27136 149 277
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength053
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows_length,
        Nat.reduceAdd] using
        (show 149 + 277 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  35328).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 35328 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength069
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 789
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 27285).take 277)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 35328).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 789) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice069
end
