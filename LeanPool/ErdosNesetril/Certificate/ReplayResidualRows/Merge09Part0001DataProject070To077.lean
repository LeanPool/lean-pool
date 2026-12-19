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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice071

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice070

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  27562).take 229) = leftDataWindow := by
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
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 27136 426 229
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength053
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows_length,
        Nat.reduceAdd] using
        (show 426 + 229 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  35840).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 35840 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength070
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 741
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 27562).take 229)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 35840).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 741) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice070

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice071

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  27791).take 359) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 27648 143 359
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength054
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows_length,
        Nat.reduceAdd] using
        (show 143 + 359 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  36352).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 36352 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength071
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 871
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 27791).take 359)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 36352).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 871) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice071

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice072

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  28150).take 374) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 27648 502 374
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength054
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows_length,
        Nat.reduceAdd] using
        (show 502 + 374 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  36864).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 36864 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength072
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 886
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 28150).take 374)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 36864).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 886) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice072

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice073

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  28524).take 426) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 28160 364 426
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength055
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows_length,
        Nat.reduceAdd] using
        (show 364 + 426 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  37376).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 37376 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength073
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 938
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 28524).take 426)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 37376).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 938) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice073

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice074

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  28950).take 467) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 28672 278 467
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength056
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows_length,
        Nat.reduceAdd] using
        (show 278 + 467 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  37888).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 37888 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength074
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 28950).take 467)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 37888).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice074

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice075

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  29417).take 231) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 29184 233 231
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength057
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows_length,
        Nat.reduceAdd] using
        (show 233 + 231 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  38400).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 38400 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength075
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 743
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 29417).take 231)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 38400).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 743) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice075

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice076

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  29648).take 298) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 29184 464 298
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength057
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows_length,
        Nat.reduceAdd] using
        (show 464 + 298 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  38912).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 38912 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength076
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 810
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 29648).take 298)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 38912).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 810) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice076

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice077

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  29946).take 395) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 29696 250 395
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength058
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows_length,
        Nat.reduceAdd] using
        (show 250 + 395 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  39424).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 39424 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength077
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 907
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 29946).take 395)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 39424).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 907) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice077
end
