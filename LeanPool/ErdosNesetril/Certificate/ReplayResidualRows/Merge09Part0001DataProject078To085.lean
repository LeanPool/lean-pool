/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice071

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice078

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  30341).take 381) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 30208 133 381
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength059
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows_length,
        Nat.reduceAdd] using
        (show 133 + 381 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  39936).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 39936 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength078
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 30341).take 381)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 39936).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice078

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice079

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  30722).take 297) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 30720 2 297
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength060
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows_length,
        Nat.reduceAdd] using
        (show 2 + 297 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  40448).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 40448 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength079
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 809
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 30722).take 297)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 40448).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 809) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice079

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice080

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  31019).take 366) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 30720 299 366
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength060
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows_length,
        Nat.reduceAdd] using
        (show 299 + 366 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  40960).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 40960 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength080
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 878
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 31019).take 366)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 40960).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 878) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice080

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice081

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  31385).take 340) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 31232 153 340
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength061
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows_length,
        Nat.reduceAdd] using
        (show 153 + 340 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  41472).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 41472 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength081
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 852
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 31385).take 340)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 41472).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 852) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice081

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice082

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  31725).take 416) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 31232 493 416
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength061
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows_length,
        Nat.reduceAdd] using
        (show 493 + 416 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  41984).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 41984 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength082
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 928
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 31725).take 416)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 41984).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 928) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice082

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice083

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  32141).take 329) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 31744 397 329
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength062
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows_length,
        Nat.reduceAdd] using
        (show 397 + 329 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  42496).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 42496 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength083
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 841
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 32141).take 329)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 42496).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 841) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice083

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice084

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  32470).take 282) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 32256 214 282
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength063
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows_length,
        Nat.reduceAdd] using
        (show 214 + 282 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  43008).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 43008 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength084
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 794
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 32470).take 282)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 43008).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 794) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice084

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice085

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  32752).take 315) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 32256 496 315
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength063
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows_length,
        Nat.reduceAdd] using
        (show 496 + 315 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  43520).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 43520 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength085
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 827
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 32752).take 315)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 43520).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 827) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice085
end
