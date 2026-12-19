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
namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice086

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  33067).take 310) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 32768 299 310
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength064
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows_length,
        Nat.reduceAdd] using
        (show 299 + 310 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  44032).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 44032 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength086
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 822
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 33067).take 310)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 44032).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 822) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice086

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice087

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  33377).take 401) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 33280 97 401
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength065
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows_length,
        Nat.reduceAdd] using
        (show 97 + 401 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  44544).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 44544 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength087
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 913
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 33377).take 401)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 44544).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 913) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice087

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice088

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  33778).take 412) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 33280 498 412
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength065
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows_length,
        Nat.reduceAdd] using
        (show 498 + 412 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  45056).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 45056 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength088
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 33778).take 412)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 45056).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 924) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice088

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice089

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  34190).take 356) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 33792 398 356
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength066
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows_length,
        Nat.reduceAdd] using
        (show 398 + 356 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  45568).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 45568 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength089
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 868
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 34190).take 356)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 45568).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 868) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice089

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice090

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  34546).take 358) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 34304 242 358
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength067
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows_length,
        Nat.reduceAdd] using
        (show 242 + 358 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  46080).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 46080 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength090
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 870
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 34546).take 358)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 46080).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 870) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice090

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice091

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  34904).take 354) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 34816 88 354
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength068
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows_length,
        Nat.reduceAdd] using
        (show 88 + 354 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  46592).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 46592 0 512
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength091
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 866
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 34904).take 354)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 46592).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 866) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice091

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice092

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  35258).take 426) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) 34816 442 426
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength068
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows_length,
        Nat.reduceAdd] using
        (show 442 + 426 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  47104).take 494) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) 47104 0 494
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength092
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows_length,
        Nat.reduceAdd] using
        (show 0 + 494 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 920
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 35258).take 426)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 47104).take 494) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 920) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice092

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001Slice093

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop
  35684).take 229) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows) ([]) 35328 356 229
      EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.prefixLength069
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows_length,
        Nat.reduceAdd] using
        (show 356 + 229 ≤ 585 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop
  47598).take 271) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows)
      (EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows) ([]) 47104 494 271
      EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.prefixLength092
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows_length,
        EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows_length,
        Nat.reduceAdd] using
        (show 494 + 271 ≤ 765 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 500
    ((EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.drop 35684).take 229)
      ((EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.drop 47598).take 271) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 500) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge09Part0001Slice093
end
