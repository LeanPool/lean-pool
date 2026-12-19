/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice006

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  21158).take 242) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows, leftDataWindow,
    List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 20992 166 242
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength041
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows_length,
        Nat.reduceAdd] using
        (show 166 + 242 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  31528).take 469) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 31232 296 469
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength061
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows_length,
        Nat.reduceAdd] using
        (show 296 + 469 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 711
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 21158).take 242)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 31528).take 469) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 711) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  21400).take 258) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows, leftDataWindow,
    List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 20992 408 258
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength041
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows_length,
        Nat.reduceAdd] using
        (show 408 + 258 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  31997).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 31744 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength062
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 770
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 21400).take 258)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 31997).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 770) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  21658).take 371) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows, leftDataWindow,
    List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 21504 154 371
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength042
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows_length,
        Nat.reduceAdd] using
        (show 154 + 371 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  32509).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 32256 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength063
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 21658).take 371)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 32509).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 883) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  22029).take 334) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows, leftDataWindow,
    List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 22016 13 334
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength043
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows_length,
        Nat.reduceAdd] using
        (show 13 + 334 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  33021).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 32768 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength064
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 846
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 22029).take 334)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 33021).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 846) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  22363).take 453) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows, leftDataWindow,
    List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 22016 347 453
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength043
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows_length,
        Nat.reduceAdd] using
        (show 347 + 453 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  33533).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 33280 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength065
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 22363).take 453)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 33533).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 965) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  22816).take 452) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows, leftDataWindow,
    List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 22528 288 452
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength044
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows_length,
        Nat.reduceAdd] using
        (show 288 + 452 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  34045).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 33792 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength066
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 964
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 22816).take 452)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 34045).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 964) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  23268).take 483) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows, leftDataWindow,
    List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 23040 228 483
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength045
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows_length,
        Nat.reduceAdd] using
        (show 228 + 483 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  34557).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 34304 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength067
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 995
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 23268).take 483)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 34557).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 995) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  23751).take 392) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows, leftDataWindow,
    List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 23552 199 392
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength046
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows_length,
        Nat.reduceAdd] using
        (show 199 + 392 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  35069).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 34816 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength068
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 23751).take 392)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 35069).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069
end
