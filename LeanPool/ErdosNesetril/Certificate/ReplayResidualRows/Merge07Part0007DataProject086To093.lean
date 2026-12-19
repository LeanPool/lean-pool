/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataTable
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice074

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/


@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  31617).take 449) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 31232 385 449
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength061
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows_length,
        Nat.reduceAdd] using
        (show 385 + 449 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  43453).take 442) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 43008 445 442
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength084
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows_length,
        Nat.reduceAdd] using
        (show 445 + 442 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 891
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 31617).take 449)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 43453).take 442) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 891) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  32066).take 464) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 31744 322 464
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength062
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows_length,
        Nat.reduceAdd] using
        (show 322 + 464 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  43895).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 43520 375 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength085
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows_length,
        Nat.reduceAdd] using
        (show 375 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 32066).take 464)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 43895).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  32530).take 462) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 32256 274 462
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength063
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows_length,
        Nat.reduceAdd] using
        (show 274 + 462 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  44407).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 44032 375 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength086
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows_length,
        Nat.reduceAdd] using
        (show 375 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 974
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 32530).take 462)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 44407).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 974) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  32992).take 454) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 32768 224 454
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength064
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows_length,
        Nat.reduceAdd] using
        (show 224 + 454 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  44919).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 44544 375 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength087
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows_length,
        Nat.reduceAdd] using
        (show 375 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 32992).take 454)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 44919).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  33446).take 454) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 33280 166 454
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength065
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows_length,
        Nat.reduceAdd] using
        (show 166 + 454 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  45431).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 45056 375 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength088
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows_length,
        Nat.reduceAdd] using
        (show 375 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 33446).take 454)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 45431).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 966) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  33900).take 491) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 33792 108 491
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength066
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows_length,
        Nat.reduceAdd] using
        (show 108 + 491 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  45943).take 262) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 45568 375 262
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength089
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows_length,
        Nat.reduceAdd] using
        (show 375 + 262 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 753
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 33900).take 491)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 45943).take 262) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 753) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  34391).take 487) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) ([]) 34304 87 487
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength067
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows_length,
        Nat.reduceAdd] using
        (show 87 + 487 ≤ 826 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  46205).take 382) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 46080 125 382
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength090
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows_length,
        Nat.reduceAdd] using
        (show 125 + 382 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 869
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 34391).take 487)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 46205).take 382) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 869) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  34878).take 252) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) ([]) 34816 62 252
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength068
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows_length,
        Nat.reduceAdd] using
        (show 62 + 252 ≤ 314 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  46587).take 24) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) ([]) 46080 507 24
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength090
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows_length,
        Nat.reduceAdd] using
        (show 507 + 24 ≤ 531 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 276
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 34878).take 252)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 46587).take 24) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 276) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093
end
