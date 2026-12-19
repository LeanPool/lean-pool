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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice074

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  24143).take 381) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows)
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 24064 79 381
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength047
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows_length,
        Nat.reduceAdd] using
        (show 79 + 381 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  35581).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 35328 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength069
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 24143).take 381)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 35581).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  24524).take 446) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 24064 460 446
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength047
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows_length,
        Nat.reduceAdd] using
        (show 460 + 446 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  36093).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 35840 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength070
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 958
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 24524).take 446)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 36093).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 958) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  24970).take 484) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 24576 394 484
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength048
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows_length,
        Nat.reduceAdd] using
        (show 394 + 484 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  36605).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 36352 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength071
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 24970).take 484)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 36605).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  25454).take 484) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 25088 366 484
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength049
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows_length,
        Nat.reduceAdd] using
        (show 366 + 484 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  37117).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 36864 253 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength072
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows_length,
        Nat.reduceAdd] using
        (show 253 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 25454).take 484)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 37117).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 996) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  25938).take 507) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 25600 338 507
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength050
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows_length,
        Nat.reduceAdd] using
        (show 338 + 507 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  37629).take 505) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 37376 253 505
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength073
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows_length,
        Nat.reduceAdd] using
        (show 253 + 505 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 25938).take 507)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 37629).take 505) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  26445).take 409) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 26112 333 409
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength051
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows_length,
        Nat.reduceAdd] using
        (show 333 + 409 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  38134).take 503) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 37888 246 503
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength074
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows_length,
        Nat.reduceAdd] using
        (show 246 + 503 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 912
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 26445).take 409)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 38134).take 503) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 912) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  26854).take 472) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 26624 230 472
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength052
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows_length,
        Nat.reduceAdd] using
        (show 230 + 472 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  38637).take 509) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 38400 237 509
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength075
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows_length,
        Nat.reduceAdd] using
        (show 237 + 509 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 981
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 26854).take 472)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 38637).take 509) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 981) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  27326).take 476) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 27136 190 476
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength053
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows_length,
        Nat.reduceAdd] using
        (show 190 + 476 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  39146).take 511) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 38912 234 511
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength076
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows_length,
        Nat.reduceAdd] using
        (show 234 + 511 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 27326).take 476)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 39146).take 511) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 987) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077
end
