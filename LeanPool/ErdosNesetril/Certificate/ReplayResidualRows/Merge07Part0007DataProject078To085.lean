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
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  27802).take 500) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 27648 154 500
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength054
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows_length,
        Nat.reduceAdd] using
        (show 154 + 500 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  39657).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 39424 233 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength077
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows_length,
        Nat.reduceAdd] using
        (show 233 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 27802).take 500)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 39657).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  28302).take 478) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 28160 142 478
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength055
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows_length,
        Nat.reduceAdd] using
        (show 142 + 478 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  40169).take 494) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 39936 233 494
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength078
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows_length,
        Nat.reduceAdd] using
        (show 233 + 494 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 972
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 28302).take 478)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 40169).take 494) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 972) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  28780).take 481) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 28672 108 481
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength056
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows_length,
        Nat.reduceAdd] using
        (show 108 + 481 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  40663).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 40448 215 512
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength079
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows_length,
        Nat.reduceAdd] using
        (show 215 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 28780).take 481)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 40663).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 993) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  29261).take 451) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 29184 77 451
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength057
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows_length,
        Nat.reduceAdd] using
        (show 77 + 451 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  41175).take 492) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 40960 215 492
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength080
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows_length,
        Nat.reduceAdd] using
        (show 215 + 492 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 29261).take 451)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 41175).take 492) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 943) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  29712).take 482) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 29696 16 482
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength058
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows_length,
        Nat.reduceAdd] using
        (show 16 + 482 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  41667).take 494) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 41472 195 494
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength081
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows_length,
        Nat.reduceAdd] using
        (show 195 + 494 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 29712).take 482)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 41667).take 494) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 976) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  30194).take 449) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 29696 498 449
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength058
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows_length,
        Nat.reduceAdd] using
        (show 498 + 449 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  42161).take 455) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 41984 177 455
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength082
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows_length,
        Nat.reduceAdd] using
        (show 177 + 455 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 30194).take 449)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 42161).take 455) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 904) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  30643).take 490) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 30208 435 490
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength059
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows_length,
        Nat.reduceAdd] using
        (show 435 + 490 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  42616).take 428) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 42496 120 428
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength083
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows_length,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows_length,
        Nat.reduceAdd] using
        (show 120 + 428 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 918
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 30643).take 490)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 42616).take 428) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 918) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
  31133).take 484) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows) 30720 413 484
      EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.prefixLength060
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows_length,
        EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows_length,
        Nat.reduceAdd] using
        (show 413 + 484 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
  43044).take 409) = rightDataWindow := by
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
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows) 43008 36 409
      EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.prefixLength084
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows_length,
        Nat.reduceAdd] using
        (show 36 + 409 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 31133).take 484)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 43044).take 409) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 893) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085
end
