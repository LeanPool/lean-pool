/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice061
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice072
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice087

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject062To069 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice062

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  30659).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 30208 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength059
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  31742).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 31232 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength061
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 30659).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 31742).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice062

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice063

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  31171).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 30720 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength060
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  32254).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 31744 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength062
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 31171).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 32254).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice063

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice064

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  31683).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 31232 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength061
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  32766).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 32256 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength063
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 31683).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 32766).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice064

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice065

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  32195).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 31744 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength062
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  33278).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 32768 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength064
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 32195).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 33278).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice065

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice066

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  32707).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 32256 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength063
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  33790).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 33280 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength065
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 32707).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 33790).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice066

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice067

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  33219).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 32768 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength064
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  34302).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 33792 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength066
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 33219).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 34302).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice067

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice068

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  33731).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 33280 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength065
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  34814).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 34304 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength067
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 33731).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 34814).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice068

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice069

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  34243).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 33792 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength066
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  35326).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 34816 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength068
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 34243).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 35326).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice069
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject070To077 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice070

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  34755).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 34304 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength067
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  35838).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 35328 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength069
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 34755).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 35838).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice070

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice071

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  35267).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 34816 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength068
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  36350).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 35840 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength070
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 35267).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 36350).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice071

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice072

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  35779).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 35328 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength069
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  36862).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 36352 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength071
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 35779).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 36862).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice072

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice073

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  36291).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 35840 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength070
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  37374).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 36864 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength072
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 36291).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 37374).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice073

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice074

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  36803).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 36352 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength071
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  37886).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 37376 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength073
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 36803).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 37886).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice074

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice075

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  37315).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 36864 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength072
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  38398).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 37888 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength074
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 37315).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 38398).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice075

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice076

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  37827).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 37376 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength073
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  38910).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 38400 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength075
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 37827).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 38910).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice076

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice077

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  38339).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 37888 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength074
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  39422).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 38912 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength076
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 38339).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 39422).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice077
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject078To085 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice078

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  38851).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 38400 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength075
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  39934).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 39424 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength077
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 38851).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 39934).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice078

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice079

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  39363).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 38912 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength076
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  40446).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 39936 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength078
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 39363).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 40446).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice079

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice080

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  39875).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 39424 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength077
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  40958).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 40448 510 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength079
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows_length,
        Nat.reduceAdd] using
        (show 510 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 39875).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 40958).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice080

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice081

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  40387).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 39936 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength078
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  41470).take 511) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 40960 510 511
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength080
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows_length,
        Nat.reduceAdd] using
        (show 510 + 511 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 40387).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 41470).take
      511) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice081

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice082

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  40899).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 40448 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength079
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  41981).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 41472 509 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength081
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows_length,
        Nat.reduceAdd] using
        (show 509 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 40899).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 41981).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice082

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  41411).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 40960 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength080
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  42493).take 511) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 41984 509 511
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength082
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows_length,
        Nat.reduceAdd] using
        (show 509 + 511 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 41411).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 42493).take
      511) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1023) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice084

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  41923).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 41472 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength081
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  43004).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 42496 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength083
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 41923).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 43004).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice084

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice085

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  42435).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 41984 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength082
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  43516).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 43008 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength084
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 42435).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 43516).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice085
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject086To093 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice086

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  42947).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 42496 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength083
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  44028).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 43520 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength085
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 42947).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 44028).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice086

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice087

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  43459).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 43008 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength084
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  44540).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 44032 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength086
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 43459).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 44540).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice087

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice088

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  43971).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 43520 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength085
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  45052).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 44544 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength087
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 43971).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 45052).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice088

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice089

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  44483).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 44032 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength086
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  45564).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 45056 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength088
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 44483).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 45564).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice089

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice090

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  44995).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 44544 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength087
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  46076).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 45568 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength089
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 44995).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 46076).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice090

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice091

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  45507).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 45056 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength088
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  46588).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 46080 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength090
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 45507).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 46588).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice091

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice092

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  46019).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 45568 451 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength089
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows_length,
        Nat.reduceAdd] using
        (show 451 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  47100).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 46592 508 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength091
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows_length,
        Nat.reduceAdd] using
        (show 508 + 512 ≤ 1024 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 46019).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 47100).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice092

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice093

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  46531).take 287) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) ([]) 46080 451 287
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength090
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows_length,
        Nat.reduceAdd] using
        (show 451 + 287 ≤ 738 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  47612).take 287) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) ([]) 47104 508 287
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength092
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows_length,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows_length,
        Nat.reduceAdd] using
        (show 508 + 287 ≤ 795 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 574
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 46531).take
      287) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 47612).take
      287) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 574) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice093
end
end
