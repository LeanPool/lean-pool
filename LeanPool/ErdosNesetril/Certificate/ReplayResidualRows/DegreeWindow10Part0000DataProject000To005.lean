/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge09Part0001DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice014
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject000To005 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice000

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512
    [] ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 0).take 512) =
      rows := by
  have leftEq : [] = leftDataWindow := by
    rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 0).take
    512) = rightDataWindow := by
    simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
      rightDataWindow, List.append_assoc, List.nil_append,
      List.append_nil, Nat.reduceAdd] using
      EN.Certificate.DataOnlyMerge.takeDropWindow ([])
        (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows)
        (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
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
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 0 0 512
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength000
        (by simpa only [List.length_append,
          EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows_length,
          Nat.reduceAdd] using
          (show 0 + 512 ≤ 512 from by decide))
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 512) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice000

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice001

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  0).take 140) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow ([])
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 0 0 140
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength000
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows_length,
        Nat.reduceAdd] using
        (show 0 + 140 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  512).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 512 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength001
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 652
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 0).take 140)
      ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 512).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 652) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice001

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice002

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  140).take 451) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow ([])
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 0 140 451
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength000
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows_length,
        Nat.reduceAdd] using
        (show 140 + 451 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  1024).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 1024 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength002
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 963
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 140).take 451)
      ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 1024).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 963) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice002

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice003

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  591).take 447) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 512 79 447
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength001
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows_length,
        Nat.reduceAdd] using
        (show 79 + 447 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  1536).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 1536 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength003
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 591).take 447)
      ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 1536).take 512) =
      rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 959) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice003

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice004

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  1038).take 506) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 1024 14 506
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength002
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows_length,
        Nat.reduceAdd] using
        (show 14 + 506 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  2048).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 2048 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength004
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1018
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 1038).take
      506) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 2048).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1018) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice004

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice005

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  1544).take 497) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 1536 8 497
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength003
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows_length,
        Nat.reduceAdd] using
        (show 8 + 497 ≤ 512 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  2560).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 2560 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength005
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1009
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 1544).take
      497) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 2560).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1009) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice005
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject006To013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice006

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  2041).take 496) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 1536 505 496
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength003
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows_length,
        Nat.reduceAdd] using
        (show 505 + 496 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  3072).take 512) = rightDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows,
    rightDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage005.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 3072 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength006
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1008
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 2041).take
      496) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 3072).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1008) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice006

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice007

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  2537).take 512) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 2048 489 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength004
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows_length,
        Nat.reduceAdd] using
        (show 489 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  3584).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage006.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 3584 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength007
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 2537).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 3584).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice007

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice008

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  3049).take 502) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 2560 489 502
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength005
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows_length,
        Nat.reduceAdd] using
        (show 489 + 502 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  4096).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage007.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 4096 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength008
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1014
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 3049).take
      502) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 4096).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1014) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice008

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice009

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  3551).take 505) = leftDataWindow := by
  simpa only [EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows,
    leftDataWindow, List.append_assoc, List.nil_append,
    List.append_nil, Nat.reduceAdd] using
    EN.Certificate.DataOnlyMerge.takeDropWindow
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage000.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage001.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage002.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage003.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage004.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage005.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 3072 479 505
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength006
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows_length,
        Nat.reduceAdd] using
        (show 479 + 505 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  4608).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage008.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 4608 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength009
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 3551).take
      505) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 4608).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice009

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice010

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  4056).take 505) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage006.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 3584 472 505
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength007
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows_length,
        Nat.reduceAdd] using
        (show 472 + 505 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  5120).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage009.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 5120 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength010
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 4056).take
      505) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 5120).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice010

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice011

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  4561).take 507) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage007.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 4096 465 507
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength008
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows_length,
        Nat.reduceAdd] using
        (show 465 + 507 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  5632).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage010.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 5632 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength011
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1019
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 4561).take
      507) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 5632).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1019) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice011

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice012

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  5068).take 510) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage008.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 4608 460 510
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength009
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows_length,
        Nat.reduceAdd] using
        (show 460 + 510 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  6144).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage011.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 6144 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength012
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1022
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 5068).take
      510) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 6144).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1022) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice012

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice013

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  5578).take 508) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage009.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 5120 458 508
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength010
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows_length,
        Nat.reduceAdd] using
        (show 458 + 508 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  6656).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage012.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 6656 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength013
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 5578).take
      508) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 6656).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1020) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice013
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject014To021 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice014

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  6086).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage010.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 5632 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength011
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  7168).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage013.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 7168 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength014
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 6086).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 7168).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice014

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice015

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  6598).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage011.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 6144 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength012
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  7680).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage014.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 7680 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength015
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 6598).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 7680).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice015

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice016

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  7110).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage012.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 6656 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength013
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  8192).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage015.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 8192 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength016
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 7110).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 8192).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice016

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice017

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  7622).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage013.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 7168 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength014
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  8704).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage016.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 8704 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength017
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 7622).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 8704).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice017

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice018

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  8134).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage014.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 7680 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength015
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  9216).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage017.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 9216 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength018
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 8134).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 9216).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice018

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice019

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  8646).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage015.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 8192 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength016
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  9728).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage018.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 9728 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength019
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 8646).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 9728).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice019

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice020

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  9158).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage016.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 8704 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength017
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  10240).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage019.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 10240 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength020
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 9158).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 10240).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice020

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice021

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  9670).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage017.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 9216 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength018
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  10752).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage020.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 10752 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength021
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 9670).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 10752).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice021
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000DataProject022To029 -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice022

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  10182).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage018.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 9728 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength019
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  11264).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage021.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 11264 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength022
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 10182).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 11264).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice022

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice023

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  10694).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage019.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 10240 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength020
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  11776).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage022.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 11776 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength023
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 10694).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 11776).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice023

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice024

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  11206).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage020.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 10752 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength021
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  12288).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage023.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 12288 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength024
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 11206).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 12288).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice024

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice025

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  11718).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage021.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 11264 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength022
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  12800).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage024.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 12800 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength025
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 11718).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 12800).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice025

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  12230).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage022.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 11776 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength023
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  13312).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage025.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 13312 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength026
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 12230).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 13312).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice026

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice027

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  12742).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage023.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 12288 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength024
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  13824).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage026.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 13824 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength027
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 12742).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 13824).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice027

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice028

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  13254).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage024.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 12800 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength025
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  14336).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage027.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 14336 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength028
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 13254).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 14336).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice028

namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice029

private theorem leftEq : ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop
  13766).take 512) = leftDataWindow := by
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage025.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows)
      (EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage028.rows ++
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
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage089.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage090.rows ++
    EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage091.rows) 13312 454 512
      EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.prefixLength026
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage026.rows_length,
        EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataPage027.rows_length,
        Nat.reduceAdd] using
        (show 454 + 512 ≤ 1024 from by decide))

private theorem rightEq : ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop
  14848).take 512) = rightDataWindow := by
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage028.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows)
      (EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage030.rows ++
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage093.rows) 14848 0 512
      EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.prefixLength029
      (by simpa only [List.length_append,
        EN.Certificate.ReplayResidualRows.Merge09Part0001DataPage029.rows_length,
        Nat.reduceAdd] using
        (show 0 + 512 ≤ 512 from by decide))

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024
    ((EN.Certificate.ReplayResidualRows.DegreeWindow09Part0000DataTable.rows.drop 13766).take
      512) ((EN.Certificate.ReplayResidualRows.Merge09Part0001DataTable.rows.drop 14848).take
      512) = rows := by
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1024) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice029
end
end
