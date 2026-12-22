/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice074
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0003Slice015



public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0003Slice083
public import LeanPool.ErdosNesetril.Certificate.ReplayDataCore
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0006DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataTable

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003


/-- The successive input slice sizes used by this coefficient collection stage. -/
noncomputable def schedule : List (Nat × Nat) := [(0, 512), (0, 512), (0, 512), (0, 512), (0,
    512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0,
    512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0,
    512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0,
    512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0,
    512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0,
    512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0,
    512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (55, 512), (46, 512), (62,
    512), (72, 512), (27, 512), (25, 512), (43, 512), (62, 512), (56, 512), (76, 512), (20,
    512), (43, 512), (59, 512), (56, 512), (25, 512), (16, 512), (24, 512), (37, 512), (0, 512),
    (11, 512), (13, 512), (17, 512), (46, 512), (45, 512), (20, 512), (21, 512), (3, 512), (16,
    512), (0, 253)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice070.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice071.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice072.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice073.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice074.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice075.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice076.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice077.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice078.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice079.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice080.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice081.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice082.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice083.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice084.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice085.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice086.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice087.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice088.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice089.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice090.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice091.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice092.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice093.rows

end EN.Certificate.ReplayResidualRows.Merge08Part0003

namespace EN.Certificate.ReplayResidualRows.Merge08Part0003.FoldSplit


/-- The left list of weighted patterns supplied to this merge step. -/
noncomputable def leftInput : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows
/-- The right list of weighted patterns supplied to this merge step. -/
noncomputable def rightInput : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows

theorem appendLength {left right : ReplayTerms} {l r : Nat}
    (hleft : left.length = l) (hright : right.length = r) :
    (left ++ right).length = l + r := by
  rw [List.length_append, hleft, hright]

theorem attachCheckedSlice (left right accumulator page result : ReplayTerms)
    (i j a b iNext jNext : Nat) (remaining : List (Nat × Nat))
    (leftOffset : i + a = iNext) (rightOffset : j + b = jNext)
    (pageChecked : EN.Certificate.DataOnlyMerge.mergeCollected
      EN.Certificate.DataOnlyMerge.replayPatternDescending (a + b)
      ((left.drop i).take a) ((right.drop j).take b) = page)
    (tailChecked : (accumulator ++ page) ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending
      remaining (left.drop iNext) (right.drop jNext) = result) :
    accumulator ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending ((a, b) :: remaining)
      (left.drop i) (right.drop j) = result := by
  calc
    _ = (accumulator ++ page) ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending
        remaining (left.drop iNext) (right.drop jNext) := by
      simp only [EN.Certificate.DataOnlyMerge.mergeCollectedSlices, pageChecked, List.drop_drop,
        leftOffset, rightOffset,
        List.append_assoc]
    _ = result := tailChecked


theorem leftLengthPage000 :
    EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage000.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows.length = 484 := by
  decide +kernel

theorem leftLength : leftInput.length = 996 := by
  change EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows.length = 996
  unfold EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable.rows
  exact appendLength (leftLengthPage000) leftLengthPage001

theorem rightLengthPage000 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage000.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage001.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage002.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage003.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage004.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage005.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage006.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage007.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage008.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage009.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage010.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage011.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage012.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage013.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage014.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage015.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage016.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage017.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage018.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage019.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage020.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage021.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage022.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage023.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage024.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage025.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage026.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage027.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage028.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage029.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage030.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage031.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage032.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage033.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage034.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage035.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage036.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage037.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage038.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage039.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage040.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage041.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage042.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage043.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage044.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage045.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage046.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage047.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage048.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage049.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage050.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage051.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage052.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage053.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage054.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage055.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage056.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage057.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage058.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage059.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage060.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage061.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage062.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage063.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage064.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage065.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage066.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage067.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage068.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage069 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage069.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage070 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage070.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage071 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage071.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage072 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage072.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage073 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage073.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage074 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage074.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage075 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage075.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage076 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage076.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage077 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage077.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage078 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage078.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage079 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage079.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage080 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage080.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage081 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage081.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage082 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage082.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage083 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage083.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage084 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage084.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage085 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage085.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage086 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage086.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage087 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage087.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage088 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage088.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage089 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage089.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage090 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage090.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage091 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage091.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage092 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage092.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage093 :
    EN.Certificate.ReplayResidualRows.Merge07Part0007DataPage093.rows.length = 253 := by
  decide +kernel

theorem rightLength : rightInput.length = 47869 := by
  change EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows.length = 47869
  unfold EN.Certificate.ReplayResidualRows.Merge07Part0007DataTable.rows
  exact appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
    (appendLength (appendLength (appendLength (rightLengthPage000) rightLengthPage001)
    rightLengthPage002) rightLengthPage003) rightLengthPage004) rightLengthPage005)
    rightLengthPage006) rightLengthPage007) rightLengthPage008) rightLengthPage009)
    rightLengthPage010) rightLengthPage011) rightLengthPage012) rightLengthPage013)
    rightLengthPage014) rightLengthPage015) rightLengthPage016) rightLengthPage017)
    rightLengthPage018) rightLengthPage019) rightLengthPage020) rightLengthPage021)
    rightLengthPage022) rightLengthPage023) rightLengthPage024) rightLengthPage025)
    rightLengthPage026) rightLengthPage027) rightLengthPage028) rightLengthPage029)
    rightLengthPage030) rightLengthPage031) rightLengthPage032) rightLengthPage033)
    rightLengthPage034) rightLengthPage035) rightLengthPage036) rightLengthPage037)
    rightLengthPage038) rightLengthPage039) rightLengthPage040) rightLengthPage041)
    rightLengthPage042) rightLengthPage043) rightLengthPage044) rightLengthPage045)
    rightLengthPage046) rightLengthPage047) rightLengthPage048) rightLengthPage049)
    rightLengthPage050) rightLengthPage051) rightLengthPage052) rightLengthPage053)
    rightLengthPage054) rightLengthPage055) rightLengthPage056) rightLengthPage057)
    rightLengthPage058) rightLengthPage059) rightLengthPage060) rightLengthPage061)
    rightLengthPage062) rightLengthPage063) rightLengthPage064) rightLengthPage065)
    rightLengthPage066) rightLengthPage067) rightLengthPage068) rightLengthPage069)
    rightLengthPage070) rightLengthPage071) rightLengthPage072) rightLengthPage073)
    rightLengthPage074) rightLengthPage075) rightLengthPage076) rightLengthPage077)
    rightLengthPage078) rightLengthPage079) rightLengthPage080) rightLengthPage081)
    rightLengthPage082) rightLengthPage083) rightLengthPage084) rightLengthPage085)
    rightLengthPage086) rightLengthPage087) rightLengthPage088) rightLengthPage089)
    rightLengthPage090) rightLengthPage091) rightLengthPage092) rightLengthPage093

/-- The accumulated weighted patterns through prefix 000. -/
noncomputable def prefix000 : ReplayTerms := []
/-- The accumulated weighted patterns through prefix 001. -/
noncomputable def prefix001 : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice000.rows
/-- The accumulated weighted patterns through prefix 002. -/
noncomputable def prefix002 : ReplayTerms := prefix001 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice001.rows
/-- The accumulated weighted patterns through prefix 003. -/
noncomputable def prefix003 : ReplayTerms := prefix002 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice002.rows
/-- The accumulated weighted patterns through prefix 004. -/
noncomputable def prefix004 : ReplayTerms := prefix003 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice003.rows
/-- The accumulated weighted patterns through prefix 005. -/
noncomputable def prefix005 : ReplayTerms := prefix004 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice004.rows
/-- The accumulated weighted patterns through prefix 006. -/
noncomputable def prefix006 : ReplayTerms := prefix005 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice005.rows
/-- The accumulated weighted patterns through prefix 007. -/
noncomputable def prefix007 : ReplayTerms := prefix006 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice006.rows
/-- The accumulated weighted patterns through prefix 008. -/
noncomputable def prefix008 : ReplayTerms := prefix007 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice007.rows
/-- The accumulated weighted patterns through prefix 009. -/
noncomputable def prefix009 : ReplayTerms := prefix008 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice008.rows
/-- The accumulated weighted patterns through prefix 010. -/
noncomputable def prefix010 : ReplayTerms := prefix009 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice009.rows
/-- The accumulated weighted patterns through prefix 011. -/
noncomputable def prefix011 : ReplayTerms := prefix010 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice010.rows
/-- The accumulated weighted patterns through prefix 012. -/
noncomputable def prefix012 : ReplayTerms := prefix011 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice011.rows
/-- The accumulated weighted patterns through prefix 013. -/
noncomputable def prefix013 : ReplayTerms := prefix012 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice012.rows
/-- The accumulated weighted patterns through prefix 014. -/
noncomputable def prefix014 : ReplayTerms := prefix013 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice013.rows
/-- The accumulated weighted patterns through prefix 015. -/
noncomputable def prefix015 : ReplayTerms := prefix014 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice014.rows
/-- The accumulated weighted patterns through prefix 016. -/
noncomputable def prefix016 : ReplayTerms := prefix015 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice015.rows
/-- The accumulated weighted patterns through prefix 017. -/
noncomputable def prefix017 : ReplayTerms := prefix016 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice016.rows
/-- The accumulated weighted patterns through prefix 018. -/
noncomputable def prefix018 : ReplayTerms := prefix017 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice017.rows
/-- The accumulated weighted patterns through prefix 019. -/
noncomputable def prefix019 : ReplayTerms := prefix018 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice018.rows
/-- The accumulated weighted patterns through prefix 020. -/
noncomputable def prefix020 : ReplayTerms := prefix019 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice019.rows
/-- The accumulated weighted patterns through prefix 021. -/
noncomputable def prefix021 : ReplayTerms := prefix020 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice020.rows
/-- The accumulated weighted patterns through prefix 022. -/
noncomputable def prefix022 : ReplayTerms := prefix021 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice021.rows
/-- The accumulated weighted patterns through prefix 023. -/
noncomputable def prefix023 : ReplayTerms := prefix022 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice022.rows
/-- The accumulated weighted patterns through prefix 024. -/
noncomputable def prefix024 : ReplayTerms := prefix023 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice023.rows
/-- The accumulated weighted patterns through prefix 025. -/
noncomputable def prefix025 : ReplayTerms := prefix024 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice024.rows
/-- The accumulated weighted patterns through prefix 026. -/
noncomputable def prefix026 : ReplayTerms := prefix025 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice025.rows
/-- The accumulated weighted patterns through prefix 027. -/
noncomputable def prefix027 : ReplayTerms := prefix026 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice026.rows
/-- The accumulated weighted patterns through prefix 028. -/
noncomputable def prefix028 : ReplayTerms := prefix027 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice027.rows
/-- The accumulated weighted patterns through prefix 029. -/
noncomputable def prefix029 : ReplayTerms := prefix028 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice028.rows
/-- The accumulated weighted patterns through prefix 030. -/
noncomputable def prefix030 : ReplayTerms := prefix029 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice029.rows
/-- The accumulated weighted patterns through prefix 031. -/
noncomputable def prefix031 : ReplayTerms := prefix030 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice030.rows
/-- The accumulated weighted patterns through prefix 032. -/
noncomputable def prefix032 : ReplayTerms := prefix031 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice031.rows
/-- The accumulated weighted patterns through prefix 033. -/
noncomputable def prefix033 : ReplayTerms := prefix032 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice032.rows
/-- The accumulated weighted patterns through prefix 034. -/
noncomputable def prefix034 : ReplayTerms := prefix033 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice033.rows
/-- The accumulated weighted patterns through prefix 035. -/
noncomputable def prefix035 : ReplayTerms := prefix034 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice034.rows
/-- The accumulated weighted patterns through prefix 036. -/
noncomputable def prefix036 : ReplayTerms := prefix035 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice035.rows
/-- The accumulated weighted patterns through prefix 037. -/
noncomputable def prefix037 : ReplayTerms := prefix036 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice036.rows
/-- The accumulated weighted patterns through prefix 038. -/
noncomputable def prefix038 : ReplayTerms := prefix037 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice037.rows
/-- The accumulated weighted patterns through prefix 039. -/
noncomputable def prefix039 : ReplayTerms := prefix038 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice038.rows
/-- The accumulated weighted patterns through prefix 040. -/
noncomputable def prefix040 : ReplayTerms := prefix039 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice039.rows
/-- The accumulated weighted patterns through prefix 041. -/
noncomputable def prefix041 : ReplayTerms := prefix040 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice040.rows
/-- The accumulated weighted patterns through prefix 042. -/
noncomputable def prefix042 : ReplayTerms := prefix041 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice041.rows
/-- The accumulated weighted patterns through prefix 043. -/
noncomputable def prefix043 : ReplayTerms := prefix042 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice042.rows
/-- The accumulated weighted patterns through prefix 044. -/
noncomputable def prefix044 : ReplayTerms := prefix043 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice043.rows
/-- The accumulated weighted patterns through prefix 045. -/
noncomputable def prefix045 : ReplayTerms := prefix044 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice044.rows
/-- The accumulated weighted patterns through prefix 046. -/
noncomputable def prefix046 : ReplayTerms := prefix045 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice045.rows
/-- The accumulated weighted patterns through prefix 047. -/
noncomputable def prefix047 : ReplayTerms := prefix046 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice046.rows
/-- The accumulated weighted patterns through prefix 048. -/
noncomputable def prefix048 : ReplayTerms := prefix047 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice047.rows
/-- The accumulated weighted patterns through prefix 049. -/
noncomputable def prefix049 : ReplayTerms := prefix048 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice048.rows
/-- The accumulated weighted patterns through prefix 050. -/
noncomputable def prefix050 : ReplayTerms := prefix049 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice049.rows
/-- The accumulated weighted patterns through prefix 051. -/
noncomputable def prefix051 : ReplayTerms := prefix050 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice050.rows
/-- The accumulated weighted patterns through prefix 052. -/
noncomputable def prefix052 : ReplayTerms := prefix051 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice051.rows
/-- The accumulated weighted patterns through prefix 053. -/
noncomputable def prefix053 : ReplayTerms := prefix052 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice052.rows
/-- The accumulated weighted patterns through prefix 054. -/
noncomputable def prefix054 : ReplayTerms := prefix053 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice053.rows
/-- The accumulated weighted patterns through prefix 055. -/
noncomputable def prefix055 : ReplayTerms := prefix054 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice054.rows
/-- The accumulated weighted patterns through prefix 056. -/
noncomputable def prefix056 : ReplayTerms := prefix055 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice055.rows
/-- The accumulated weighted patterns through prefix 057. -/
noncomputable def prefix057 : ReplayTerms := prefix056 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice056.rows
/-- The accumulated weighted patterns through prefix 058. -/
noncomputable def prefix058 : ReplayTerms := prefix057 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice057.rows
/-- The accumulated weighted patterns through prefix 059. -/
noncomputable def prefix059 : ReplayTerms := prefix058 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice058.rows
/-- The accumulated weighted patterns through prefix 060. -/
noncomputable def prefix060 : ReplayTerms := prefix059 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice059.rows
/-- The accumulated weighted patterns through prefix 061. -/
noncomputable def prefix061 : ReplayTerms := prefix060 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice060.rows
/-- The accumulated weighted patterns through prefix 062. -/
noncomputable def prefix062 : ReplayTerms := prefix061 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice061.rows
/-- The accumulated weighted patterns through prefix 063. -/
noncomputable def prefix063 : ReplayTerms := prefix062 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice062.rows
/-- The accumulated weighted patterns through prefix 064. -/
noncomputable def prefix064 : ReplayTerms := prefix063 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice063.rows
/-- The accumulated weighted patterns through prefix 065. -/
noncomputable def prefix065 : ReplayTerms := prefix064 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice064.rows
/-- The accumulated weighted patterns through prefix 066. -/
noncomputable def prefix066 : ReplayTerms := prefix065 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice065.rows
/-- The accumulated weighted patterns through prefix 067. -/
noncomputable def prefix067 : ReplayTerms := prefix066 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice066.rows
/-- The accumulated weighted patterns through prefix 068. -/
noncomputable def prefix068 : ReplayTerms := prefix067 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice067.rows
/-- The accumulated weighted patterns through prefix 069. -/
noncomputable def prefix069 : ReplayTerms := prefix068 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice068.rows
/-- The accumulated weighted patterns through prefix 070. -/
noncomputable def prefix070 : ReplayTerms := prefix069 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice069.rows
/-- The accumulated weighted patterns through prefix 071. -/
noncomputable def prefix071 : ReplayTerms := prefix070 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice070.rows
/-- The accumulated weighted patterns through prefix 072. -/
noncomputable def prefix072 : ReplayTerms := prefix071 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice071.rows
/-- The accumulated weighted patterns through prefix 073. -/
noncomputable def prefix073 : ReplayTerms := prefix072 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice072.rows
/-- The accumulated weighted patterns through prefix 074. -/
noncomputable def prefix074 : ReplayTerms := prefix073 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice073.rows
/-- The accumulated weighted patterns through prefix 075. -/
noncomputable def prefix075 : ReplayTerms := prefix074 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice074.rows
/-- The accumulated weighted patterns through prefix 076. -/
noncomputable def prefix076 : ReplayTerms := prefix075 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice075.rows
/-- The accumulated weighted patterns through prefix 077. -/
noncomputable def prefix077 : ReplayTerms := prefix076 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice076.rows
/-- The accumulated weighted patterns through prefix 078. -/
noncomputable def prefix078 : ReplayTerms := prefix077 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice077.rows
/-- The accumulated weighted patterns through prefix 079. -/
noncomputable def prefix079 : ReplayTerms := prefix078 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice078.rows
/-- The accumulated weighted patterns through prefix 080. -/
noncomputable def prefix080 : ReplayTerms := prefix079 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice079.rows
/-- The accumulated weighted patterns through prefix 081. -/
noncomputable def prefix081 : ReplayTerms := prefix080 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice080.rows
/-- The accumulated weighted patterns through prefix 082. -/
noncomputable def prefix082 : ReplayTerms := prefix081 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice081.rows
/-- The accumulated weighted patterns through prefix 083. -/
noncomputable def prefix083 : ReplayTerms := prefix082 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice082.rows
/-- The accumulated weighted patterns through prefix 084. -/
noncomputable def prefix084 : ReplayTerms := prefix083 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice083.rows
/-- The accumulated weighted patterns through prefix 085. -/
noncomputable def prefix085 : ReplayTerms := prefix084 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice084.rows
/-- The accumulated weighted patterns through prefix 086. -/
noncomputable def prefix086 : ReplayTerms := prefix085 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice085.rows
/-- The accumulated weighted patterns through prefix 087. -/
noncomputable def prefix087 : ReplayTerms := prefix086 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice086.rows
/-- The accumulated weighted patterns through prefix 088. -/
noncomputable def prefix088 : ReplayTerms := prefix087 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice087.rows
/-- The accumulated weighted patterns through prefix 089. -/
noncomputable def prefix089 : ReplayTerms := prefix088 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice088.rows
/-- The accumulated weighted patterns through prefix 090. -/
noncomputable def prefix090 : ReplayTerms := prefix089 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice089.rows
/-- The accumulated weighted patterns through prefix 091. -/
noncomputable def prefix091 : ReplayTerms := prefix090 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice090.rows
/-- The accumulated weighted patterns through prefix 092. -/
noncomputable def prefix092 : ReplayTerms := prefix091 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice091.rows
/-- The accumulated weighted patterns through prefix 093. -/
noncomputable def prefix093 : ReplayTerms := prefix092 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice092.rows
/-- The accumulated weighted patterns through prefix 094. -/
noncomputable def prefix094 : ReplayTerms := prefix093 ++
    EN.Certificate.ReplayResidualRows.Merge08Part0003Slice093.rows

theorem prefixRows : prefix094 = rows := by
  simp only [rows, List.append_assoc,
    prefix094, prefix093, prefix092, prefix091, prefix090, prefix089, prefix088, prefix087,
    prefix086, prefix085, prefix084, prefix083, prefix082, prefix081, prefix080, prefix079,
    prefix078, prefix077, prefix076, prefix075, prefix074, prefix073, prefix072, prefix071,
    prefix070, prefix069, prefix068, prefix067, prefix066, prefix065, prefix064, prefix063,
    prefix062, prefix061, prefix060, prefix059, prefix058, prefix057, prefix056, prefix055,
    prefix054, prefix053, prefix052, prefix051, prefix050, prefix049, prefix048, prefix047,
    prefix046, prefix045, prefix044, prefix043, prefix042, prefix041, prefix040, prefix039,
    prefix038, prefix037, prefix036, prefix035, prefix034, prefix033, prefix032, prefix031,
    prefix030, prefix029, prefix028, prefix027, prefix026, prefix025, prefix024, prefix023,
    prefix022, prefix021, prefix020, prefix019, prefix018, prefix017, prefix016, prefix015,
    prefix014, prefix013, prefix012, prefix011, prefix010, prefix009, prefix008, prefix007,
    prefix006, prefix005, prefix004, prefix003, prefix002, prefix001]

theorem foldAt094 :
    prefix094 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 94)
      (leftInput.drop 996) (rightInput.drop 47869) = rows := by
  have endSchedule : schedule.drop 94 = [] := by decide +kernel
  have leftEnd : leftInput.drop 996 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq leftLength)
  have rightEnd : rightInput.drop 47869 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq rightLength)
  have suffixEnd : EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 94)
      (leftInput.drop 996) (rightInput.drop 47869) = [] := by
    simp only [endSchedule, leftEnd, rightEnd,
      EN.Certificate.DataOnlyMerge.mergeCollectedSlices, List.nil_append]
  exact (congrArg (fun suffix => prefix094 ++ suffix) suffixEnd).trans
    ((List.append_nil prefix094).trans prefixRows)

end EN.Certificate.ReplayResidualRows.Merge08Part0003.FoldSplit
end
