/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0961
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice006
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0007Slice074
public import LeanPool.ErdosNesetril.Certificate.ReplayDataCore
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge06Part0014DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge05Part0030DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataProject086To093
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataProject078To085
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataProject070To077
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0007DataProject062To069

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitBase -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007


/-- The successive input slice sizes used by this coefficient collection stage. -/
noncomputable def schedule : List (Nat × Nat) := [(0, 512), (0, 512), (0, 512), (0, 512), (0,
    512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (0, 512), (108, 512), (337, 512),
    (261, 512), (36, 512), (78, 512), (362, 512), (409, 512), (428, 512), (136, 512), (314,
    512), (373, 512), (498, 512), (492, 512), (445, 512), (443, 512), (440, 512), (458, 512),
    (486, 512), (355, 512), (485, 512), (382, 512), (418, 512), (377, 512), (437, 511), (500,
    512), (489, 512), (494, 512), (491, 512), (509, 512), (437, 507), (456, 512), (478, 511),
    (486, 512), (464, 510), (486, 493), (461, 511), (467, 512), (440, 511), (451, 509), (462,
    488), (419, 494), (376, 512), (505, 512), (477, 509), (441, 511), (476, 493), (474, 501),
    (474, 484), (421, 510), (468, 482), (498, 465), (242, 469), (258, 512), (371, 512), (334,
    512), (453, 512), (452, 512), (483, 512), (392, 512), (381, 512), (446, 512), (484, 512),
    (484, 512), (507, 505), (409, 503), (472, 509), (476, 511), (500, 512), (478, 494), (481,
    512), (451, 492), (482, 494), (449, 455), (490, 428), (484, 409), (449, 442), (464, 512),
    (462, 512), (454, 512), (454, 512), (491, 262), (487, 382), (252, 24)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092.rows ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093.rows

end EN.Certificate.ReplayResidualRows.Merge07Part0007

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


/-- The left list of weighted patterns supplied to this merge step. -/
noncomputable def leftInput : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows
/-- The right list of weighted patterns supplied to this merge step. -/
noncomputable def rightInput : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows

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
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage000.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage001.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage002.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage003.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage004.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage005.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage006.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage007.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage008.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage009.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage010.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage011.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage012.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage013.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage014.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage015.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage016.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage017.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage018.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage019.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage020.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage021.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage022.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage023.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage024.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage025.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage026.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage027.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage028.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage029.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage030.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage031.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage032.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage033.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage034.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage035.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage036.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage037.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage038.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage039.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage040.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage041.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage042.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage043.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage044.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage045.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage046.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage047.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage048.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage049.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage050.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage051.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage052.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage053.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage054.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage055.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage056.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage057.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage058.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage059.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage060.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage061.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage062.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage063.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage064.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage065.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage066.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage067.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge06Part0014DataPage068.rows.length = 314 := by
  decide +kernel

theorem leftLength : leftInput.length = 35130 := by
  change EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.length = 35130
  unfold EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows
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
    (appendLength (appendLength (leftLengthPage000) leftLengthPage001) leftLengthPage002)
    leftLengthPage003) leftLengthPage004) leftLengthPage005) leftLengthPage006)
    leftLengthPage007) leftLengthPage008) leftLengthPage009) leftLengthPage010)
    leftLengthPage011) leftLengthPage012) leftLengthPage013) leftLengthPage014)
    leftLengthPage015) leftLengthPage016) leftLengthPage017) leftLengthPage018)
    leftLengthPage019) leftLengthPage020) leftLengthPage021) leftLengthPage022)
    leftLengthPage023) leftLengthPage024) leftLengthPage025) leftLengthPage026)
    leftLengthPage027) leftLengthPage028) leftLengthPage029) leftLengthPage030)
    leftLengthPage031) leftLengthPage032) leftLengthPage033) leftLengthPage034)
    leftLengthPage035) leftLengthPage036) leftLengthPage037) leftLengthPage038)
    leftLengthPage039) leftLengthPage040) leftLengthPage041) leftLengthPage042)
    leftLengthPage043) leftLengthPage044) leftLengthPage045) leftLengthPage046)
    leftLengthPage047) leftLengthPage048) leftLengthPage049) leftLengthPage050)
    leftLengthPage051) leftLengthPage052) leftLengthPage053) leftLengthPage054)
    leftLengthPage055) leftLengthPage056) leftLengthPage057) leftLengthPage058)
    leftLengthPage059) leftLengthPage060) leftLengthPage061) leftLengthPage062)
    leftLengthPage063) leftLengthPage064) leftLengthPage065) leftLengthPage066)
    leftLengthPage067) leftLengthPage068

theorem rightLengthPage000 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage000.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage001.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage002.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage003.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage004.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage005.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage006.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage007.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage008.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage009.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage010.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage011.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage012.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage013.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage014.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage015.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage016.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage017.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage018.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage019.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage020.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage021.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage022.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage023.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage024.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage025.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage026.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage027.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage028.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage029.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage030.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage031.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage032.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage033.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage034.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage035.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage036.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage037.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage038.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage039.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage040.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage041.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage042.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage043.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage044.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage045.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage046.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage047.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage048.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage049.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage050.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage051.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage052.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage053.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage054.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage055.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage056.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage057.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage058.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage059.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage060.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage061.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage062.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage063.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage064.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage065.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage066.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage067.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage068.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage069 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage069.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage070 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage070.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage071 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage071.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage072 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage072.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage073 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage073.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage074 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage074.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage075 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage075.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage076 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage076.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage077 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage077.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage078 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage078.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage079 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage079.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage080 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage080.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage081 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage081.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage082 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage082.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage083 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage083.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage084 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage084.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage085 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage085.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage086 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage086.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage087 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage087.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage088 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage088.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage089 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage089.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage090 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage090.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage091 :
    EN.Certificate.ReplayResidualRows.Merge05Part0030DataPage091.rows.length = 19 := by
  decide +kernel

theorem rightLength : rightInput.length = 46611 := by
  change EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.length = 46611
  unfold EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows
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
    (appendLength (rightLengthPage000) rightLengthPage001) rightLengthPage002)
    rightLengthPage003) rightLengthPage004) rightLengthPage005) rightLengthPage006)
    rightLengthPage007) rightLengthPage008) rightLengthPage009) rightLengthPage010)
    rightLengthPage011) rightLengthPage012) rightLengthPage013) rightLengthPage014)
    rightLengthPage015) rightLengthPage016) rightLengthPage017) rightLengthPage018)
    rightLengthPage019) rightLengthPage020) rightLengthPage021) rightLengthPage022)
    rightLengthPage023) rightLengthPage024) rightLengthPage025) rightLengthPage026)
    rightLengthPage027) rightLengthPage028) rightLengthPage029) rightLengthPage030)
    rightLengthPage031) rightLengthPage032) rightLengthPage033) rightLengthPage034)
    rightLengthPage035) rightLengthPage036) rightLengthPage037) rightLengthPage038)
    rightLengthPage039) rightLengthPage040) rightLengthPage041) rightLengthPage042)
    rightLengthPage043) rightLengthPage044) rightLengthPage045) rightLengthPage046)
    rightLengthPage047) rightLengthPage048) rightLengthPage049) rightLengthPage050)
    rightLengthPage051) rightLengthPage052) rightLengthPage053) rightLengthPage054)
    rightLengthPage055) rightLengthPage056) rightLengthPage057) rightLengthPage058)
    rightLengthPage059) rightLengthPage060) rightLengthPage061) rightLengthPage062)
    rightLengthPage063) rightLengthPage064) rightLengthPage065) rightLengthPage066)
    rightLengthPage067) rightLengthPage068) rightLengthPage069) rightLengthPage070)
    rightLengthPage071) rightLengthPage072) rightLengthPage073) rightLengthPage074)
    rightLengthPage075) rightLengthPage076) rightLengthPage077) rightLengthPage078)
    rightLengthPage079) rightLengthPage080) rightLengthPage081) rightLengthPage082)
    rightLengthPage083) rightLengthPage084) rightLengthPage085) rightLengthPage086)
    rightLengthPage087) rightLengthPage088) rightLengthPage089) rightLengthPage090)
    rightLengthPage091

/-- The accumulated weighted patterns through prefix 000. -/
noncomputable def prefix000 : ReplayTerms := []
/-- The accumulated weighted patterns through prefix 001. -/
noncomputable def prefix001 : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice000.rows
/-- The accumulated weighted patterns through prefix 002. -/
noncomputable def prefix002 : ReplayTerms := prefix001 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice001.rows
/-- The accumulated weighted patterns through prefix 003. -/
noncomputable def prefix003 : ReplayTerms := prefix002 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice002.rows
/-- The accumulated weighted patterns through prefix 004. -/
noncomputable def prefix004 : ReplayTerms := prefix003 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice003.rows
/-- The accumulated weighted patterns through prefix 005. -/
noncomputable def prefix005 : ReplayTerms := prefix004 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice004.rows
/-- The accumulated weighted patterns through prefix 006. -/
noncomputable def prefix006 : ReplayTerms := prefix005 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice005.rows
/-- The accumulated weighted patterns through prefix 007. -/
noncomputable def prefix007 : ReplayTerms := prefix006 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice006.rows
/-- The accumulated weighted patterns through prefix 008. -/
noncomputable def prefix008 : ReplayTerms := prefix007 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice007.rows
/-- The accumulated weighted patterns through prefix 009. -/
noncomputable def prefix009 : ReplayTerms := prefix008 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice008.rows
/-- The accumulated weighted patterns through prefix 010. -/
noncomputable def prefix010 : ReplayTerms := prefix009 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice009.rows
/-- The accumulated weighted patterns through prefix 011. -/
noncomputable def prefix011 : ReplayTerms := prefix010 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice010.rows
/-- The accumulated weighted patterns through prefix 012. -/
noncomputable def prefix012 : ReplayTerms := prefix011 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice011.rows
/-- The accumulated weighted patterns through prefix 013. -/
noncomputable def prefix013 : ReplayTerms := prefix012 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice012.rows
/-- The accumulated weighted patterns through prefix 014. -/
noncomputable def prefix014 : ReplayTerms := prefix013 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice013.rows
/-- The accumulated weighted patterns through prefix 015. -/
noncomputable def prefix015 : ReplayTerms := prefix014 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice014.rows
/-- The accumulated weighted patterns through prefix 016. -/
noncomputable def prefix016 : ReplayTerms := prefix015 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice015.rows
/-- The accumulated weighted patterns through prefix 017. -/
noncomputable def prefix017 : ReplayTerms := prefix016 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice016.rows
/-- The accumulated weighted patterns through prefix 018. -/
noncomputable def prefix018 : ReplayTerms := prefix017 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice017.rows
/-- The accumulated weighted patterns through prefix 019. -/
noncomputable def prefix019 : ReplayTerms := prefix018 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice018.rows
/-- The accumulated weighted patterns through prefix 020. -/
noncomputable def prefix020 : ReplayTerms := prefix019 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice019.rows
/-- The accumulated weighted patterns through prefix 021. -/
noncomputable def prefix021 : ReplayTerms := prefix020 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice020.rows
/-- The accumulated weighted patterns through prefix 022. -/
noncomputable def prefix022 : ReplayTerms := prefix021 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice021.rows
/-- The accumulated weighted patterns through prefix 023. -/
noncomputable def prefix023 : ReplayTerms := prefix022 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice022.rows
/-- The accumulated weighted patterns through prefix 024. -/
noncomputable def prefix024 : ReplayTerms := prefix023 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice023.rows
/-- The accumulated weighted patterns through prefix 025. -/
noncomputable def prefix025 : ReplayTerms := prefix024 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice024.rows
/-- The accumulated weighted patterns through prefix 026. -/
noncomputable def prefix026 : ReplayTerms := prefix025 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice025.rows
/-- The accumulated weighted patterns through prefix 027. -/
noncomputable def prefix027 : ReplayTerms := prefix026 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice026.rows
/-- The accumulated weighted patterns through prefix 028. -/
noncomputable def prefix028 : ReplayTerms := prefix027 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice027.rows
/-- The accumulated weighted patterns through prefix 029. -/
noncomputable def prefix029 : ReplayTerms := prefix028 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice028.rows
/-- The accumulated weighted patterns through prefix 030. -/
noncomputable def prefix030 : ReplayTerms := prefix029 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice029.rows
/-- The accumulated weighted patterns through prefix 031. -/
noncomputable def prefix031 : ReplayTerms := prefix030 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice030.rows
/-- The accumulated weighted patterns through prefix 032. -/
noncomputable def prefix032 : ReplayTerms := prefix031 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice031.rows
/-- The accumulated weighted patterns through prefix 033. -/
noncomputable def prefix033 : ReplayTerms := prefix032 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice032.rows
/-- The accumulated weighted patterns through prefix 034. -/
noncomputable def prefix034 : ReplayTerms := prefix033 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice033.rows
/-- The accumulated weighted patterns through prefix 035. -/
noncomputable def prefix035 : ReplayTerms := prefix034 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice034.rows
/-- The accumulated weighted patterns through prefix 036. -/
noncomputable def prefix036 : ReplayTerms := prefix035 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice035.rows
/-- The accumulated weighted patterns through prefix 037. -/
noncomputable def prefix037 : ReplayTerms := prefix036 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice036.rows
/-- The accumulated weighted patterns through prefix 038. -/
noncomputable def prefix038 : ReplayTerms := prefix037 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice037.rows
/-- The accumulated weighted patterns through prefix 039. -/
noncomputable def prefix039 : ReplayTerms := prefix038 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice038.rows
/-- The accumulated weighted patterns through prefix 040. -/
noncomputable def prefix040 : ReplayTerms := prefix039 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice039.rows
/-- The accumulated weighted patterns through prefix 041. -/
noncomputable def prefix041 : ReplayTerms := prefix040 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice040.rows
/-- The accumulated weighted patterns through prefix 042. -/
noncomputable def prefix042 : ReplayTerms := prefix041 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice041.rows
/-- The accumulated weighted patterns through prefix 043. -/
noncomputable def prefix043 : ReplayTerms := prefix042 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice042.rows
/-- The accumulated weighted patterns through prefix 044. -/
noncomputable def prefix044 : ReplayTerms := prefix043 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice043.rows
/-- The accumulated weighted patterns through prefix 045. -/
noncomputable def prefix045 : ReplayTerms := prefix044 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice044.rows
/-- The accumulated weighted patterns through prefix 046. -/
noncomputable def prefix046 : ReplayTerms := prefix045 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice045.rows
/-- The accumulated weighted patterns through prefix 047. -/
noncomputable def prefix047 : ReplayTerms := prefix046 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice046.rows
/-- The accumulated weighted patterns through prefix 048. -/
noncomputable def prefix048 : ReplayTerms := prefix047 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice047.rows
/-- The accumulated weighted patterns through prefix 049. -/
noncomputable def prefix049 : ReplayTerms := prefix048 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice048.rows
/-- The accumulated weighted patterns through prefix 050. -/
noncomputable def prefix050 : ReplayTerms := prefix049 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice049.rows
/-- The accumulated weighted patterns through prefix 051. -/
noncomputable def prefix051 : ReplayTerms := prefix050 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice050.rows
/-- The accumulated weighted patterns through prefix 052. -/
noncomputable def prefix052 : ReplayTerms := prefix051 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice051.rows
/-- The accumulated weighted patterns through prefix 053. -/
noncomputable def prefix053 : ReplayTerms := prefix052 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice052.rows
/-- The accumulated weighted patterns through prefix 054. -/
noncomputable def prefix054 : ReplayTerms := prefix053 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice053.rows
/-- The accumulated weighted patterns through prefix 055. -/
noncomputable def prefix055 : ReplayTerms := prefix054 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice054.rows
/-- The accumulated weighted patterns through prefix 056. -/
noncomputable def prefix056 : ReplayTerms := prefix055 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice055.rows
/-- The accumulated weighted patterns through prefix 057. -/
noncomputable def prefix057 : ReplayTerms := prefix056 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice056.rows
/-- The accumulated weighted patterns through prefix 058. -/
noncomputable def prefix058 : ReplayTerms := prefix057 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice057.rows
/-- The accumulated weighted patterns through prefix 059. -/
noncomputable def prefix059 : ReplayTerms := prefix058 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice058.rows
/-- The accumulated weighted patterns through prefix 060. -/
noncomputable def prefix060 : ReplayTerms := prefix059 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice059.rows
/-- The accumulated weighted patterns through prefix 061. -/
noncomputable def prefix061 : ReplayTerms := prefix060 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice060.rows
/-- The accumulated weighted patterns through prefix 062. -/
noncomputable def prefix062 : ReplayTerms := prefix061 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice061.rows
/-- The accumulated weighted patterns through prefix 063. -/
noncomputable def prefix063 : ReplayTerms := prefix062 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062.rows
/-- The accumulated weighted patterns through prefix 064. -/
noncomputable def prefix064 : ReplayTerms := prefix063 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063.rows
/-- The accumulated weighted patterns through prefix 065. -/
noncomputable def prefix065 : ReplayTerms := prefix064 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064.rows
/-- The accumulated weighted patterns through prefix 066. -/
noncomputable def prefix066 : ReplayTerms := prefix065 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065.rows
/-- The accumulated weighted patterns through prefix 067. -/
noncomputable def prefix067 : ReplayTerms := prefix066 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066.rows
/-- The accumulated weighted patterns through prefix 068. -/
noncomputable def prefix068 : ReplayTerms := prefix067 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067.rows
/-- The accumulated weighted patterns through prefix 069. -/
noncomputable def prefix069 : ReplayTerms := prefix068 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068.rows
/-- The accumulated weighted patterns through prefix 070. -/
noncomputable def prefix070 : ReplayTerms := prefix069 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069.rows
/-- The accumulated weighted patterns through prefix 071. -/
noncomputable def prefix071 : ReplayTerms := prefix070 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070.rows
/-- The accumulated weighted patterns through prefix 072. -/
noncomputable def prefix072 : ReplayTerms := prefix071 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071.rows
/-- The accumulated weighted patterns through prefix 073. -/
noncomputable def prefix073 : ReplayTerms := prefix072 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072.rows
/-- The accumulated weighted patterns through prefix 074. -/
noncomputable def prefix074 : ReplayTerms := prefix073 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073.rows
/-- The accumulated weighted patterns through prefix 075. -/
noncomputable def prefix075 : ReplayTerms := prefix074 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074.rows
/-- The accumulated weighted patterns through prefix 076. -/
noncomputable def prefix076 : ReplayTerms := prefix075 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075.rows
/-- The accumulated weighted patterns through prefix 077. -/
noncomputable def prefix077 : ReplayTerms := prefix076 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076.rows
/-- The accumulated weighted patterns through prefix 078. -/
noncomputable def prefix078 : ReplayTerms := prefix077 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077.rows
/-- The accumulated weighted patterns through prefix 079. -/
noncomputable def prefix079 : ReplayTerms := prefix078 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078.rows
/-- The accumulated weighted patterns through prefix 080. -/
noncomputable def prefix080 : ReplayTerms := prefix079 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079.rows
/-- The accumulated weighted patterns through prefix 081. -/
noncomputable def prefix081 : ReplayTerms := prefix080 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080.rows
/-- The accumulated weighted patterns through prefix 082. -/
noncomputable def prefix082 : ReplayTerms := prefix081 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081.rows
/-- The accumulated weighted patterns through prefix 083. -/
noncomputable def prefix083 : ReplayTerms := prefix082 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082.rows
/-- The accumulated weighted patterns through prefix 084. -/
noncomputable def prefix084 : ReplayTerms := prefix083 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083.rows
/-- The accumulated weighted patterns through prefix 085. -/
noncomputable def prefix085 : ReplayTerms := prefix084 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084.rows
/-- The accumulated weighted patterns through prefix 086. -/
noncomputable def prefix086 : ReplayTerms := prefix085 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085.rows
/-- The accumulated weighted patterns through prefix 087. -/
noncomputable def prefix087 : ReplayTerms := prefix086 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086.rows
/-- The accumulated weighted patterns through prefix 088. -/
noncomputable def prefix088 : ReplayTerms := prefix087 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087.rows
/-- The accumulated weighted patterns through prefix 089. -/
noncomputable def prefix089 : ReplayTerms := prefix088 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088.rows
/-- The accumulated weighted patterns through prefix 090. -/
noncomputable def prefix090 : ReplayTerms := prefix089 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089.rows
/-- The accumulated weighted patterns through prefix 091. -/
noncomputable def prefix091 : ReplayTerms := prefix090 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090.rows
/-- The accumulated weighted patterns through prefix 092. -/
noncomputable def prefix092 : ReplayTerms := prefix091 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091.rows
/-- The accumulated weighted patterns through prefix 093. -/
noncomputable def prefix093 : ReplayTerms := prefix092 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092.rows
/-- The accumulated weighted patterns through prefix 094. -/
noncomputable def prefix094 : ReplayTerms := prefix093 ++
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093.rows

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
      (leftInput.drop 35130) (rightInput.drop 46611) = rows := by
  have endSchedule : schedule.drop 94 = [] := by decide +kernel
  have leftEnd : leftInput.drop 35130 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq leftLength)
  have rightEnd : rightInput.drop 46611 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq rightLength)
  have suffixEnd : EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 94)
      (leftInput.drop 35130) (rightInput.drop 46611) = [] := by
    simp only [endSchedule, leftEnd, rightEnd,
      EN.Certificate.DataOnlyMerge.mergeCollectedSlices, List.nil_append]
  exact (congrArg (fun suffix => prefix094 ++ suffix) suffixEnd).trans
    ((List.append_nil prefix094).trans prefixRows)

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007DataProject054To061 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice054

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 986
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 17429).take 477)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 27573).take 509) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    17429).take 477) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 34 + 21)).take 477 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 34 21 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 35)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage034.rows ++ remaining).drop 21).take 477) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage034.rows
      remaining 21 477 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage034.rows_length] using
        (show 21 + 477 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    27573).take 509) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 53 + 437)).take 509 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 53 437 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 55)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage053.rows ++
        (Merge05Part0030DataPage054.rows ++ remaining)).drop 437).take 509) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage053.rows ++
      Merge05Part0030DataPage054.rows) remaining 437 509 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage053.rows_length,
        Merge05Part0030DataPage054.rows_length, Nat.reduceAdd] using
        (show 437 + 509 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 986) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice054

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice055

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 952
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 17906).take 441)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 28082).take 511) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    17906).take 441) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 34 + 498)).take 441 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 34 498 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 36)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage034.rows ++
        (Merge06Part0014DataPage035.rows ++ remaining)).drop 498).take 441) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage034.rows ++
      Merge06Part0014DataPage035.rows) remaining 498 441 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage034.rows_length,
        Merge06Part0014DataPage035.rows_length, Nat.reduceAdd] using
        (show 498 + 441 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    28082).take 511) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 54 + 434)).take 511 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 54 434 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 56)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage054.rows ++
        (Merge05Part0030DataPage055.rows ++ remaining)).drop 434).take 511) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage054.rows ++
      Merge05Part0030DataPage055.rows) remaining 434 511 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage054.rows_length,
        Merge05Part0030DataPage055.rows_length, Nat.reduceAdd] using
        (show 434 + 511 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 952) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice055

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice056

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 969
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 18347).take 476)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 28593).take 493) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    18347).take 476) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 35 + 427)).take 476 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 35 427 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 37)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage035.rows ++
        (Merge06Part0014DataPage036.rows ++ remaining)).drop 427).take 476) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage035.rows ++
      Merge06Part0014DataPage036.rows) remaining 427 476 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage035.rows_length,
        Merge06Part0014DataPage036.rows_length, Nat.reduceAdd] using
        (show 427 + 476 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    28593).take 493) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 55 + 433)).take 493 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 55 433 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 57)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage055.rows ++
        (Merge05Part0030DataPage056.rows ++ remaining)).drop 433).take 493) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage055.rows ++
      Merge05Part0030DataPage056.rows) remaining 433 493 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage055.rows_length,
        Merge05Part0030DataPage056.rows_length, Nat.reduceAdd] using
        (show 433 + 493 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 969) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice056

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice057

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 975
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 18823).take 474)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 29086).take 501) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    18823).take 474) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 36 + 391)).take 474 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 36 391 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 38)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage036.rows ++
        (Merge06Part0014DataPage037.rows ++ remaining)).drop 391).take 474) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage036.rows ++
      Merge06Part0014DataPage037.rows) remaining 391 474 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage036.rows_length,
        Merge06Part0014DataPage037.rows_length, Nat.reduceAdd] using
        (show 391 + 474 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    29086).take 501) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 56 + 414)).take 501 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 56 414 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 58)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage056.rows ++
        (Merge05Part0030DataPage057.rows ++ remaining)).drop 414).take 501) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage056.rows ++
      Merge05Part0030DataPage057.rows) remaining 414 501 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage056.rows_length,
        Merge05Part0030DataPage057.rows_length, Nat.reduceAdd] using
        (show 414 + 501 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 975) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice057

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice058

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 958
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 19297).take 474)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 29587).take 484) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    19297).take 474) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 37 + 353)).take 474 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 37 353 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 39)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage037.rows ++
        (Merge06Part0014DataPage038.rows ++ remaining)).drop 353).take 474) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage037.rows ++
      Merge06Part0014DataPage038.rows) remaining 353 474 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage037.rows_length,
        Merge06Part0014DataPage038.rows_length, Nat.reduceAdd] using
        (show 353 + 474 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    29587).take 484) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 57 + 403)).take 484 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 57 403 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 59)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage057.rows ++
        (Merge05Part0030DataPage058.rows ++ remaining)).drop 403).take 484) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage057.rows ++
      Merge05Part0030DataPage058.rows) remaining 403 484 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage057.rows_length,
        Merge05Part0030DataPage058.rows_length, Nat.reduceAdd] using
        (show 403 + 484 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 958) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice058

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice059

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 931
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 19771).take 421)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 30071).take 510) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    19771).take 421) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 38 + 315)).take 421 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 38 315 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 40)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage038.rows ++
        (Merge06Part0014DataPage039.rows ++ remaining)).drop 315).take 421) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage038.rows ++
      Merge06Part0014DataPage039.rows) remaining 315 421 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage038.rows_length,
        Merge06Part0014DataPage039.rows_length, Nat.reduceAdd] using
        (show 315 + 421 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    30071).take 510) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 58 + 375)).take 510 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 58 375 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 60)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage058.rows ++
        (Merge05Part0030DataPage059.rows ++ remaining)).drop 375).take 510) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage058.rows ++
      Merge05Part0030DataPage059.rows) remaining 375 510 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage058.rows_length,
        Merge05Part0030DataPage059.rows_length, Nat.reduceAdd] using
        (show 375 + 510 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 931) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice059

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice060

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 950
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 20192).take 468)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 30581).take 482) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    20192).take 468) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 39 + 224)).take 468 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 39 224 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 41)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage039.rows ++
        (Merge06Part0014DataPage040.rows ++ remaining)).drop 224).take 468) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage039.rows ++
      Merge06Part0014DataPage040.rows) remaining 224 468 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage039.rows_length,
        Merge06Part0014DataPage040.rows_length, Nat.reduceAdd] using
        (show 224 + 468 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    30581).take 482) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 59 + 373)).take 482 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 59 373 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 61)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage059.rows ++
        (Merge05Part0030DataPage060.rows ++ remaining)).drop 373).take 482) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage059.rows ++
      Merge05Part0030DataPage060.rows) remaining 373 482 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage059.rows_length,
        Merge05Part0030DataPage060.rows_length, Nat.reduceAdd] using
        (show 373 + 482 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 950) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice060

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice061

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 963
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 20660).take 498)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 31063).take 465) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    20660).take 498) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 40 + 180)).take 498 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 40 180 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 42)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage040.rows ++
        (Merge06Part0014DataPage041.rows ++ remaining)).drop 180).take 498) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage040.rows ++
      Merge06Part0014DataPage041.rows) remaining 180 498 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage040.rows_length,
        Merge06Part0014DataPage041.rows_length, Nat.reduceAdd] using
        (show 180 + 498 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    31063).take 465) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 60 + 343)).take 465 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 60 343 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 62)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage060.rows ++
        (Merge05Part0030DataPage061.rows ++ remaining)).drop 343).take 465) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage060.rows ++
      Merge05Part0030DataPage061.rows) remaining 343 465 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage060.rows_length,
        Merge05Part0030DataPage061.rows_length, Nat.reduceAdd] using
        (show 343 + 465 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 963) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice061
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007DataProject046To053 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice046

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 972
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 13848).take 461)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 23524).take 511) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    13848).take 461) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 27 + 24)).take 461 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 27 24 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 28)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage027.rows ++ remaining).drop 24).take 461) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage027.rows
      remaining 24 461 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage027.rows_length] using
        (show 24 + 461 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    23524).take 511) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 45 + 484)).take 511 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 45 484 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 47)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage045.rows ++
        (Merge05Part0030DataPage046.rows ++ remaining)).drop 484).take 511) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage045.rows ++
      Merge05Part0030DataPage046.rows) remaining 484 511 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage045.rows_length,
        Merge05Part0030DataPage046.rows_length, Nat.reduceAdd] using
        (show 484 + 511 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 972) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice046

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice047

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 14309).take 467)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 24035).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    14309).take 467) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 27 + 485)).take 467 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 27 485 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 29)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage027.rows ++
        (Merge06Part0014DataPage028.rows ++ remaining)).drop 485).take 467) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage027.rows ++
      Merge06Part0014DataPage028.rows) remaining 485 467 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage027.rows_length,
        Merge06Part0014DataPage028.rows_length, Nat.reduceAdd] using
        (show 485 + 467 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    24035).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 46 + 483)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 46 483 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 48)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage046.rows ++
        (Merge05Part0030DataPage047.rows ++ remaining)).drop 483).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage046.rows ++
      Merge05Part0030DataPage047.rows) remaining 483 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage046.rows_length,
        Merge05Part0030DataPage047.rows_length, Nat.reduceAdd] using
        (show 483 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice047

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice048

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 951
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 14776).take 440)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 24547).take 511) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    14776).take 440) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 28 + 440)).take 440 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 28 440 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 30)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage028.rows ++
        (Merge06Part0014DataPage029.rows ++ remaining)).drop 440).take 440) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage028.rows ++
      Merge06Part0014DataPage029.rows) remaining 440 440 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage028.rows_length,
        Merge06Part0014DataPage029.rows_length, Nat.reduceAdd] using
        (show 440 + 440 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    24547).take 511) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 47 + 483)).take 511 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 47 483 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 49)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage047.rows ++
        (Merge05Part0030DataPage048.rows ++ remaining)).drop 483).take 511) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage047.rows ++
      Merge05Part0030DataPage048.rows) remaining 483 511 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage047.rows_length,
        Merge05Part0030DataPage048.rows_length, Nat.reduceAdd] using
        (show 483 + 511 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 951) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice048

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice049

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 960
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 15216).take 451)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 25058).take 509) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    15216).take 451) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 29 + 368)).take 451 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 29 368 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 31)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage029.rows ++
        (Merge06Part0014DataPage030.rows ++ remaining)).drop 368).take 451) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage029.rows ++
      Merge06Part0014DataPage030.rows) remaining 368 451 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage029.rows_length,
        Merge06Part0014DataPage030.rows_length, Nat.reduceAdd] using
        (show 368 + 451 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    25058).take 509) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 48 + 482)).take 509 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 48 482 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 50)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage048.rows ++
        (Merge05Part0030DataPage049.rows ++ remaining)).drop 482).take 509) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage048.rows ++
      Merge05Part0030DataPage049.rows) remaining 482 509 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage048.rows_length,
        Merge05Part0030DataPage049.rows_length, Nat.reduceAdd] using
        (show 482 + 509 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 960) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice049

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice050

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 950
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 15667).take 462)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 25567).take 488) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    15667).take 462) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 30 + 307)).take 462 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 30 307 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 32)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage030.rows ++
        (Merge06Part0014DataPage031.rows ++ remaining)).drop 307).take 462) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage030.rows ++
      Merge06Part0014DataPage031.rows) remaining 307 462 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage030.rows_length,
        Merge06Part0014DataPage031.rows_length, Nat.reduceAdd] using
        (show 307 + 462 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    25567).take 488) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 49 + 479)).take 488 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 49 479 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 51)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage049.rows ++
        (Merge05Part0030DataPage050.rows ++ remaining)).drop 479).take 488) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage049.rows ++
      Merge05Part0030DataPage050.rows) remaining 479 488 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage049.rows_length,
        Merge05Part0030DataPage050.rows_length, Nat.reduceAdd] using
        (show 479 + 488 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 950) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice050

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice051

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 913
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 16129).take 419)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 26055).take 494) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    16129).take 419) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 31 + 257)).take 419 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 31 257 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 33)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage031.rows ++
        (Merge06Part0014DataPage032.rows ++ remaining)).drop 257).take 419) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage031.rows ++
      Merge06Part0014DataPage032.rows) remaining 257 419 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage031.rows_length,
        Merge06Part0014DataPage032.rows_length, Nat.reduceAdd] using
        (show 257 + 419 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    26055).take 494) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 50 + 455)).take 494 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 50 455 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 52)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage050.rows ++
        (Merge05Part0030DataPage051.rows ++ remaining)).drop 455).take 494) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage050.rows ++
      Merge05Part0030DataPage051.rows) remaining 455 494 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage050.rows_length,
        Merge05Part0030DataPage051.rows_length, Nat.reduceAdd] using
        (show 455 + 494 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 913) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice051

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice052

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 888
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 16548).take 376)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 26549).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    16548).take 376) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 32 + 164)).take 376 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 32 164 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 34)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage032.rows ++
        (Merge06Part0014DataPage033.rows ++ remaining)).drop 164).take 376) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage032.rows ++
      Merge06Part0014DataPage033.rows) remaining 164 376 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage032.rows_length,
        Merge06Part0014DataPage033.rows_length, Nat.reduceAdd] using
        (show 164 + 376 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    26549).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 51 + 437)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 51 437 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 53)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage051.rows ++
        (Merge05Part0030DataPage052.rows ++ remaining)).drop 437).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage051.rows ++
      Merge05Part0030DataPage052.rows) remaining 437 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage051.rows_length,
        Merge05Part0030DataPage052.rows_length, Nat.reduceAdd] using
        (show 437 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 888) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice052

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice053

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 16924).take 505)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 27061).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    16924).take 505) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 33 + 28)).take 505 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 33 28 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 35)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage033.rows ++
        (Merge06Part0014DataPage034.rows ++ remaining)).drop 28).take 505) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage033.rows ++
      Merge06Part0014DataPage034.rows) remaining 28 505 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage033.rows_length,
        Merge06Part0014DataPage034.rows_length, Nat.reduceAdd] using
        (show 28 + 505 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    27061).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 52 + 437)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 52 437 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 54)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage052.rows ++
        (Merge05Part0030DataPage053.rows ++ remaining)).drop 437).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage052.rows ++
      Merge05Part0030DataPage053.rows) remaining 437 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage052.rows_length,
        Merge05Part0030DataPage053.rows_length, Nat.reduceAdd] using
        (show 437 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1017) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice053
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007DataProject038To045 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice038

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1003
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 10041).take 491)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 19455).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    10041).take 491) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 19 + 313)).take 491 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 19 313 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 21)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage019.rows ++
        (Merge06Part0014DataPage020.rows ++ remaining)).drop 313).take 491) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage019.rows ++
      Merge06Part0014DataPage020.rows) remaining 313 491 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage019.rows_length,
        Merge06Part0014DataPage020.rows_length, Nat.reduceAdd] using
        (show 313 + 491 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    19455).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 37 + 511)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 37 511 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 39)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage037.rows ++
        (Merge05Part0030DataPage038.rows ++ remaining)).drop 511).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage037.rows ++
      Merge05Part0030DataPage038.rows) remaining 511 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage037.rows_length,
        Merge05Part0030DataPage038.rows_length, Nat.reduceAdd] using
        (show 511 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1003) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice038

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice039

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1021
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 10532).take 509)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 19967).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    10532).take 509) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 20 + 292)).take 509 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 20 292 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 22)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage020.rows ++
        (Merge06Part0014DataPage021.rows ++ remaining)).drop 292).take 509) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage020.rows ++
      Merge06Part0014DataPage021.rows) remaining 292 509 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage020.rows_length,
        Merge06Part0014DataPage021.rows_length, Nat.reduceAdd] using
        (show 292 + 509 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    19967).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 38 + 511)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 38 511 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 40)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage038.rows ++
        (Merge05Part0030DataPage039.rows ++ remaining)).drop 511).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage038.rows ++
      Merge05Part0030DataPage039.rows) remaining 511 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage038.rows_length,
        Merge05Part0030DataPage039.rows_length, Nat.reduceAdd] using
        (show 511 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1021) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice039

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice040

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 944
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 11041).take 437)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 20479).take 507) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    11041).take 437) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 21 + 289)).take 437 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 21 289 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 23)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage021.rows ++
        (Merge06Part0014DataPage022.rows ++ remaining)).drop 289).take 437) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage021.rows ++
      Merge06Part0014DataPage022.rows) remaining 289 437 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage021.rows_length,
        Merge06Part0014DataPage022.rows_length, Nat.reduceAdd] using
        (show 289 + 437 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    20479).take 507) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 39 + 511)).take 507 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 39 511 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 41)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage039.rows ++
        (Merge05Part0030DataPage040.rows ++ remaining)).drop 511).take 507) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage039.rows ++
      Merge05Part0030DataPage040.rows) remaining 511 507 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage039.rows_length,
        Merge05Part0030DataPage040.rows_length, Nat.reduceAdd] using
        (show 511 + 507 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 944) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice040

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice041

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 968
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 11478).take 456)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 20986).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    11478).take 456) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 22 + 214)).take 456 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 22 214 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 24)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage022.rows ++
        (Merge06Part0014DataPage023.rows ++ remaining)).drop 214).take 456) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage022.rows ++
      Merge06Part0014DataPage023.rows) remaining 214 456 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage022.rows_length,
        Merge06Part0014DataPage023.rows_length, Nat.reduceAdd] using
        (show 214 + 456 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    20986).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 40 + 506)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 40 506 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 42)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage040.rows ++
        (Merge05Part0030DataPage041.rows ++ remaining)).drop 506).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage040.rows ++
      Merge05Part0030DataPage041.rows) remaining 506 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage040.rows_length,
        Merge05Part0030DataPage041.rows_length, Nat.reduceAdd] using
        (show 506 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 968) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice041

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice042

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 989
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 11934).take 478)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 21498).take 511) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    11934).take 478) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 23 + 158)).take 478 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 23 158 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 25)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage023.rows ++
        (Merge06Part0014DataPage024.rows ++ remaining)).drop 158).take 478) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage023.rows ++
      Merge06Part0014DataPage024.rows) remaining 158 478 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage023.rows_length,
        Merge06Part0014DataPage024.rows_length, Nat.reduceAdd] using
        (show 158 + 478 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    21498).take 511) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 41 + 506)).take 511 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 41 506 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 43)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage041.rows ++
        (Merge05Part0030DataPage042.rows ++ remaining)).drop 506).take 511) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage041.rows ++
      Merge05Part0030DataPage042.rows) remaining 506 511 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage041.rows_length,
        Merge05Part0030DataPage042.rows_length, Nat.reduceAdd] using
        (show 506 + 511 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 989) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice042

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice043

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 998
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 12412).take 486)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 22009).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    12412).take 486) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 24 + 124)).take 486 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 24 124 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 26)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage024.rows ++
        (Merge06Part0014DataPage025.rows ++ remaining)).drop 124).take 486) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage024.rows ++
      Merge06Part0014DataPage025.rows) remaining 124 486 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage024.rows_length,
        Merge06Part0014DataPage025.rows_length, Nat.reduceAdd] using
        (show 124 + 486 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    22009).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 42 + 505)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 42 505 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 44)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage042.rows ++
        (Merge05Part0030DataPage043.rows ++ remaining)).drop 505).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage042.rows ++
      Merge05Part0030DataPage043.rows) remaining 505 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage042.rows_length,
        Merge05Part0030DataPage043.rows_length, Nat.reduceAdd] using
        (show 505 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 998) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice043

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice044

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 974
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 12898).take 464)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 22521).take 510) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    12898).take 464) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 25 + 98)).take 464 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 25 98 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 27)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage025.rows ++
        (Merge06Part0014DataPage026.rows ++ remaining)).drop 98).take 464) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage025.rows ++
      Merge06Part0014DataPage026.rows) remaining 98 464 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage025.rows_length,
        Merge06Part0014DataPage026.rows_length, Nat.reduceAdd] using
        (show 98 + 464 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    22521).take 510) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 43 + 505)).take 510 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 43 505 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 45)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage043.rows ++
        (Merge05Part0030DataPage044.rows ++ remaining)).drop 505).take 510) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage043.rows ++
      Merge05Part0030DataPage044.rows) remaining 505 510 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage043.rows_length,
        Merge05Part0030DataPage044.rows_length, Nat.reduceAdd] using
        (show 505 + 510 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 974) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice044

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice045

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 13362).take 486)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 23031).take 493) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    13362).take 486) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 26 + 50)).take 486 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 26 50 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 28)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage026.rows ++
        (Merge06Part0014DataPage027.rows ++ remaining)).drop 50).take 486) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage026.rows ++
      Merge06Part0014DataPage027.rows) remaining 50 486 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage026.rows_length,
        Merge06Part0014DataPage027.rows_length, Nat.reduceAdd] using
        (show 50 + 486 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    23031).take 493) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 44 + 503)).take 493 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 44 503 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 46)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage044.rows ++
        (Merge05Part0030DataPage045.rows ++ remaining)).drop 503).take 493) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage044.rows ++
      Merge05Part0030DataPage045.rows) remaining 503 493 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage044.rows_length,
        Merge05Part0030DataPage045.rows_length, Nat.reduceAdd] using
        (show 503 + 493 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 979) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice045
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007DataProject030To037 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice030

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 997
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 6459).take 485)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 15360).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    6459).take 485) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 12 + 315)).take 485 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 12 315 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 14)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage012.rows ++
        (Merge06Part0014DataPage013.rows ++ remaining)).drop 315).take 485) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage012.rows ++
      Merge06Part0014DataPage013.rows) remaining 315 485 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage012.rows_length,
        Merge06Part0014DataPage013.rows_length, Nat.reduceAdd] using
        (show 315 + 485 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    15360).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 30 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 30 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 31)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage030.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage030.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage030.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 997) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice030

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice031

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 894
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 6944).take 382)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 15872).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    6944).take 382) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 13 + 288)).take 382 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 13 288 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 15)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage013.rows ++
        (Merge06Part0014DataPage014.rows ++ remaining)).drop 288).take 382) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage013.rows ++
      Merge06Part0014DataPage014.rows) remaining 288 382 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage013.rows_length,
        Merge06Part0014DataPage014.rows_length, Nat.reduceAdd] using
        (show 288 + 382 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    15872).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 31 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 31 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 32)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage031.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage031.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage031.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 894) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice031

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice032

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 930
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 7326).take 418)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 16384).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    7326).take 418) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 14 + 158)).take 418 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 14 158 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 16)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage014.rows ++
        (Merge06Part0014DataPage015.rows ++ remaining)).drop 158).take 418) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage014.rows ++
      Merge06Part0014DataPage015.rows) remaining 158 418 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage014.rows_length,
        Merge06Part0014DataPage015.rows_length, Nat.reduceAdd] using
        (show 158 + 418 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    16384).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 32 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 32 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 33)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage032.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage032.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage032.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 930) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice032

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice033

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 889
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 7744).take 377)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 16896).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    7744).take 377) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 15 + 64)).take 377 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 15 64 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 16)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage015.rows ++ remaining).drop 64).take 377) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage015.rows
      remaining 64 377 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage015.rows_length] using
        (show 64 + 377 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    16896).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 33 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 33 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 34)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage033.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage033.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage033.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 889) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice033

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice034

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 948
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 8121).take 437)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 17408).take 511) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    8121).take 437) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 15 + 441)).take 437 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 15 441 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 17)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage015.rows ++
        (Merge06Part0014DataPage016.rows ++ remaining)).drop 441).take 437) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage015.rows ++
      Merge06Part0014DataPage016.rows) remaining 441 437 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage015.rows_length,
        Merge06Part0014DataPage016.rows_length, Nat.reduceAdd] using
        (show 441 + 437 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    17408).take 511) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 34 + 0)).take 511 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 34 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 35)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage034.rows ++ remaining).drop 0).take 511) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage034.rows
      remaining 0 511 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage034.rows_length] using
        (show 0 + 511 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 948) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice034

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice035

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 8558).take 500)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 17919).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    8558).take 500) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 16 + 366)).take 500 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 16 366 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 18)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage016.rows ++
        (Merge06Part0014DataPage017.rows ++ remaining)).drop 366).take 500) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage016.rows ++
      Merge06Part0014DataPage017.rows) remaining 366 500 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage016.rows_length,
        Merge06Part0014DataPage017.rows_length, Nat.reduceAdd] using
        (show 366 + 500 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    17919).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 34 + 511)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 34 511 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 36)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage034.rows ++
        (Merge05Part0030DataPage035.rows ++ remaining)).drop 511).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage034.rows ++
      Merge05Part0030DataPage035.rows) remaining 511 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage034.rows_length,
        Merge05Part0030DataPage035.rows_length, Nat.reduceAdd] using
        (show 511 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1012) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice035

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice036

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1001
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 9058).take 489)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 18431).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    9058).take 489) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 17 + 354)).take 489 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 17 354 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 19)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage017.rows ++
        (Merge06Part0014DataPage018.rows ++ remaining)).drop 354).take 489) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage017.rows ++
      Merge06Part0014DataPage018.rows) remaining 354 489 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage017.rows_length,
        Merge06Part0014DataPage018.rows_length, Nat.reduceAdd] using
        (show 354 + 489 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    18431).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 35 + 511)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 35 511 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 37)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage035.rows ++
        (Merge05Part0030DataPage036.rows ++ remaining)).drop 511).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage035.rows ++
      Merge05Part0030DataPage036.rows) remaining 511 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage035.rows_length,
        Merge05Part0030DataPage036.rows_length, Nat.reduceAdd] using
        (show 511 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1001) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice036

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice037

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1006
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 9547).take 494)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 18943).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    9547).take 494) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 18 + 331)).take 494 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 18 331 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 20)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage018.rows ++
        (Merge06Part0014DataPage019.rows ++ remaining)).drop 331).take 494) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage018.rows ++
      Merge06Part0014DataPage019.rows) remaining 331 494 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage018.rows_length,
        Merge06Part0014DataPage019.rows_length, Nat.reduceAdd] using
        (show 331 + 494 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    18943).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 36 + 511)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 36 511 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 38)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage036.rows ++
        (Merge05Part0030DataPage037.rows ++ remaining)).drop 511).take 512) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge05Part0030DataPage036.rows ++
      Merge05Part0030DataPage037.rows) remaining 511 512 ?_).trans ?_
    · simpa only [List.length_append, Merge05Part0030DataPage036.rows_length,
        Merge05Part0030DataPage037.rows_length, Nat.reduceAdd] using
        (show 511 + 512 ≤ 1024 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1006) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice037
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007DataProject022To029 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice022

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1010
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 2842).take 498)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 11264).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    2842).take 498) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 5 + 282)).take 498 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 5 282 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 7)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage005.rows ++
        (Merge06Part0014DataPage006.rows ++ remaining)).drop 282).take 498) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage005.rows ++
      Merge06Part0014DataPage006.rows) remaining 282 498 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage005.rows_length,
        Merge06Part0014DataPage006.rows_length, Nat.reduceAdd] using
        (show 282 + 498 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    11264).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 22 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 22 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 23)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage022.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage022.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage022.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1010) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice022

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice023

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1004
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 3340).take 492)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 11776).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    3340).take 492) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 6 + 268)).take 492 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 6 268 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 8)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage006.rows ++
        (Merge06Part0014DataPage007.rows ++ remaining)).drop 268).take 492) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage006.rows ++
      Merge06Part0014DataPage007.rows) remaining 268 492 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage006.rows_length,
        Merge06Part0014DataPage007.rows_length, Nat.reduceAdd] using
        (show 268 + 492 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    11776).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 23 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 23 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 24)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage023.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage023.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage023.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 1004) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice023

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice024

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 957
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 3832).take 445)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 12288).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    3832).take 445) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 7 + 248)).take 445 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 7 248 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 9)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage007.rows ++
        (Merge06Part0014DataPage008.rows ++ remaining)).drop 248).take 445) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage007.rows ++
      Merge06Part0014DataPage008.rows) remaining 248 445 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage007.rows_length,
        Merge06Part0014DataPage008.rows_length, Nat.reduceAdd] using
        (show 248 + 445 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    12288).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 24 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 24 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 25)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage024.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage024.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage024.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 957) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice024

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice025

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 955
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 4277).take 443)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 12800).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    4277).take 443) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 8 + 181)).take 443 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 8 181 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 10)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage008.rows ++
        (Merge06Part0014DataPage009.rows ++ remaining)).drop 181).take 443) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage008.rows ++
      Merge06Part0014DataPage009.rows) remaining 181 443 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage008.rows_length,
        Merge06Part0014DataPage009.rows_length, Nat.reduceAdd] using
        (show 181 + 443 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    12800).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 25 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 25 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 26)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage025.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage025.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage025.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 955) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice025

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice026

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 952
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 4720).take 440)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 13312).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    4720).take 440) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 9 + 112)).take 440 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 9 112 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 11)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage009.rows ++
        (Merge06Part0014DataPage010.rows ++ remaining)).drop 112).take 440) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage009.rows ++
      Merge06Part0014DataPage010.rows) remaining 112 440 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage009.rows_length,
        Merge06Part0014DataPage010.rows_length, Nat.reduceAdd] using
        (show 112 + 440 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    13312).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 26 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 26 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 27)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage026.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage026.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage026.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 952) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice026

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice027

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 970
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 5160).take 458)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 13824).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    5160).take 458) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 10 + 40)).take 458 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 10 40 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 11)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage010.rows ++ remaining).drop 40).take 458) = _
    refine (DataOnlyMerge.takeWithinPage Merge06Part0014DataPage010.rows
      remaining 40 458 ?_).trans ?_
    · simpa only [Merge06Part0014DataPage010.rows_length] using
        (show 40 + 458 ≤ 512 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    13824).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 27 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 27 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 28)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage027.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage027.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage027.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 970) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice027

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice028

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 998
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 5618).take 486)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 14336).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    5618).take 486) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 10 + 498)).take 486 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 10 498 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 12)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage010.rows ++
        (Merge06Part0014DataPage011.rows ++ remaining)).drop 498).take 486) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage010.rows ++
      Merge06Part0014DataPage011.rows) remaining 498 486 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage010.rows_length,
        Merge06Part0014DataPage011.rows_length, Nat.reduceAdd] using
        (show 498 + 486 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    14336).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 28 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 28 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 29)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage028.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage028.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage028.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 998) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice028

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007Slice029

theorem checked : EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 867
    ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop 6104).take 355)
      ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop 14848).take 512) =
      rows := by
  have leftEq : ((EN.Certificate.ReplayResidualRows.Merge06Part0014DataTable.rows.drop
    6104).take 355) = leftDataWindow := by
    rw [Merge06Part0014DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage).drop (512 * 11 + 472)).take 355 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge06Part0014DataTable.fullPages
      Merge06Part0014DataTable.lastPage 11 472 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge06Part0014DataTable.fullPages.drop 13)
      Merge06Part0014DataTable.lastPage
    change (((Merge06Part0014DataPage011.rows ++
        (Merge06Part0014DataPage012.rows ++ remaining)).drop 472).take 355) = _
    rw [← List.append_assoc]
    refine (DataOnlyMerge.takeWithinPage (Merge06Part0014DataPage011.rows ++
      Merge06Part0014DataPage012.rows) remaining 472 355 ?_).trans ?_
    · simpa only [List.length_append, Merge06Part0014DataPage011.rows_length,
        Merge06Part0014DataPage012.rows_length, Nat.reduceAdd] using
        (show 472 + 355 ≤ 1024 from by decide)
    · rfl
  have rightEq : ((EN.Certificate.ReplayResidualRows.Merge05Part0030DataTable.rows.drop
    14848).take 512) = rightDataWindow := by
    rw [Merge05Part0030DataTable.rows_eq_gather]
    change ((DataOnlyMerge.gather Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage).drop (512 * 29 + 0)).take 512 = _
    rw [DataOnlyMerge.dropFullPagesOffset Merge05Part0030DataTable.fullPages
      Merge05Part0030DataTable.lastPage 29 0 (by decide)]
    let remaining := DataOnlyMerge.gather (Merge05Part0030DataTable.fullPages.drop 30)
      Merge05Part0030DataTable.lastPage
    change (((Merge05Part0030DataPage029.rows ++ remaining).drop 0).take 512) = _
    refine (DataOnlyMerge.takeWithinPage Merge05Part0030DataPage029.rows
      remaining 0 512 ?_).trans ?_
    · simpa only [Merge05Part0030DataPage029.rows_length] using
        (show 0 + 512 ≤ 512 from by decide)
    · rfl
  exact (EN.Certificate.DataOnlyMerge.congrArg₂ (EN.Certificate.DataOnlyMerge.mergeCollected
    EN.Certificate.DataOnlyMerge.replayPatternDescending 867) leftEq rightEq).trans dataChecked

end EN.Certificate.ReplayResidualRows.Merge07Part0007Slice029
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps022To029 -/
section
/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps086To093 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt093 :
    prefix093 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 93)
      (leftInput.drop 34878) (rightInput.drop 46587) = rows := by
  change prefix093 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((252, 24) :: schedule.drop 94) (leftInput.drop 34878) (rightInput.drop 46587) = rows
  exact attachCheckedSlice leftInput rightInput prefix093
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093.rows rows
    34878 46587 252 24 35130 46611 (schedule.drop 94) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice093.checked)
    foldAt094

theorem foldAt092 :
    prefix092 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 92)
      (leftInput.drop 34391) (rightInput.drop 46205) = rows := by
  change prefix092 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((487, 382) :: schedule.drop 93) (leftInput.drop 34391) (rightInput.drop 46205) = rows
  exact attachCheckedSlice leftInput rightInput prefix092
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092.rows rows
    34391 46205 487 382 34878 46587 (schedule.drop 93) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice092.checked)
    foldAt093

theorem foldAt091 :
    prefix091 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 91)
      (leftInput.drop 33900) (rightInput.drop 45943) = rows := by
  change prefix091 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((491, 262) :: schedule.drop 92) (leftInput.drop 33900) (rightInput.drop 45943) = rows
  exact attachCheckedSlice leftInput rightInput prefix091
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091.rows rows
    33900 45943 491 262 34391 46205 (schedule.drop 92) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice091.checked)
    foldAt092

theorem foldAt090 :
    prefix090 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 90)
      (leftInput.drop 33446) (rightInput.drop 45431) = rows := by
  change prefix090 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((454, 512) :: schedule.drop 91) (leftInput.drop 33446) (rightInput.drop 45431) = rows
  exact attachCheckedSlice leftInput rightInput prefix090
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090.rows rows
    33446 45431 454 512 33900 45943 (schedule.drop 91) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice090.checked)
    foldAt091

theorem foldAt089 :
    prefix089 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 89)
      (leftInput.drop 32992) (rightInput.drop 44919) = rows := by
  change prefix089 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((454, 512) :: schedule.drop 90) (leftInput.drop 32992) (rightInput.drop 44919) = rows
  exact attachCheckedSlice leftInput rightInput prefix089
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089.rows rows
    32992 44919 454 512 33446 45431 (schedule.drop 90) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice089.checked)
    foldAt090

theorem foldAt088 :
    prefix088 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 88)
      (leftInput.drop 32530) (rightInput.drop 44407) = rows := by
  change prefix088 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((462, 512) :: schedule.drop 89) (leftInput.drop 32530) (rightInput.drop 44407) = rows
  exact attachCheckedSlice leftInput rightInput prefix088
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088.rows rows
    32530 44407 462 512 32992 44919 (schedule.drop 89) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice088.checked)
    foldAt089

theorem foldAt087 :
    prefix087 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 87)
      (leftInput.drop 32066) (rightInput.drop 43895) = rows := by
  change prefix087 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((464, 512) :: schedule.drop 88) (leftInput.drop 32066) (rightInput.drop 43895) = rows
  exact attachCheckedSlice leftInput rightInput prefix087
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087.rows rows
    32066 43895 464 512 32530 44407 (schedule.drop 88) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice087.checked)
    foldAt088

theorem foldAt086 :
    prefix086 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 86)
      (leftInput.drop 31617) (rightInput.drop 43453) = rows := by
  change prefix086 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((449, 442) :: schedule.drop 87) (leftInput.drop 31617) (rightInput.drop 43453) = rows
  exact attachCheckedSlice leftInput rightInput prefix086
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086.rows rows
    31617 43453 449 442 32066 43895 (schedule.drop 87) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice086.checked)
    foldAt087

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps078To085 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt085 :
    prefix085 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 85)
      (leftInput.drop 31133) (rightInput.drop 43044) = rows := by
  change prefix085 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((484, 409) :: schedule.drop 86) (leftInput.drop 31133) (rightInput.drop 43044) = rows
  exact attachCheckedSlice leftInput rightInput prefix085
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085.rows rows
    31133 43044 484 409 31617 43453 (schedule.drop 86) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice085.checked)
    foldAt086

theorem foldAt084 :
    prefix084 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 84)
      (leftInput.drop 30643) (rightInput.drop 42616) = rows := by
  change prefix084 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((490, 428) :: schedule.drop 85) (leftInput.drop 30643) (rightInput.drop 42616) = rows
  exact attachCheckedSlice leftInput rightInput prefix084
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084.rows rows
    30643 42616 490 428 31133 43044 (schedule.drop 85) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice084.checked)
    foldAt085

theorem foldAt083 :
    prefix083 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 83)
      (leftInput.drop 30194) (rightInput.drop 42161) = rows := by
  change prefix083 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((449, 455) :: schedule.drop 84) (leftInput.drop 30194) (rightInput.drop 42161) = rows
  exact attachCheckedSlice leftInput rightInput prefix083
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083.rows rows
    30194 42161 449 455 30643 42616 (schedule.drop 84) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice083.checked)
    foldAt084

theorem foldAt082 :
    prefix082 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 82)
      (leftInput.drop 29712) (rightInput.drop 41667) = rows := by
  change prefix082 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((482, 494) :: schedule.drop 83) (leftInput.drop 29712) (rightInput.drop 41667) = rows
  exact attachCheckedSlice leftInput rightInput prefix082
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082.rows rows
    29712 41667 482 494 30194 42161 (schedule.drop 83) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice082.checked)
    foldAt083

theorem foldAt081 :
    prefix081 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 81)
      (leftInput.drop 29261) (rightInput.drop 41175) = rows := by
  change prefix081 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((451, 492) :: schedule.drop 82) (leftInput.drop 29261) (rightInput.drop 41175) = rows
  exact attachCheckedSlice leftInput rightInput prefix081
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081.rows rows
    29261 41175 451 492 29712 41667 (schedule.drop 82) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice081.checked)
    foldAt082

theorem foldAt080 :
    prefix080 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 80)
      (leftInput.drop 28780) (rightInput.drop 40663) = rows := by
  change prefix080 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((481, 512) :: schedule.drop 81) (leftInput.drop 28780) (rightInput.drop 40663) = rows
  exact attachCheckedSlice leftInput rightInput prefix080
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080.rows rows
    28780 40663 481 512 29261 41175 (schedule.drop 81) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice080.checked)
    foldAt081

theorem foldAt079 :
    prefix079 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 79)
      (leftInput.drop 28302) (rightInput.drop 40169) = rows := by
  change prefix079 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((478, 494) :: schedule.drop 80) (leftInput.drop 28302) (rightInput.drop 40169) = rows
  exact attachCheckedSlice leftInput rightInput prefix079
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079.rows rows
    28302 40169 478 494 28780 40663 (schedule.drop 80) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice079.checked)
    foldAt080

theorem foldAt078 :
    prefix078 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 78)
      (leftInput.drop 27802) (rightInput.drop 39657) = rows := by
  change prefix078 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((500, 512) :: schedule.drop 79) (leftInput.drop 27802) (rightInput.drop 39657) = rows
  exact attachCheckedSlice leftInput rightInput prefix078
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078.rows rows
    27802 39657 500 512 28302 40169 (schedule.drop 79) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice078.checked)
    foldAt079

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps070To077 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt077 :
    prefix077 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 77)
      (leftInput.drop 27326) (rightInput.drop 39146) = rows := by
  change prefix077 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((476, 511) :: schedule.drop 78) (leftInput.drop 27326) (rightInput.drop 39146) = rows
  exact attachCheckedSlice leftInput rightInput prefix077
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077.rows rows
    27326 39146 476 511 27802 39657 (schedule.drop 78) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice077.checked)
    foldAt078

theorem foldAt076 :
    prefix076 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 76)
      (leftInput.drop 26854) (rightInput.drop 38637) = rows := by
  change prefix076 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((472, 509) :: schedule.drop 77) (leftInput.drop 26854) (rightInput.drop 38637) = rows
  exact attachCheckedSlice leftInput rightInput prefix076
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076.rows rows
    26854 38637 472 509 27326 39146 (schedule.drop 77) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice076.checked)
    foldAt077

theorem foldAt075 :
    prefix075 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 75)
      (leftInput.drop 26445) (rightInput.drop 38134) = rows := by
  change prefix075 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((409, 503) :: schedule.drop 76) (leftInput.drop 26445) (rightInput.drop 38134) = rows
  exact attachCheckedSlice leftInput rightInput prefix075
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075.rows rows
    26445 38134 409 503 26854 38637 (schedule.drop 76) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice075.checked)
    foldAt076

theorem foldAt074 :
    prefix074 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 74)
      (leftInput.drop 25938) (rightInput.drop 37629) = rows := by
  change prefix074 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((507, 505) :: schedule.drop 75) (leftInput.drop 25938) (rightInput.drop 37629) = rows
  exact attachCheckedSlice leftInput rightInput prefix074
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074.rows rows
    25938 37629 507 505 26445 38134 (schedule.drop 75) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice074.checked)
    foldAt075

theorem foldAt073 :
    prefix073 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 73)
      (leftInput.drop 25454) (rightInput.drop 37117) = rows := by
  change prefix073 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((484, 512) :: schedule.drop 74) (leftInput.drop 25454) (rightInput.drop 37117) = rows
  exact attachCheckedSlice leftInput rightInput prefix073
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073.rows rows
    25454 37117 484 512 25938 37629 (schedule.drop 74) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice073.checked)
    foldAt074

theorem foldAt072 :
    prefix072 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 72)
      (leftInput.drop 24970) (rightInput.drop 36605) = rows := by
  change prefix072 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((484, 512) :: schedule.drop 73) (leftInput.drop 24970) (rightInput.drop 36605) = rows
  exact attachCheckedSlice leftInput rightInput prefix072
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072.rows rows
    24970 36605 484 512 25454 37117 (schedule.drop 73) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice072.checked)
    foldAt073

theorem foldAt071 :
    prefix071 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 71)
      (leftInput.drop 24524) (rightInput.drop 36093) = rows := by
  change prefix071 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((446, 512) :: schedule.drop 72) (leftInput.drop 24524) (rightInput.drop 36093) = rows
  exact attachCheckedSlice leftInput rightInput prefix071
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071.rows rows
    24524 36093 446 512 24970 36605 (schedule.drop 72) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice071.checked)
    foldAt072

theorem foldAt070 :
    prefix070 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 70)
      (leftInput.drop 24143) (rightInput.drop 35581) = rows := by
  change prefix070 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((381, 512) :: schedule.drop 71) (leftInput.drop 24143) (rightInput.drop 35581) = rows
  exact attachCheckedSlice leftInput rightInput prefix070
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070.rows rows
    24143 35581 381 512 24524 36093 (schedule.drop 71) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice070.checked)
    foldAt071

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps062To069 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt069 :
    prefix069 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 69)
      (leftInput.drop 23751) (rightInput.drop 35069) = rows := by
  change prefix069 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((392, 512) :: schedule.drop 70) (leftInput.drop 23751) (rightInput.drop 35069) = rows
  exact attachCheckedSlice leftInput rightInput prefix069
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069.rows rows
    23751 35069 392 512 24143 35581 (schedule.drop 70) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice069.checked)
    foldAt070

theorem foldAt068 :
    prefix068 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 68)
      (leftInput.drop 23268) (rightInput.drop 34557) = rows := by
  change prefix068 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((483, 512) :: schedule.drop 69) (leftInput.drop 23268) (rightInput.drop 34557) = rows
  exact attachCheckedSlice leftInput rightInput prefix068
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068.rows rows
    23268 34557 483 512 23751 35069 (schedule.drop 69) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice068.checked)
    foldAt069

theorem foldAt067 :
    prefix067 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 67)
      (leftInput.drop 22816) (rightInput.drop 34045) = rows := by
  change prefix067 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((452, 512) :: schedule.drop 68) (leftInput.drop 22816) (rightInput.drop 34045) = rows
  exact attachCheckedSlice leftInput rightInput prefix067
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067.rows rows
    22816 34045 452 512 23268 34557 (schedule.drop 68) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice067.checked)
    foldAt068

theorem foldAt066 :
    prefix066 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 66)
      (leftInput.drop 22363) (rightInput.drop 33533) = rows := by
  change prefix066 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((453, 512) :: schedule.drop 67) (leftInput.drop 22363) (rightInput.drop 33533) = rows
  exact attachCheckedSlice leftInput rightInput prefix066
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066.rows rows
    22363 33533 453 512 22816 34045 (schedule.drop 67) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice066.checked)
    foldAt067

theorem foldAt065 :
    prefix065 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 65)
      (leftInput.drop 22029) (rightInput.drop 33021) = rows := by
  change prefix065 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((334, 512) :: schedule.drop 66) (leftInput.drop 22029) (rightInput.drop 33021) = rows
  exact attachCheckedSlice leftInput rightInput prefix065
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065.rows rows
    22029 33021 334 512 22363 33533 (schedule.drop 66) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice065.checked)
    foldAt066

theorem foldAt064 :
    prefix064 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 64)
      (leftInput.drop 21658) (rightInput.drop 32509) = rows := by
  change prefix064 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((371, 512) :: schedule.drop 65) (leftInput.drop 21658) (rightInput.drop 32509) = rows
  exact attachCheckedSlice leftInput rightInput prefix064
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064.rows rows
    21658 32509 371 512 22029 33021 (schedule.drop 65) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice064.checked)
    foldAt065

theorem foldAt063 :
    prefix063 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 63)
      (leftInput.drop 21400) (rightInput.drop 31997) = rows := by
  change prefix063 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((258, 512) :: schedule.drop 64) (leftInput.drop 21400) (rightInput.drop 31997) = rows
  exact attachCheckedSlice leftInput rightInput prefix063
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063.rows rows
    21400 31997 258 512 21658 32509 (schedule.drop 64) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice063.checked)
    foldAt064

theorem foldAt062 :
    prefix062 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 62)
      (leftInput.drop 21158) (rightInput.drop 31528) = rows := by
  change prefix062 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((242, 469) :: schedule.drop 63) (leftInput.drop 21158) (rightInput.drop 31528) = rows
  exact attachCheckedSlice leftInput rightInput prefix062
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062.rows rows
    21158 31528 242 469 21400 31997 (schedule.drop 63) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice062.checked)
    foldAt063

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps054To061 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt061 :
    prefix061 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 61)
      (leftInput.drop 20660) (rightInput.drop 31063) = rows := by
  change prefix061 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((498, 465) :: schedule.drop 62) (leftInput.drop 20660) (rightInput.drop 31063) = rows
  exact attachCheckedSlice leftInput rightInput prefix061
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice061.rows rows
    20660 31063 498 465 21158 31528 (schedule.drop 62) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice061.checked)
    foldAt062

theorem foldAt060 :
    prefix060 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 60)
      (leftInput.drop 20192) (rightInput.drop 30581) = rows := by
  change prefix060 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((468, 482) :: schedule.drop 61) (leftInput.drop 20192) (rightInput.drop 30581) = rows
  exact attachCheckedSlice leftInput rightInput prefix060
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice060.rows rows
    20192 30581 468 482 20660 31063 (schedule.drop 61) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice060.checked)
    foldAt061

theorem foldAt059 :
    prefix059 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 59)
      (leftInput.drop 19771) (rightInput.drop 30071) = rows := by
  change prefix059 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((421, 510) :: schedule.drop 60) (leftInput.drop 19771) (rightInput.drop 30071) = rows
  exact attachCheckedSlice leftInput rightInput prefix059
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice059.rows rows
    19771 30071 421 510 20192 30581 (schedule.drop 60) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice059.checked)
    foldAt060

theorem foldAt058 :
    prefix058 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 58)
      (leftInput.drop 19297) (rightInput.drop 29587) = rows := by
  change prefix058 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((474, 484) :: schedule.drop 59) (leftInput.drop 19297) (rightInput.drop 29587) = rows
  exact attachCheckedSlice leftInput rightInput prefix058
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice058.rows rows
    19297 29587 474 484 19771 30071 (schedule.drop 59) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice058.checked)
    foldAt059

theorem foldAt057 :
    prefix057 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 57)
      (leftInput.drop 18823) (rightInput.drop 29086) = rows := by
  change prefix057 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((474, 501) :: schedule.drop 58) (leftInput.drop 18823) (rightInput.drop 29086) = rows
  exact attachCheckedSlice leftInput rightInput prefix057
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice057.rows rows
    18823 29086 474 501 19297 29587 (schedule.drop 58) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice057.checked)
    foldAt058

theorem foldAt056 :
    prefix056 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 56)
      (leftInput.drop 18347) (rightInput.drop 28593) = rows := by
  change prefix056 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((476, 493) :: schedule.drop 57) (leftInput.drop 18347) (rightInput.drop 28593) = rows
  exact attachCheckedSlice leftInput rightInput prefix056
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice056.rows rows
    18347 28593 476 493 18823 29086 (schedule.drop 57) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice056.checked)
    foldAt057

theorem foldAt055 :
    prefix055 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 55)
      (leftInput.drop 17906) (rightInput.drop 28082) = rows := by
  change prefix055 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((441, 511) :: schedule.drop 56) (leftInput.drop 17906) (rightInput.drop 28082) = rows
  exact attachCheckedSlice leftInput rightInput prefix055
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice055.rows rows
    17906 28082 441 511 18347 28593 (schedule.drop 56) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice055.checked)
    foldAt056

theorem foldAt054 :
    prefix054 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 54)
      (leftInput.drop 17429) (rightInput.drop 27573) = rows := by
  change prefix054 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((477, 509) :: schedule.drop 55) (leftInput.drop 17429) (rightInput.drop 27573) = rows
  exact attachCheckedSlice leftInput rightInput prefix054
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice054.rows rows
    17429 27573 477 509 17906 28082 (schedule.drop 55) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice054.checked)
    foldAt055

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps046To053 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt053 :
    prefix053 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 53)
      (leftInput.drop 16924) (rightInput.drop 27061) = rows := by
  change prefix053 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((505, 512) :: schedule.drop 54) (leftInput.drop 16924) (rightInput.drop 27061) = rows
  exact attachCheckedSlice leftInput rightInput prefix053
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice053.rows rows
    16924 27061 505 512 17429 27573 (schedule.drop 54) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice053.checked)
    foldAt054

theorem foldAt052 :
    prefix052 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 52)
      (leftInput.drop 16548) (rightInput.drop 26549) = rows := by
  change prefix052 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((376, 512) :: schedule.drop 53) (leftInput.drop 16548) (rightInput.drop 26549) = rows
  exact attachCheckedSlice leftInput rightInput prefix052
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice052.rows rows
    16548 26549 376 512 16924 27061 (schedule.drop 53) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice052.checked)
    foldAt053

theorem foldAt051 :
    prefix051 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 51)
      (leftInput.drop 16129) (rightInput.drop 26055) = rows := by
  change prefix051 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((419, 494) :: schedule.drop 52) (leftInput.drop 16129) (rightInput.drop 26055) = rows
  exact attachCheckedSlice leftInput rightInput prefix051
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice051.rows rows
    16129 26055 419 494 16548 26549 (schedule.drop 52) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice051.checked)
    foldAt052

theorem foldAt050 :
    prefix050 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 50)
      (leftInput.drop 15667) (rightInput.drop 25567) = rows := by
  change prefix050 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((462, 488) :: schedule.drop 51) (leftInput.drop 15667) (rightInput.drop 25567) = rows
  exact attachCheckedSlice leftInput rightInput prefix050
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice050.rows rows
    15667 25567 462 488 16129 26055 (schedule.drop 51) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice050.checked)
    foldAt051

theorem foldAt049 :
    prefix049 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 49)
      (leftInput.drop 15216) (rightInput.drop 25058) = rows := by
  change prefix049 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((451, 509) :: schedule.drop 50) (leftInput.drop 15216) (rightInput.drop 25058) = rows
  exact attachCheckedSlice leftInput rightInput prefix049
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice049.rows rows
    15216 25058 451 509 15667 25567 (schedule.drop 50) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice049.checked)
    foldAt050

theorem foldAt048 :
    prefix048 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 48)
      (leftInput.drop 14776) (rightInput.drop 24547) = rows := by
  change prefix048 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((440, 511) :: schedule.drop 49) (leftInput.drop 14776) (rightInput.drop 24547) = rows
  exact attachCheckedSlice leftInput rightInput prefix048
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice048.rows rows
    14776 24547 440 511 15216 25058 (schedule.drop 49) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice048.checked)
    foldAt049

theorem foldAt047 :
    prefix047 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 47)
      (leftInput.drop 14309) (rightInput.drop 24035) = rows := by
  change prefix047 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((467, 512) :: schedule.drop 48) (leftInput.drop 14309) (rightInput.drop 24035) = rows
  exact attachCheckedSlice leftInput rightInput prefix047
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice047.rows rows
    14309 24035 467 512 14776 24547 (schedule.drop 48) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice047.checked)
    foldAt048

theorem foldAt046 :
    prefix046 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 46)
      (leftInput.drop 13848) (rightInput.drop 23524) = rows := by
  change prefix046 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((461, 511) :: schedule.drop 47) (leftInput.drop 13848) (rightInput.drop 23524) = rows
  exact attachCheckedSlice leftInput rightInput prefix046
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice046.rows rows
    13848 23524 461 511 14309 24035 (schedule.drop 47) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice046.checked)
    foldAt047

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps038To045 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt045 :
    prefix045 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 45)
      (leftInput.drop 13362) (rightInput.drop 23031) = rows := by
  change prefix045 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((486, 493) :: schedule.drop 46) (leftInput.drop 13362) (rightInput.drop 23031) = rows
  exact attachCheckedSlice leftInput rightInput prefix045
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice045.rows rows
    13362 23031 486 493 13848 23524 (schedule.drop 46) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice045.checked)
    foldAt046

theorem foldAt044 :
    prefix044 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 44)
      (leftInput.drop 12898) (rightInput.drop 22521) = rows := by
  change prefix044 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((464, 510) :: schedule.drop 45) (leftInput.drop 12898) (rightInput.drop 22521) = rows
  exact attachCheckedSlice leftInput rightInput prefix044
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice044.rows rows
    12898 22521 464 510 13362 23031 (schedule.drop 45) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice044.checked)
    foldAt045

theorem foldAt043 :
    prefix043 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 43)
      (leftInput.drop 12412) (rightInput.drop 22009) = rows := by
  change prefix043 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((486, 512) :: schedule.drop 44) (leftInput.drop 12412) (rightInput.drop 22009) = rows
  exact attachCheckedSlice leftInput rightInput prefix043
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice043.rows rows
    12412 22009 486 512 12898 22521 (schedule.drop 44) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice043.checked)
    foldAt044

theorem foldAt042 :
    prefix042 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 42)
      (leftInput.drop 11934) (rightInput.drop 21498) = rows := by
  change prefix042 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((478, 511) :: schedule.drop 43) (leftInput.drop 11934) (rightInput.drop 21498) = rows
  exact attachCheckedSlice leftInput rightInput prefix042
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice042.rows rows
    11934 21498 478 511 12412 22009 (schedule.drop 43) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice042.checked)
    foldAt043

theorem foldAt041 :
    prefix041 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 41)
      (leftInput.drop 11478) (rightInput.drop 20986) = rows := by
  change prefix041 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((456, 512) :: schedule.drop 42) (leftInput.drop 11478) (rightInput.drop 20986) = rows
  exact attachCheckedSlice leftInput rightInput prefix041
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice041.rows rows
    11478 20986 456 512 11934 21498 (schedule.drop 42) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice041.checked)
    foldAt042

theorem foldAt040 :
    prefix040 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 40)
      (leftInput.drop 11041) (rightInput.drop 20479) = rows := by
  change prefix040 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((437, 507) :: schedule.drop 41) (leftInput.drop 11041) (rightInput.drop 20479) = rows
  exact attachCheckedSlice leftInput rightInput prefix040
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice040.rows rows
    11041 20479 437 507 11478 20986 (schedule.drop 41) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice040.checked)
    foldAt041

theorem foldAt039 :
    prefix039 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 39)
      (leftInput.drop 10532) (rightInput.drop 19967) = rows := by
  change prefix039 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((509, 512) :: schedule.drop 40) (leftInput.drop 10532) (rightInput.drop 19967) = rows
  exact attachCheckedSlice leftInput rightInput prefix039
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice039.rows rows
    10532 19967 509 512 11041 20479 (schedule.drop 40) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice039.checked)
    foldAt040

theorem foldAt038 :
    prefix038 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 38)
      (leftInput.drop 10041) (rightInput.drop 19455) = rows := by
  change prefix038 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((491, 512) :: schedule.drop 39) (leftInput.drop 10041) (rightInput.drop 19455) = rows
  exact attachCheckedSlice leftInput rightInput prefix038
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice038.rows rows
    10041 19455 491 512 10532 19967 (schedule.drop 39) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice038.checked)
    foldAt039

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps030To037 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt037 :
    prefix037 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 37)
      (leftInput.drop 9547) (rightInput.drop 18943) = rows := by
  change prefix037 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((494, 512) :: schedule.drop 38) (leftInput.drop 9547) (rightInput.drop 18943) = rows
  exact attachCheckedSlice leftInput rightInput prefix037
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice037.rows rows
    9547 18943 494 512 10041 19455 (schedule.drop 38) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice037.checked)
    foldAt038

theorem foldAt036 :
    prefix036 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 36)
      (leftInput.drop 9058) (rightInput.drop 18431) = rows := by
  change prefix036 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((489, 512) :: schedule.drop 37) (leftInput.drop 9058) (rightInput.drop 18431) = rows
  exact attachCheckedSlice leftInput rightInput prefix036
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice036.rows rows
    9058 18431 489 512 9547 18943 (schedule.drop 37) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice036.checked)
    foldAt037

theorem foldAt035 :
    prefix035 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 35)
      (leftInput.drop 8558) (rightInput.drop 17919) = rows := by
  change prefix035 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((500, 512) :: schedule.drop 36) (leftInput.drop 8558) (rightInput.drop 17919) = rows
  exact attachCheckedSlice leftInput rightInput prefix035
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice035.rows rows
    8558 17919 500 512 9058 18431 (schedule.drop 36) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice035.checked)
    foldAt036

theorem foldAt034 :
    prefix034 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 34)
      (leftInput.drop 8121) (rightInput.drop 17408) = rows := by
  change prefix034 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((437, 511) :: schedule.drop 35) (leftInput.drop 8121) (rightInput.drop 17408) = rows
  exact attachCheckedSlice leftInput rightInput prefix034
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice034.rows rows
    8121 17408 437 511 8558 17919 (schedule.drop 35) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice034.checked)
    foldAt035

theorem foldAt033 :
    prefix033 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 33)
      (leftInput.drop 7744) (rightInput.drop 16896) = rows := by
  change prefix033 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((377, 512) :: schedule.drop 34) (leftInput.drop 7744) (rightInput.drop 16896) = rows
  exact attachCheckedSlice leftInput rightInput prefix033
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice033.rows rows
    7744 16896 377 512 8121 17408 (schedule.drop 34) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice033.checked)
    foldAt034

theorem foldAt032 :
    prefix032 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 32)
      (leftInput.drop 7326) (rightInput.drop 16384) = rows := by
  change prefix032 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((418, 512) :: schedule.drop 33) (leftInput.drop 7326) (rightInput.drop 16384) = rows
  exact attachCheckedSlice leftInput rightInput prefix032
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice032.rows rows
    7326 16384 418 512 7744 16896 (schedule.drop 33) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice032.checked)
    foldAt033

theorem foldAt031 :
    prefix031 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 31)
      (leftInput.drop 6944) (rightInput.drop 15872) = rows := by
  change prefix031 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((382, 512) :: schedule.drop 32) (leftInput.drop 6944) (rightInput.drop 15872) = rows
  exact attachCheckedSlice leftInput rightInput prefix031
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice031.rows rows
    6944 15872 382 512 7326 16384 (schedule.drop 32) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice031.checked)
    foldAt032

theorem foldAt030 :
    prefix030 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 30)
      (leftInput.drop 6459) (rightInput.drop 15360) = rows := by
  change prefix030 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((485, 512) :: schedule.drop 31) (leftInput.drop 6459) (rightInput.drop 15360) = rows
  exact attachCheckedSlice leftInput rightInput prefix030
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice030.rows rows
    6459 15360 485 512 6944 15872 (schedule.drop 31) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice030.checked)
    foldAt031

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge07Part0007FoldSplitSteps022To029 -/
section
section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit


theorem foldAt029 :
    prefix029 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 29)
      (leftInput.drop 6104) (rightInput.drop 14848) = rows := by
  change prefix029 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((355, 512) :: schedule.drop 30) (leftInput.drop 6104) (rightInput.drop 14848) = rows
  exact attachCheckedSlice leftInput rightInput prefix029
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice029.rows rows
    6104 14848 355 512 6459 15360 (schedule.drop 30) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice029.checked)
    foldAt030

theorem foldAt028 :
    prefix028 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 28)
      (leftInput.drop 5618) (rightInput.drop 14336) = rows := by
  change prefix028 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((486, 512) :: schedule.drop 29) (leftInput.drop 5618) (rightInput.drop 14336) = rows
  exact attachCheckedSlice leftInput rightInput prefix028
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice028.rows rows
    5618 14336 486 512 6104 14848 (schedule.drop 29) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice028.checked)
    foldAt029

theorem foldAt027 :
    prefix027 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 27)
      (leftInput.drop 5160) (rightInput.drop 13824) = rows := by
  change prefix027 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((458, 512) :: schedule.drop 28) (leftInput.drop 5160) (rightInput.drop 13824) = rows
  exact attachCheckedSlice leftInput rightInput prefix027
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice027.rows rows
    5160 13824 458 512 5618 14336 (schedule.drop 28) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice027.checked)
    foldAt028

theorem foldAt026 :
    prefix026 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 26)
      (leftInput.drop 4720) (rightInput.drop 13312) = rows := by
  change prefix026 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((440, 512) :: schedule.drop 27) (leftInput.drop 4720) (rightInput.drop 13312) = rows
  exact attachCheckedSlice leftInput rightInput prefix026
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice026.rows rows
    4720 13312 440 512 5160 13824 (schedule.drop 27) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice026.checked)
    foldAt027

theorem foldAt025 :
    prefix025 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 25)
      (leftInput.drop 4277) (rightInput.drop 12800) = rows := by
  change prefix025 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((443, 512) :: schedule.drop 26) (leftInput.drop 4277) (rightInput.drop 12800) = rows
  exact attachCheckedSlice leftInput rightInput prefix025
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice025.rows rows
    4277 12800 443 512 4720 13312 (schedule.drop 26) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice025.checked)
    foldAt026

theorem foldAt024 :
    prefix024 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 24)
      (leftInput.drop 3832) (rightInput.drop 12288) = rows := by
  change prefix024 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((445, 512) :: schedule.drop 25) (leftInput.drop 3832) (rightInput.drop 12288) = rows
  exact attachCheckedSlice leftInput rightInput prefix024
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice024.rows rows
    3832 12288 445 512 4277 12800 (schedule.drop 25) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice024.checked)
    foldAt025

theorem foldAt023 :
    prefix023 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 23)
      (leftInput.drop 3340) (rightInput.drop 11776) = rows := by
  change prefix023 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((492, 512) :: schedule.drop 24) (leftInput.drop 3340) (rightInput.drop 11776) = rows
  exact attachCheckedSlice leftInput rightInput prefix023
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice023.rows rows
    3340 11776 492 512 3832 12288 (schedule.drop 24) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice023.checked)
    foldAt024

theorem foldAt022 :
    prefix022 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 22)
      (leftInput.drop 2842) (rightInput.drop 11264) = rows := by
  change prefix022 ++ EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending
    ((498, 512) :: schedule.drop 23) (leftInput.drop 2842) (rightInput.drop 11264) = rows
  exact attachCheckedSlice leftInput rightInput prefix022
    EN.Certificate.ReplayResidualRows.Merge07Part0007Slice022.rows rows
    2842 11264 498 512 3340 11776 (schedule.drop 23) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge07Part0007Slice022.checked)
    foldAt023

end EN.Certificate.ReplayResidualRows.Merge07Part0007.FoldSplit
end
end
end
