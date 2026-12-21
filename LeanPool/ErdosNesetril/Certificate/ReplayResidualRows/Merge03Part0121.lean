/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0120Slice061
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0121Slice012
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0121Slice037
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0121Slice059
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0121Slice070

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitBase -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121


/-- The successive input slice sizes used by this coefficient collection stage. -/
noncomputable def schedule : List (ℕ × ℕ) := [(0, 512), (0, 512), (0, 512), (327, 512), (429,
    512), (372, 512), (315, 512), (456, 505), (57, 510), (31, 512), (15, 512), (209, 512), (252,
    512), (150, 512), (171, 512), (315, 512), (444, 512), (468, 512), (392, 509), (112, 511),
    (217, 512), (106, 512), (56, 512), (179, 509), (351, 510), (128, 489), (9, 512), (409, 512),
    (432, 510), (452, 509), (301, 498), (351, 510), (312, 509), (158, 490), (86, 512), (73,
    512), (286, 512), (463, 507), (184, 486), (218, 481), (311, 511), (176, 506), (277, 467),
    (407, 483), (285, 469), (265, 414), (368, 455), (198, 486), (291, 479), (350, 449), (170,
    433), (134, 510), (122, 507), (184, 489), (166, 486), (202, 483), (263, 462), (158, 440),
    (167, 400), (234, 378), (323, 500), (364, 512), (271, 511), (319, 512), (361, 512), (474,
    512), (370, 455), (387, 408), (295, 505), (322, 503), (315, 510), (370, 478), (314, 481),
    (369, 434), (265, 473), (274, 400), (310, 388), (386, 439), (254, 409), (335, 273), (380,
    251), (399, 331), (357, 512), (277, 512), (505, 30), (400, 46)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows

end EN.Certificate.ReplayResidualRows.Merge03Part0121

namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


/-- The left list of weighted patterns supplied to this merge step. -/
noncomputable def leftInput : ReplayTerms := EN.Certificate.ReplayResidualRows.Merge02Part0242.rows
/-- The right list of weighted patterns supplied to this merge step. -/
noncomputable def rightInput : ReplayTerms := EN.Certificate.ReplayResidualRows.Merge02Part0243.rows

theorem appendLength {left right : ReplayTerms} {l r : ℕ}
    (hleft : left.length = l) (hright : right.length = r) :
    (left ++ right).length = l + r := by
  rw [List.length_append, hleft, hright]

theorem attachCheckedSlice (left right accumulator page result : ReplayTerms)
    (i j a b iNext jNext : ℕ) (remaining : List (ℕ × ℕ))
    (leftOffset : i + a = iNext) (rightOffset : j + b = jNext)
    (pageChecked : mergeCollected replayPatternDescending (a + b)
      ((left.drop i).take a) ((right.drop j).take b) = page)
    (tailChecked : (accumulator ++ page) ++ mergeCollectedSlices replayPatternDescending
      remaining (left.drop iNext) (right.drop jNext) = result) :
    accumulator ++ mergeCollectedSlices replayPatternDescending ((a, b) :: remaining)
      (left.drop i) (right.drop j) = result := by
  calc
    _ = (accumulator ++ page) ++ mergeCollectedSlices replayPatternDescending
        remaining (left.drop iNext) (right.drop jNext) := by
      simp only [DataOnlyMerge.mergeCollectedSlices, pageChecked, List.drop_drop,
        leftOffset, rightOffset, List.append_assoc]
    _ = result := tailChecked


theorem leftLengthPage000 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice000.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice001.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice002.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice003.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice004.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice005.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice006.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice007.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice008.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice009.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice010.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice011.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice012.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice013.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice014.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice015.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice016.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice017.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice018.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice019.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice020.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice021.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice022.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice023.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice024.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice025.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice026.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice027.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice028.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice029.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice030.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice031.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice032.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice033.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice034.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice035.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice036.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice037.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice038.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice039.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice040.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice041.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice042.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice043.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice044.rows.length = 482 := by
  decide +kernel

theorem leftLength : leftInput.length = 23010 := by
  change EN.Certificate.ReplayResidualRows.Merge02Part0242.rows.length = 23010
  unfold EN.Certificate.ReplayResidualRows.Merge02Part0242.rows
  exact appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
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
    leftLengthPage043) leftLengthPage044

theorem rightLengthPage000 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice000.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice001.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice002.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice003.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice004.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice005.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice006.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice007.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice008.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice009.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice010.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice011.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice012.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice013.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice014.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice015.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice016.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice017.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice018.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice019.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice020.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice021.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice022.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice023.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice024.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice025.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice026.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice027.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice028.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice029.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice030.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice031.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice032.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice033.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice034.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice035.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice036.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice037.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice038.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice039.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice040.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice041.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice042.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice043.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice044.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice045.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice046.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice047.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice048.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice049.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice050.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice051.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice052.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice053.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice054.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice055.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice056.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice057.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice058.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice059.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice060.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice061.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice062.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice063.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice064.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice065.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice066.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice067.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice068.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage069 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice069.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage070 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice070.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage071 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice071.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage072 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice072.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage073 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice073.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage074 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice074.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage075 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice075.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage076 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice076.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage077 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice077.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage078 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice078.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage079 :
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice079.rows.length = 87 := by
  decide +kernel

theorem rightLength : rightInput.length = 40535 := by
  change EN.Certificate.ReplayResidualRows.Merge02Part0243.rows.length = 40535
  unfold EN.Certificate.ReplayResidualRows.Merge02Part0243.rows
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
    rightLengthPage079

/-- The accumulated weighted patterns through prefix 000. -/
noncomputable def prefix000 : ReplayTerms := []
/-- The accumulated weighted patterns through prefix 001. -/
noncomputable def prefix001 : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.rows
/-- The accumulated weighted patterns through prefix 002. -/
noncomputable def prefix002 : ReplayTerms := prefix001 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.rows
/-- The accumulated weighted patterns through prefix 003. -/
noncomputable def prefix003 : ReplayTerms := prefix002 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.rows
/-- The accumulated weighted patterns through prefix 004. -/
noncomputable def prefix004 : ReplayTerms := prefix003 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.rows
/-- The accumulated weighted patterns through prefix 005. -/
noncomputable def prefix005 : ReplayTerms := prefix004 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows
/-- The accumulated weighted patterns through prefix 006. -/
noncomputable def prefix006 : ReplayTerms := prefix005 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows
/-- The accumulated weighted patterns through prefix 007. -/
noncomputable def prefix007 : ReplayTerms := prefix006 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows
/-- The accumulated weighted patterns through prefix 008. -/
noncomputable def prefix008 : ReplayTerms := prefix007 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows
/-- The accumulated weighted patterns through prefix 009. -/
noncomputable def prefix009 : ReplayTerms := prefix008 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows
/-- The accumulated weighted patterns through prefix 010. -/
noncomputable def prefix010 : ReplayTerms := prefix009 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows
/-- The accumulated weighted patterns through prefix 011. -/
noncomputable def prefix011 : ReplayTerms := prefix010 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows
/-- The accumulated weighted patterns through prefix 012. -/
noncomputable def prefix012 : ReplayTerms := prefix011 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows
/-- The accumulated weighted patterns through prefix 013. -/
noncomputable def prefix013 : ReplayTerms := prefix012 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows
/-- The accumulated weighted patterns through prefix 014. -/
noncomputable def prefix014 : ReplayTerms := prefix013 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows
/-- The accumulated weighted patterns through prefix 015. -/
noncomputable def prefix015 : ReplayTerms := prefix014 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows
/-- The accumulated weighted patterns through prefix 016. -/
noncomputable def prefix016 : ReplayTerms := prefix015 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows
/-- The accumulated weighted patterns through prefix 017. -/
noncomputable def prefix017 : ReplayTerms := prefix016 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows
/-- The accumulated weighted patterns through prefix 018. -/
noncomputable def prefix018 : ReplayTerms := prefix017 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows
/-- The accumulated weighted patterns through prefix 019. -/
noncomputable def prefix019 : ReplayTerms := prefix018 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows
/-- The accumulated weighted patterns through prefix 020. -/
noncomputable def prefix020 : ReplayTerms := prefix019 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows
/-- The accumulated weighted patterns through prefix 021. -/
noncomputable def prefix021 : ReplayTerms := prefix020 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows
/-- The accumulated weighted patterns through prefix 022. -/
noncomputable def prefix022 : ReplayTerms := prefix021 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows
/-- The accumulated weighted patterns through prefix 023. -/
noncomputable def prefix023 : ReplayTerms := prefix022 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows
/-- The accumulated weighted patterns through prefix 024. -/
noncomputable def prefix024 : ReplayTerms := prefix023 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows
/-- The accumulated weighted patterns through prefix 025. -/
noncomputable def prefix025 : ReplayTerms := prefix024 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows
/-- The accumulated weighted patterns through prefix 026. -/
noncomputable def prefix026 : ReplayTerms := prefix025 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows
/-- The accumulated weighted patterns through prefix 027. -/
noncomputable def prefix027 : ReplayTerms := prefix026 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows
/-- The accumulated weighted patterns through prefix 028. -/
noncomputable def prefix028 : ReplayTerms := prefix027 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows
/-- The accumulated weighted patterns through prefix 029. -/
noncomputable def prefix029 : ReplayTerms := prefix028 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows
/-- The accumulated weighted patterns through prefix 030. -/
noncomputable def prefix030 : ReplayTerms := prefix029 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows
/-- The accumulated weighted patterns through prefix 031. -/
noncomputable def prefix031 : ReplayTerms := prefix030 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows
/-- The accumulated weighted patterns through prefix 032. -/
noncomputable def prefix032 : ReplayTerms := prefix031 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows
/-- The accumulated weighted patterns through prefix 033. -/
noncomputable def prefix033 : ReplayTerms := prefix032 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows
/-- The accumulated weighted patterns through prefix 034. -/
noncomputable def prefix034 : ReplayTerms := prefix033 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows
/-- The accumulated weighted patterns through prefix 035. -/
noncomputable def prefix035 : ReplayTerms := prefix034 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows
/-- The accumulated weighted patterns through prefix 036. -/
noncomputable def prefix036 : ReplayTerms := prefix035 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows
/-- The accumulated weighted patterns through prefix 037. -/
noncomputable def prefix037 : ReplayTerms := prefix036 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows
/-- The accumulated weighted patterns through prefix 038. -/
noncomputable def prefix038 : ReplayTerms := prefix037 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows
/-- The accumulated weighted patterns through prefix 039. -/
noncomputable def prefix039 : ReplayTerms := prefix038 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows
/-- The accumulated weighted patterns through prefix 040. -/
noncomputable def prefix040 : ReplayTerms := prefix039 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows
/-- The accumulated weighted patterns through prefix 041. -/
noncomputable def prefix041 : ReplayTerms := prefix040 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows
/-- The accumulated weighted patterns through prefix 042. -/
noncomputable def prefix042 : ReplayTerms := prefix041 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows
/-- The accumulated weighted patterns through prefix 043. -/
noncomputable def prefix043 : ReplayTerms := prefix042 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows
/-- The accumulated weighted patterns through prefix 044. -/
noncomputable def prefix044 : ReplayTerms := prefix043 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows
/-- The accumulated weighted patterns through prefix 045. -/
noncomputable def prefix045 : ReplayTerms := prefix044 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows
/-- The accumulated weighted patterns through prefix 046. -/
noncomputable def prefix046 : ReplayTerms := prefix045 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows
/-- The accumulated weighted patterns through prefix 047. -/
noncomputable def prefix047 : ReplayTerms := prefix046 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows
/-- The accumulated weighted patterns through prefix 048. -/
noncomputable def prefix048 : ReplayTerms := prefix047 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows
/-- The accumulated weighted patterns through prefix 049. -/
noncomputable def prefix049 : ReplayTerms := prefix048 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows
/-- The accumulated weighted patterns through prefix 050. -/
noncomputable def prefix050 : ReplayTerms := prefix049 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows
/-- The accumulated weighted patterns through prefix 051. -/
noncomputable def prefix051 : ReplayTerms := prefix050 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows
/-- The accumulated weighted patterns through prefix 052. -/
noncomputable def prefix052 : ReplayTerms := prefix051 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows
/-- The accumulated weighted patterns through prefix 053. -/
noncomputable def prefix053 : ReplayTerms := prefix052 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows
/-- The accumulated weighted patterns through prefix 054. -/
noncomputable def prefix054 : ReplayTerms := prefix053 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows
/-- The accumulated weighted patterns through prefix 055. -/
noncomputable def prefix055 : ReplayTerms := prefix054 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows
/-- The accumulated weighted patterns through prefix 056. -/
noncomputable def prefix056 : ReplayTerms := prefix055 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows
/-- The accumulated weighted patterns through prefix 057. -/
noncomputable def prefix057 : ReplayTerms := prefix056 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows
/-- The accumulated weighted patterns through prefix 058. -/
noncomputable def prefix058 : ReplayTerms := prefix057 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows
/-- The accumulated weighted patterns through prefix 059. -/
noncomputable def prefix059 : ReplayTerms := prefix058 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows
/-- The accumulated weighted patterns through prefix 060. -/
noncomputable def prefix060 : ReplayTerms := prefix059 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows
/-- The accumulated weighted patterns through prefix 061. -/
noncomputable def prefix061 : ReplayTerms := prefix060 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows
/-- The accumulated weighted patterns through prefix 062. -/
noncomputable def prefix062 : ReplayTerms := prefix061 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows
/-- The accumulated weighted patterns through prefix 063. -/
noncomputable def prefix063 : ReplayTerms := prefix062 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows
/-- The accumulated weighted patterns through prefix 064. -/
noncomputable def prefix064 : ReplayTerms := prefix063 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows
/-- The accumulated weighted patterns through prefix 065. -/
noncomputable def prefix065 : ReplayTerms := prefix064 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows
/-- The accumulated weighted patterns through prefix 066. -/
noncomputable def prefix066 : ReplayTerms := prefix065 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows
/-- The accumulated weighted patterns through prefix 067. -/
noncomputable def prefix067 : ReplayTerms := prefix066 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows
/-- The accumulated weighted patterns through prefix 068. -/
noncomputable def prefix068 : ReplayTerms := prefix067 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows
/-- The accumulated weighted patterns through prefix 069. -/
noncomputable def prefix069 : ReplayTerms := prefix068 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows
/-- The accumulated weighted patterns through prefix 070. -/
noncomputable def prefix070 : ReplayTerms := prefix069 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows
/-- The accumulated weighted patterns through prefix 071. -/
noncomputable def prefix071 : ReplayTerms := prefix070 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows
/-- The accumulated weighted patterns through prefix 072. -/
noncomputable def prefix072 : ReplayTerms := prefix071 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows
/-- The accumulated weighted patterns through prefix 073. -/
noncomputable def prefix073 : ReplayTerms := prefix072 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows
/-- The accumulated weighted patterns through prefix 074. -/
noncomputable def prefix074 : ReplayTerms := prefix073 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows
/-- The accumulated weighted patterns through prefix 075. -/
noncomputable def prefix075 : ReplayTerms := prefix074 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows
/-- The accumulated weighted patterns through prefix 076. -/
noncomputable def prefix076 : ReplayTerms := prefix075 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows
/-- The accumulated weighted patterns through prefix 077. -/
noncomputable def prefix077 : ReplayTerms := prefix076 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows
/-- The accumulated weighted patterns through prefix 078. -/
noncomputable def prefix078 : ReplayTerms := prefix077 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows
/-- The accumulated weighted patterns through prefix 079. -/
noncomputable def prefix079 : ReplayTerms := prefix078 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows
/-- The accumulated weighted patterns through prefix 080. -/
noncomputable def prefix080 : ReplayTerms := prefix079 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows
/-- The accumulated weighted patterns through prefix 081. -/
noncomputable def prefix081 : ReplayTerms := prefix080 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows
/-- The accumulated weighted patterns through prefix 082. -/
noncomputable def prefix082 : ReplayTerms := prefix081 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows
/-- The accumulated weighted patterns through prefix 083. -/
noncomputable def prefix083 : ReplayTerms := prefix082 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows
/-- The accumulated weighted patterns through prefix 084. -/
noncomputable def prefix084 : ReplayTerms := prefix083 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows
/-- The accumulated weighted patterns through prefix 085. -/
noncomputable def prefix085 : ReplayTerms := prefix084 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows
/-- The accumulated weighted patterns through prefix 086. -/
noncomputable def prefix086 : ReplayTerms := prefix085 ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows

theorem prefixRows : prefix086 = rows := by
  simp only [rows, List.append_assoc,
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

theorem foldAt086 :
    prefix086 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 86)
      (leftInput.drop 23010) (rightInput.drop 40535) = rows := by
  have endSchedule : schedule.drop 86 = [] := by decide +kernel
  have leftEnd : leftInput.drop 23010 = [] := List.drop_eq_nil_of_le leftLength.le
  have rightEnd : rightInput.drop 40535 = [] := List.drop_eq_nil_of_le rightLength.le
  have suffixEnd : mergeCollectedSlices replayPatternDescending (schedule.drop 86)
      (leftInput.drop 23010) (rightInput.drop 40535) = [] := by
    simp only [endSchedule, leftEnd, rightEnd, DataOnlyMerge.mergeCollectedSlices, List.nil_append]
  exact (congrArg (fun suffix => prefix086 ++ suffix) suffixEnd).trans
    ((List.append_nil prefix086).trans prefixRows)

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps014To021 -/
section
/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps078To085 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt085 :
    prefix085 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 85)
      (leftInput.drop 22610) (rightInput.drop 40489) = rows := by
  change prefix085 ++ mergeCollectedSlices replayPatternDescending
    ((400, 46) :: schedule.drop 86) (leftInput.drop 22610) (rightInput.drop 40489) = rows
  exact attachCheckedSlice leftInput rightInput prefix085
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows rows
    22610 40489 400 46 23010 40535 (schedule.drop 86) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.checked)
    foldAt086

theorem foldAt084 :
    prefix084 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 84)
      (leftInput.drop 22105) (rightInput.drop 40459) = rows := by
  change prefix084 ++ mergeCollectedSlices replayPatternDescending
    ((505, 30) :: schedule.drop 85) (leftInput.drop 22105) (rightInput.drop 40459) = rows
  exact attachCheckedSlice leftInput rightInput prefix084
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows rows
    22105 40459 505 30 22610 40489 (schedule.drop 85) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.checked)
    foldAt085

theorem foldAt083 :
    prefix083 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 83)
      (leftInput.drop 21828) (rightInput.drop 39947) = rows := by
  change prefix083 ++ mergeCollectedSlices replayPatternDescending
    ((277, 512) :: schedule.drop 84) (leftInput.drop 21828) (rightInput.drop 39947) = rows
  exact attachCheckedSlice leftInput rightInput prefix083
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows rows
    21828 39947 277 512 22105 40459 (schedule.drop 84) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.checked)
    foldAt084

theorem foldAt082 :
    prefix082 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 82)
      (leftInput.drop 21471) (rightInput.drop 39435) = rows := by
  change prefix082 ++ mergeCollectedSlices replayPatternDescending
    ((357, 512) :: schedule.drop 83) (leftInput.drop 21471) (rightInput.drop 39435) = rows
  exact attachCheckedSlice leftInput rightInput prefix082
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows rows
    21471 39435 357 512 21828 39947 (schedule.drop 83) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.checked)
    foldAt083

theorem foldAt081 :
    prefix081 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 81)
      (leftInput.drop 21072) (rightInput.drop 39104) = rows := by
  change prefix081 ++ mergeCollectedSlices replayPatternDescending
    ((399, 331) :: schedule.drop 82) (leftInput.drop 21072) (rightInput.drop 39104) = rows
  exact attachCheckedSlice leftInput rightInput prefix081
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows rows
    21072 39104 399 331 21471 39435 (schedule.drop 82) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.checked)
    foldAt082

theorem foldAt080 :
    prefix080 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 80)
      (leftInput.drop 20692) (rightInput.drop 38853) = rows := by
  change prefix080 ++ mergeCollectedSlices replayPatternDescending
    ((380, 251) :: schedule.drop 81) (leftInput.drop 20692) (rightInput.drop 38853) = rows
  exact attachCheckedSlice leftInput rightInput prefix080
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows rows
    20692 38853 380 251 21072 39104 (schedule.drop 81) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.checked)
    foldAt081

theorem foldAt079 :
    prefix079 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 79)
      (leftInput.drop 20357) (rightInput.drop 38580) = rows := by
  change prefix079 ++ mergeCollectedSlices replayPatternDescending
    ((335, 273) :: schedule.drop 80) (leftInput.drop 20357) (rightInput.drop 38580) = rows
  exact attachCheckedSlice leftInput rightInput prefix079
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows rows
    20357 38580 335 273 20692 38853 (schedule.drop 80) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.checked)
    foldAt080

theorem foldAt078 :
    prefix078 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 78)
      (leftInput.drop 20103) (rightInput.drop 38171) = rows := by
  change prefix078 ++ mergeCollectedSlices replayPatternDescending
    ((254, 409) :: schedule.drop 79) (leftInput.drop 20103) (rightInput.drop 38171) = rows
  exact attachCheckedSlice leftInput rightInput prefix078
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows rows
    20103 38171 254 409 20357 38580 (schedule.drop 79) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.checked)
    foldAt079

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps070To077 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt077 :
    prefix077 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 77)
      (leftInput.drop 19717) (rightInput.drop 37732) = rows := by
  change prefix077 ++ mergeCollectedSlices replayPatternDescending
    ((386, 439) :: schedule.drop 78) (leftInput.drop 19717) (rightInput.drop 37732) = rows
  exact attachCheckedSlice leftInput rightInput prefix077
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows rows
    19717 37732 386 439 20103 38171 (schedule.drop 78) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.checked)
    foldAt078

theorem foldAt076 :
    prefix076 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 76)
      (leftInput.drop 19407) (rightInput.drop 37344) = rows := by
  change prefix076 ++ mergeCollectedSlices replayPatternDescending
    ((310, 388) :: schedule.drop 77) (leftInput.drop 19407) (rightInput.drop 37344) = rows
  exact attachCheckedSlice leftInput rightInput prefix076
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows rows
    19407 37344 310 388 19717 37732 (schedule.drop 77) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.checked)
    foldAt077

theorem foldAt075 :
    prefix075 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 75)
      (leftInput.drop 19133) (rightInput.drop 36944) = rows := by
  change prefix075 ++ mergeCollectedSlices replayPatternDescending
    ((274, 400) :: schedule.drop 76) (leftInput.drop 19133) (rightInput.drop 36944) = rows
  exact attachCheckedSlice leftInput rightInput prefix075
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows rows
    19133 36944 274 400 19407 37344 (schedule.drop 76) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.checked)
    foldAt076

theorem foldAt074 :
    prefix074 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 74)
      (leftInput.drop 18868) (rightInput.drop 36471) = rows := by
  change prefix074 ++ mergeCollectedSlices replayPatternDescending
    ((265, 473) :: schedule.drop 75) (leftInput.drop 18868) (rightInput.drop 36471) = rows
  exact attachCheckedSlice leftInput rightInput prefix074
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows rows
    18868 36471 265 473 19133 36944 (schedule.drop 75) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.checked)
    foldAt075

theorem foldAt073 :
    prefix073 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 73)
      (leftInput.drop 18499) (rightInput.drop 36037) = rows := by
  change prefix073 ++ mergeCollectedSlices replayPatternDescending
    ((369, 434) :: schedule.drop 74) (leftInput.drop 18499) (rightInput.drop 36037) = rows
  exact attachCheckedSlice leftInput rightInput prefix073
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows rows
    18499 36037 369 434 18868 36471 (schedule.drop 74) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.checked)
    foldAt074

theorem foldAt072 :
    prefix072 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 72)
      (leftInput.drop 18185) (rightInput.drop 35556) = rows := by
  change prefix072 ++ mergeCollectedSlices replayPatternDescending
    ((314, 481) :: schedule.drop 73) (leftInput.drop 18185) (rightInput.drop 35556) = rows
  exact attachCheckedSlice leftInput rightInput prefix072
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows rows
    18185 35556 314 481 18499 36037 (schedule.drop 73) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.checked)
    foldAt073

theorem foldAt071 :
    prefix071 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 71)
      (leftInput.drop 17815) (rightInput.drop 35078) = rows := by
  change prefix071 ++ mergeCollectedSlices replayPatternDescending
    ((370, 478) :: schedule.drop 72) (leftInput.drop 17815) (rightInput.drop 35078) = rows
  exact attachCheckedSlice leftInput rightInput prefix071
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows rows
    17815 35078 370 478 18185 35556 (schedule.drop 72) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.checked)
    foldAt072

theorem foldAt070 :
    prefix070 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 70)
      (leftInput.drop 17500) (rightInput.drop 34568) = rows := by
  change prefix070 ++ mergeCollectedSlices replayPatternDescending
    ((315, 510) :: schedule.drop 71) (leftInput.drop 17500) (rightInput.drop 34568) = rows
  exact attachCheckedSlice leftInput rightInput prefix070
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows rows
    17500 34568 315 510 17815 35078 (schedule.drop 71) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.checked)
    foldAt071

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps062To069 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt069 :
    prefix069 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 69)
      (leftInput.drop 17178) (rightInput.drop 34065) = rows := by
  change prefix069 ++ mergeCollectedSlices replayPatternDescending
    ((322, 503) :: schedule.drop 70) (leftInput.drop 17178) (rightInput.drop 34065) = rows
  exact attachCheckedSlice leftInput rightInput prefix069
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows rows
    17178 34065 322 503 17500 34568 (schedule.drop 70) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.checked)
    foldAt070

theorem foldAt068 :
    prefix068 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 68)
      (leftInput.drop 16883) (rightInput.drop 33560) = rows := by
  change prefix068 ++ mergeCollectedSlices replayPatternDescending
    ((295, 505) :: schedule.drop 69) (leftInput.drop 16883) (rightInput.drop 33560) = rows
  exact attachCheckedSlice leftInput rightInput prefix068
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows rows
    16883 33560 295 505 17178 34065 (schedule.drop 69) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.checked)
    foldAt069

theorem foldAt067 :
    prefix067 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 67)
      (leftInput.drop 16496) (rightInput.drop 33152) = rows := by
  change prefix067 ++ mergeCollectedSlices replayPatternDescending
    ((387, 408) :: schedule.drop 68) (leftInput.drop 16496) (rightInput.drop 33152) = rows
  exact attachCheckedSlice leftInput rightInput prefix067
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows rows
    16496 33152 387 408 16883 33560 (schedule.drop 68) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.checked)
    foldAt068

theorem foldAt066 :
    prefix066 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 66)
      (leftInput.drop 16126) (rightInput.drop 32697) = rows := by
  change prefix066 ++ mergeCollectedSlices replayPatternDescending
    ((370, 455) :: schedule.drop 67) (leftInput.drop 16126) (rightInput.drop 32697) = rows
  exact attachCheckedSlice leftInput rightInput prefix066
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows rows
    16126 32697 370 455 16496 33152 (schedule.drop 67) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.checked)
    foldAt067

theorem foldAt065 :
    prefix065 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 65)
      (leftInput.drop 15652) (rightInput.drop 32185) = rows := by
  change prefix065 ++ mergeCollectedSlices replayPatternDescending
    ((474, 512) :: schedule.drop 66) (leftInput.drop 15652) (rightInput.drop 32185) = rows
  exact attachCheckedSlice leftInput rightInput prefix065
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows rows
    15652 32185 474 512 16126 32697 (schedule.drop 66) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.checked)
    foldAt066

theorem foldAt064 :
    prefix064 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 64)
      (leftInput.drop 15291) (rightInput.drop 31673) = rows := by
  change prefix064 ++ mergeCollectedSlices replayPatternDescending
    ((361, 512) :: schedule.drop 65) (leftInput.drop 15291) (rightInput.drop 31673) = rows
  exact attachCheckedSlice leftInput rightInput prefix064
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows rows
    15291 31673 361 512 15652 32185 (schedule.drop 65) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.checked)
    foldAt065

theorem foldAt063 :
    prefix063 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 63)
      (leftInput.drop 14972) (rightInput.drop 31161) = rows := by
  change prefix063 ++ mergeCollectedSlices replayPatternDescending
    ((319, 512) :: schedule.drop 64) (leftInput.drop 14972) (rightInput.drop 31161) = rows
  exact attachCheckedSlice leftInput rightInput prefix063
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows rows
    14972 31161 319 512 15291 31673 (schedule.drop 64) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.checked)
    foldAt064

theorem foldAt062 :
    prefix062 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 62)
      (leftInput.drop 14701) (rightInput.drop 30650) = rows := by
  change prefix062 ++ mergeCollectedSlices replayPatternDescending
    ((271, 511) :: schedule.drop 63) (leftInput.drop 14701) (rightInput.drop 30650) = rows
  exact attachCheckedSlice leftInput rightInput prefix062
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows rows
    14701 30650 271 511 14972 31161 (schedule.drop 63) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.checked)
    foldAt063

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps054To061 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt061 :
    prefix061 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 61)
      (leftInput.drop 14337) (rightInput.drop 30138) = rows := by
  change prefix061 ++ mergeCollectedSlices replayPatternDescending
    ((364, 512) :: schedule.drop 62) (leftInput.drop 14337) (rightInput.drop 30138) = rows
  exact attachCheckedSlice leftInput rightInput prefix061
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows rows
    14337 30138 364 512 14701 30650 (schedule.drop 62) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.checked)
    foldAt062

theorem foldAt060 :
    prefix060 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 60)
      (leftInput.drop 14014) (rightInput.drop 29638) = rows := by
  change prefix060 ++ mergeCollectedSlices replayPatternDescending
    ((323, 500) :: schedule.drop 61) (leftInput.drop 14014) (rightInput.drop 29638) = rows
  exact attachCheckedSlice leftInput rightInput prefix060
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows rows
    14014 29638 323 500 14337 30138 (schedule.drop 61) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.checked)
    foldAt061

theorem foldAt059 :
    prefix059 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 59)
      (leftInput.drop 13780) (rightInput.drop 29260) = rows := by
  change prefix059 ++ mergeCollectedSlices replayPatternDescending
    ((234, 378) :: schedule.drop 60) (leftInput.drop 13780) (rightInput.drop 29260) = rows
  exact attachCheckedSlice leftInput rightInput prefix059
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows rows
    13780 29260 234 378 14014 29638 (schedule.drop 60) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.checked)
    foldAt060

theorem foldAt058 :
    prefix058 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 58)
      (leftInput.drop 13613) (rightInput.drop 28860) = rows := by
  change prefix058 ++ mergeCollectedSlices replayPatternDescending
    ((167, 400) :: schedule.drop 59) (leftInput.drop 13613) (rightInput.drop 28860) = rows
  exact attachCheckedSlice leftInput rightInput prefix058
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows rows
    13613 28860 167 400 13780 29260 (schedule.drop 59) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.checked)
    foldAt059

theorem foldAt057 :
    prefix057 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 57)
      (leftInput.drop 13455) (rightInput.drop 28420) = rows := by
  change prefix057 ++ mergeCollectedSlices replayPatternDescending
    ((158, 440) :: schedule.drop 58) (leftInput.drop 13455) (rightInput.drop 28420) = rows
  exact attachCheckedSlice leftInput rightInput prefix057
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows rows
    13455 28420 158 440 13613 28860 (schedule.drop 58) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.checked)
    foldAt058

theorem foldAt056 :
    prefix056 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 56)
      (leftInput.drop 13192) (rightInput.drop 27958) = rows := by
  change prefix056 ++ mergeCollectedSlices replayPatternDescending
    ((263, 462) :: schedule.drop 57) (leftInput.drop 13192) (rightInput.drop 27958) = rows
  exact attachCheckedSlice leftInput rightInput prefix056
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows rows
    13192 27958 263 462 13455 28420 (schedule.drop 57) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.checked)
    foldAt057

theorem foldAt055 :
    prefix055 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 55)
      (leftInput.drop 12990) (rightInput.drop 27475) = rows := by
  change prefix055 ++ mergeCollectedSlices replayPatternDescending
    ((202, 483) :: schedule.drop 56) (leftInput.drop 12990) (rightInput.drop 27475) = rows
  exact attachCheckedSlice leftInput rightInput prefix055
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows rows
    12990 27475 202 483 13192 27958 (schedule.drop 56) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.checked)
    foldAt056

theorem foldAt054 :
    prefix054 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 54)
      (leftInput.drop 12824) (rightInput.drop 26989) = rows := by
  change prefix054 ++ mergeCollectedSlices replayPatternDescending
    ((166, 486) :: schedule.drop 55) (leftInput.drop 12824) (rightInput.drop 26989) = rows
  exact attachCheckedSlice leftInput rightInput prefix054
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows rows
    12824 26989 166 486 12990 27475 (schedule.drop 55) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.checked)
    foldAt055

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps046To053 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt053 :
    prefix053 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 53)
      (leftInput.drop 12640) (rightInput.drop 26500) = rows := by
  change prefix053 ++ mergeCollectedSlices replayPatternDescending
    ((184, 489) :: schedule.drop 54) (leftInput.drop 12640) (rightInput.drop 26500) = rows
  exact attachCheckedSlice leftInput rightInput prefix053
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows rows
    12640 26500 184 489 12824 26989 (schedule.drop 54) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.checked)
    foldAt054

theorem foldAt052 :
    prefix052 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 52)
      (leftInput.drop 12518) (rightInput.drop 25993) = rows := by
  change prefix052 ++ mergeCollectedSlices replayPatternDescending
    ((122, 507) :: schedule.drop 53) (leftInput.drop 12518) (rightInput.drop 25993) = rows
  exact attachCheckedSlice leftInput rightInput prefix052
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows rows
    12518 25993 122 507 12640 26500 (schedule.drop 53) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.checked)
    foldAt053

theorem foldAt051 :
    prefix051 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 51)
      (leftInput.drop 12384) (rightInput.drop 25483) = rows := by
  change prefix051 ++ mergeCollectedSlices replayPatternDescending
    ((134, 510) :: schedule.drop 52) (leftInput.drop 12384) (rightInput.drop 25483) = rows
  exact attachCheckedSlice leftInput rightInput prefix051
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows rows
    12384 25483 134 510 12518 25993 (schedule.drop 52) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.checked)
    foldAt052

theorem foldAt050 :
    prefix050 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 50)
      (leftInput.drop 12214) (rightInput.drop 25050) = rows := by
  change prefix050 ++ mergeCollectedSlices replayPatternDescending
    ((170, 433) :: schedule.drop 51) (leftInput.drop 12214) (rightInput.drop 25050) = rows
  exact attachCheckedSlice leftInput rightInput prefix050
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows rows
    12214 25050 170 433 12384 25483 (schedule.drop 51) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.checked)
    foldAt051

theorem foldAt049 :
    prefix049 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 49)
      (leftInput.drop 11864) (rightInput.drop 24601) = rows := by
  change prefix049 ++ mergeCollectedSlices replayPatternDescending
    ((350, 449) :: schedule.drop 50) (leftInput.drop 11864) (rightInput.drop 24601) = rows
  exact attachCheckedSlice leftInput rightInput prefix049
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows rows
    11864 24601 350 449 12214 25050 (schedule.drop 50) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.checked)
    foldAt050

theorem foldAt048 :
    prefix048 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 48)
      (leftInput.drop 11573) (rightInput.drop 24122) = rows := by
  change prefix048 ++ mergeCollectedSlices replayPatternDescending
    ((291, 479) :: schedule.drop 49) (leftInput.drop 11573) (rightInput.drop 24122) = rows
  exact attachCheckedSlice leftInput rightInput prefix048
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows rows
    11573 24122 291 479 11864 24601 (schedule.drop 49) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.checked)
    foldAt049

theorem foldAt047 :
    prefix047 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 47)
      (leftInput.drop 11375) (rightInput.drop 23636) = rows := by
  change prefix047 ++ mergeCollectedSlices replayPatternDescending
    ((198, 486) :: schedule.drop 48) (leftInput.drop 11375) (rightInput.drop 23636) = rows
  exact attachCheckedSlice leftInput rightInput prefix047
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows rows
    11375 23636 198 486 11573 24122 (schedule.drop 48) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.checked)
    foldAt048

theorem foldAt046 :
    prefix046 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 46)
      (leftInput.drop 11007) (rightInput.drop 23181) = rows := by
  change prefix046 ++ mergeCollectedSlices replayPatternDescending
    ((368, 455) :: schedule.drop 47) (leftInput.drop 11007) (rightInput.drop 23181) = rows
  exact attachCheckedSlice leftInput rightInput prefix046
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows rows
    11007 23181 368 455 11375 23636 (schedule.drop 47) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.checked)
    foldAt047

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps038To045 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt045 :
    prefix045 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 45)
      (leftInput.drop 10742) (rightInput.drop 22767) = rows := by
  change prefix045 ++ mergeCollectedSlices replayPatternDescending
    ((265, 414) :: schedule.drop 46) (leftInput.drop 10742) (rightInput.drop 22767) = rows
  exact attachCheckedSlice leftInput rightInput prefix045
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows rows
    10742 22767 265 414 11007 23181 (schedule.drop 46) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.checked)
    foldAt046

theorem foldAt044 :
    prefix044 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 44)
      (leftInput.drop 10457) (rightInput.drop 22298) = rows := by
  change prefix044 ++ mergeCollectedSlices replayPatternDescending
    ((285, 469) :: schedule.drop 45) (leftInput.drop 10457) (rightInput.drop 22298) = rows
  exact attachCheckedSlice leftInput rightInput prefix044
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows rows
    10457 22298 285 469 10742 22767 (schedule.drop 45) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.checked)
    foldAt045

theorem foldAt043 :
    prefix043 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 43)
      (leftInput.drop 10050) (rightInput.drop 21815) = rows := by
  change prefix043 ++ mergeCollectedSlices replayPatternDescending
    ((407, 483) :: schedule.drop 44) (leftInput.drop 10050) (rightInput.drop 21815) = rows
  exact attachCheckedSlice leftInput rightInput prefix043
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows rows
    10050 21815 407 483 10457 22298 (schedule.drop 44) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.checked)
    foldAt044

theorem foldAt042 :
    prefix042 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 42)
      (leftInput.drop 9773) (rightInput.drop 21348) = rows := by
  change prefix042 ++ mergeCollectedSlices replayPatternDescending
    ((277, 467) :: schedule.drop 43) (leftInput.drop 9773) (rightInput.drop 21348) = rows
  exact attachCheckedSlice leftInput rightInput prefix042
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows rows
    9773 21348 277 467 10050 21815 (schedule.drop 43) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.checked)
    foldAt043

theorem foldAt041 :
    prefix041 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 41)
      (leftInput.drop 9597) (rightInput.drop 20842) = rows := by
  change prefix041 ++ mergeCollectedSlices replayPatternDescending
    ((176, 506) :: schedule.drop 42) (leftInput.drop 9597) (rightInput.drop 20842) = rows
  exact attachCheckedSlice leftInput rightInput prefix041
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows rows
    9597 20842 176 506 9773 21348 (schedule.drop 42) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.checked)
    foldAt042

theorem foldAt040 :
    prefix040 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 40)
      (leftInput.drop 9286) (rightInput.drop 20331) = rows := by
  change prefix040 ++ mergeCollectedSlices replayPatternDescending
    ((311, 511) :: schedule.drop 41) (leftInput.drop 9286) (rightInput.drop 20331) = rows
  exact attachCheckedSlice leftInput rightInput prefix040
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows rows
    9286 20331 311 511 9597 20842 (schedule.drop 41) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.checked)
    foldAt041

theorem foldAt039 :
    prefix039 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 39)
      (leftInput.drop 9068) (rightInput.drop 19850) = rows := by
  change prefix039 ++ mergeCollectedSlices replayPatternDescending
    ((218, 481) :: schedule.drop 40) (leftInput.drop 9068) (rightInput.drop 19850) = rows
  exact attachCheckedSlice leftInput rightInput prefix039
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows rows
    9068 19850 218 481 9286 20331 (schedule.drop 40) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.checked)
    foldAt040

theorem foldAt038 :
    prefix038 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 38)
      (leftInput.drop 8884) (rightInput.drop 19364) = rows := by
  change prefix038 ++ mergeCollectedSlices replayPatternDescending
    ((184, 486) :: schedule.drop 39) (leftInput.drop 8884) (rightInput.drop 19364) = rows
  exact attachCheckedSlice leftInput rightInput prefix038
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows rows
    8884 19364 184 486 9068 19850 (schedule.drop 39) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.checked)
    foldAt039

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps030To037 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt037 :
    prefix037 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 37)
      (leftInput.drop 8421) (rightInput.drop 18857) = rows := by
  change prefix037 ++ mergeCollectedSlices replayPatternDescending
    ((463, 507) :: schedule.drop 38) (leftInput.drop 8421) (rightInput.drop 18857) = rows
  exact attachCheckedSlice leftInput rightInput prefix037
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows rows
    8421 18857 463 507 8884 19364 (schedule.drop 38) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.checked)
    foldAt038

theorem foldAt036 :
    prefix036 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 36)
      (leftInput.drop 8135) (rightInput.drop 18345) = rows := by
  change prefix036 ++ mergeCollectedSlices replayPatternDescending
    ((286, 512) :: schedule.drop 37) (leftInput.drop 8135) (rightInput.drop 18345) = rows
  exact attachCheckedSlice leftInput rightInput prefix036
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows rows
    8135 18345 286 512 8421 18857 (schedule.drop 37) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.checked)
    foldAt037

theorem foldAt035 :
    prefix035 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 35)
      (leftInput.drop 8062) (rightInput.drop 17833) = rows := by
  change prefix035 ++ mergeCollectedSlices replayPatternDescending
    ((73, 512) :: schedule.drop 36) (leftInput.drop 8062) (rightInput.drop 17833) = rows
  exact attachCheckedSlice leftInput rightInput prefix035
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows rows
    8062 17833 73 512 8135 18345 (schedule.drop 36) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.checked)
    foldAt036

theorem foldAt034 :
    prefix034 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 34)
      (leftInput.drop 7976) (rightInput.drop 17321) = rows := by
  change prefix034 ++ mergeCollectedSlices replayPatternDescending
    ((86, 512) :: schedule.drop 35) (leftInput.drop 7976) (rightInput.drop 17321) = rows
  exact attachCheckedSlice leftInput rightInput prefix034
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows rows
    7976 17321 86 512 8062 17833 (schedule.drop 35) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.checked)
    foldAt035

theorem foldAt033 :
    prefix033 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 33)
      (leftInput.drop 7818) (rightInput.drop 16831) = rows := by
  change prefix033 ++ mergeCollectedSlices replayPatternDescending
    ((158, 490) :: schedule.drop 34) (leftInput.drop 7818) (rightInput.drop 16831) = rows
  exact attachCheckedSlice leftInput rightInput prefix033
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows rows
    7818 16831 158 490 7976 17321 (schedule.drop 34) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.checked)
    foldAt034

theorem foldAt032 :
    prefix032 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 32)
      (leftInput.drop 7506) (rightInput.drop 16322) = rows := by
  change prefix032 ++ mergeCollectedSlices replayPatternDescending
    ((312, 509) :: schedule.drop 33) (leftInput.drop 7506) (rightInput.drop 16322) = rows
  exact attachCheckedSlice leftInput rightInput prefix032
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows rows
    7506 16322 312 509 7818 16831 (schedule.drop 33) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.checked)
    foldAt033

theorem foldAt031 :
    prefix031 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 31)
      (leftInput.drop 7155) (rightInput.drop 15812) = rows := by
  change prefix031 ++ mergeCollectedSlices replayPatternDescending
    ((351, 510) :: schedule.drop 32) (leftInput.drop 7155) (rightInput.drop 15812) = rows
  exact attachCheckedSlice leftInput rightInput prefix031
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows rows
    7155 15812 351 510 7506 16322 (schedule.drop 32) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.checked)
    foldAt032

theorem foldAt030 :
    prefix030 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 30)
      (leftInput.drop 6854) (rightInput.drop 15314) = rows := by
  change prefix030 ++ mergeCollectedSlices replayPatternDescending
    ((301, 498) :: schedule.drop 31) (leftInput.drop 6854) (rightInput.drop 15314) = rows
  exact attachCheckedSlice leftInput rightInput prefix030
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows rows
    6854 15314 301 498 7155 15812 (schedule.drop 31) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.checked)
    foldAt031

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps022To029 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt029 :
    prefix029 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 29)
      (leftInput.drop 6402) (rightInput.drop 14805) = rows := by
  change prefix029 ++ mergeCollectedSlices replayPatternDescending
    ((452, 509) :: schedule.drop 30) (leftInput.drop 6402) (rightInput.drop 14805) = rows
  exact attachCheckedSlice leftInput rightInput prefix029
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows rows
    6402 14805 452 509 6854 15314 (schedule.drop 30) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.checked)
    foldAt030

theorem foldAt028 :
    prefix028 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 28)
      (leftInput.drop 5970) (rightInput.drop 14295) = rows := by
  change prefix028 ++ mergeCollectedSlices replayPatternDescending
    ((432, 510) :: schedule.drop 29) (leftInput.drop 5970) (rightInput.drop 14295) = rows
  exact attachCheckedSlice leftInput rightInput prefix028
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows rows
    5970 14295 432 510 6402 14805 (schedule.drop 29) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.checked)
    foldAt029

theorem foldAt027 :
    prefix027 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 27)
      (leftInput.drop 5561) (rightInput.drop 13783) = rows := by
  change prefix027 ++ mergeCollectedSlices replayPatternDescending
    ((409, 512) :: schedule.drop 28) (leftInput.drop 5561) (rightInput.drop 13783) = rows
  exact attachCheckedSlice leftInput rightInput prefix027
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows rows
    5561 13783 409 512 5970 14295 (schedule.drop 28) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.checked)
    foldAt028

theorem foldAt026 :
    prefix026 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 26)
      (leftInput.drop 5552) (rightInput.drop 13271) = rows := by
  change prefix026 ++ mergeCollectedSlices replayPatternDescending
    ((9, 512) :: schedule.drop 27) (leftInput.drop 5552) (rightInput.drop 13271) = rows
  exact attachCheckedSlice leftInput rightInput prefix026
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows rows
    5552 13271 9 512 5561 13783 (schedule.drop 27) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.checked)
    foldAt027

theorem foldAt025 :
    prefix025 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 25)
      (leftInput.drop 5424) (rightInput.drop 12782) = rows := by
  change prefix025 ++ mergeCollectedSlices replayPatternDescending
    ((128, 489) :: schedule.drop 26) (leftInput.drop 5424) (rightInput.drop 12782) = rows
  exact attachCheckedSlice leftInput rightInput prefix025
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows rows
    5424 12782 128 489 5552 13271 (schedule.drop 26) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.checked)
    foldAt026

theorem foldAt024 :
    prefix024 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 24)
      (leftInput.drop 5073) (rightInput.drop 12272) = rows := by
  change prefix024 ++ mergeCollectedSlices replayPatternDescending
    ((351, 510) :: schedule.drop 25) (leftInput.drop 5073) (rightInput.drop 12272) = rows
  exact attachCheckedSlice leftInput rightInput prefix024
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows rows
    5073 12272 351 510 5424 12782 (schedule.drop 25) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.checked)
    foldAt025

theorem foldAt023 :
    prefix023 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 23)
      (leftInput.drop 4894) (rightInput.drop 11763) = rows := by
  change prefix023 ++ mergeCollectedSlices replayPatternDescending
    ((179, 509) :: schedule.drop 24) (leftInput.drop 4894) (rightInput.drop 11763) = rows
  exact attachCheckedSlice leftInput rightInput prefix023
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows rows
    4894 11763 179 509 5073 12272 (schedule.drop 24) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.checked)
    foldAt024

theorem foldAt022 :
    prefix022 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 22)
      (leftInput.drop 4838) (rightInput.drop 11251) = rows := by
  change prefix022 ++ mergeCollectedSlices replayPatternDescending
    ((56, 512) :: schedule.drop 23) (leftInput.drop 4838) (rightInput.drop 11251) = rows
  exact attachCheckedSlice leftInput rightInput prefix022
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows rows
    4838 11251 56 512 4894 11763 (schedule.drop 23) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.checked)
    foldAt023

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps014To021 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt021 :
    prefix021 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 21)
      (leftInput.drop 4732) (rightInput.drop 10739) = rows := by
  change prefix021 ++ mergeCollectedSlices replayPatternDescending
    ((106, 512) :: schedule.drop 22) (leftInput.drop 4732) (rightInput.drop 10739) = rows
  exact attachCheckedSlice leftInput rightInput prefix021
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows rows
    4732 10739 106 512 4838 11251 (schedule.drop 22) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.checked)
    foldAt022

theorem foldAt020 :
    prefix020 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 20)
      (leftInput.drop 4515) (rightInput.drop 10227) = rows := by
  change prefix020 ++ mergeCollectedSlices replayPatternDescending
    ((217, 512) :: schedule.drop 21) (leftInput.drop 4515) (rightInput.drop 10227) = rows
  exact attachCheckedSlice leftInput rightInput prefix020
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows rows
    4515 10227 217 512 4732 10739 (schedule.drop 21) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.checked)
    foldAt021

theorem foldAt019 :
    prefix019 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 19)
      (leftInput.drop 4403) (rightInput.drop 9716) = rows := by
  change prefix019 ++ mergeCollectedSlices replayPatternDescending
    ((112, 511) :: schedule.drop 20) (leftInput.drop 4403) (rightInput.drop 9716) = rows
  exact attachCheckedSlice leftInput rightInput prefix019
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows rows
    4403 9716 112 511 4515 10227 (schedule.drop 20) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.checked)
    foldAt020

theorem foldAt018 :
    prefix018 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 18)
      (leftInput.drop 4011) (rightInput.drop 9207) = rows := by
  change prefix018 ++ mergeCollectedSlices replayPatternDescending
    ((392, 509) :: schedule.drop 19) (leftInput.drop 4011) (rightInput.drop 9207) = rows
  exact attachCheckedSlice leftInput rightInput prefix018
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows rows
    4011 9207 392 509 4403 9716 (schedule.drop 19) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.checked)
    foldAt019

theorem foldAt017 :
    prefix017 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 17)
      (leftInput.drop 3543) (rightInput.drop 8695) = rows := by
  change prefix017 ++ mergeCollectedSlices replayPatternDescending
    ((468, 512) :: schedule.drop 18) (leftInput.drop 3543) (rightInput.drop 8695) = rows
  exact attachCheckedSlice leftInput rightInput prefix017
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows rows
    3543 8695 468 512 4011 9207 (schedule.drop 18) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.checked)
    foldAt018

theorem foldAt016 :
    prefix016 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 16)
      (leftInput.drop 3099) (rightInput.drop 8183) = rows := by
  change prefix016 ++ mergeCollectedSlices replayPatternDescending
    ((444, 512) :: schedule.drop 17) (leftInput.drop 3099) (rightInput.drop 8183) = rows
  exact attachCheckedSlice leftInput rightInput prefix016
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows rows
    3099 8183 444 512 3543 8695 (schedule.drop 17) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.checked)
    foldAt017

theorem foldAt015 :
    prefix015 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 15)
      (leftInput.drop 2784) (rightInput.drop 7671) = rows := by
  change prefix015 ++ mergeCollectedSlices replayPatternDescending
    ((315, 512) :: schedule.drop 16) (leftInput.drop 2784) (rightInput.drop 7671) = rows
  exact attachCheckedSlice leftInput rightInput prefix015
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows rows
    2784 7671 315 512 3099 8183 (schedule.drop 16) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.checked)
    foldAt016

theorem foldAt014 :
    prefix014 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 14)
      (leftInput.drop 2613) (rightInput.drop 7159) = rows := by
  change prefix014 ++ mergeCollectedSlices replayPatternDescending
    ((171, 512) :: schedule.drop 15) (leftInput.drop 2613) (rightInput.drop 7159) = rows
  exact attachCheckedSlice leftInput rightInput prefix014
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows rows
    2613 7159 171 512 2784 7671 (schedule.drop 15) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.checked)
    foldAt015

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps000To005 -/
section
/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps006To013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt013 :
    prefix013 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 13)
      (leftInput.drop 2463) (rightInput.drop 6647) = rows := by
  change prefix013 ++ mergeCollectedSlices replayPatternDescending
    ((150, 512) :: schedule.drop 14) (leftInput.drop 2463) (rightInput.drop 6647) = rows
  exact attachCheckedSlice leftInput rightInput prefix013
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows rows
    2463 6647 150 512 2613 7159 (schedule.drop 14) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.checked)
    foldAt014

theorem foldAt012 :
    prefix012 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 12)
      (leftInput.drop 2211) (rightInput.drop 6135) = rows := by
  change prefix012 ++ mergeCollectedSlices replayPatternDescending
    ((252, 512) :: schedule.drop 13) (leftInput.drop 2211) (rightInput.drop 6135) = rows
  exact attachCheckedSlice leftInput rightInput prefix012
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows rows
    2211 6135 252 512 2463 6647 (schedule.drop 13) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.checked)
    foldAt013

theorem foldAt011 :
    prefix011 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 11)
      (leftInput.drop 2002) (rightInput.drop 5623) = rows := by
  change prefix011 ++ mergeCollectedSlices replayPatternDescending
    ((209, 512) :: schedule.drop 12) (leftInput.drop 2002) (rightInput.drop 5623) = rows
  exact attachCheckedSlice leftInput rightInput prefix011
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows rows
    2002 5623 209 512 2211 6135 (schedule.drop 12) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.checked)
    foldAt012

theorem foldAt010 :
    prefix010 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 10)
      (leftInput.drop 1987) (rightInput.drop 5111) = rows := by
  change prefix010 ++ mergeCollectedSlices replayPatternDescending
    ((15, 512) :: schedule.drop 11) (leftInput.drop 1987) (rightInput.drop 5111) = rows
  exact attachCheckedSlice leftInput rightInput prefix010
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows rows
    1987 5111 15 512 2002 5623 (schedule.drop 11) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.checked)
    foldAt011

theorem foldAt009 :
    prefix009 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 9)
      (leftInput.drop 1956) (rightInput.drop 4599) = rows := by
  change prefix009 ++ mergeCollectedSlices replayPatternDescending
    ((31, 512) :: schedule.drop 10) (leftInput.drop 1956) (rightInput.drop 4599) = rows
  exact attachCheckedSlice leftInput rightInput prefix009
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows rows
    1956 4599 31 512 1987 5111 (schedule.drop 10) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.checked)
    foldAt010

theorem foldAt008 :
    prefix008 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 8)
      (leftInput.drop 1899) (rightInput.drop 4089) = rows := by
  change prefix008 ++ mergeCollectedSlices replayPatternDescending
    ((57, 510) :: schedule.drop 9) (leftInput.drop 1899) (rightInput.drop 4089) = rows
  exact attachCheckedSlice leftInput rightInput prefix008
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows rows
    1899 4089 57 510 1956 4599 (schedule.drop 9) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.checked)
    foldAt009

theorem foldAt007 :
    prefix007 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 7)
      (leftInput.drop 1443) (rightInput.drop 3584) = rows := by
  change prefix007 ++ mergeCollectedSlices replayPatternDescending
    ((456, 505) :: schedule.drop 8) (leftInput.drop 1443) (rightInput.drop 3584) = rows
  exact attachCheckedSlice leftInput rightInput prefix007
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows rows
    1443 3584 456 505 1899 4089 (schedule.drop 8) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.checked)
    foldAt008

theorem foldAt006 :
    prefix006 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 6)
      (leftInput.drop 1128) (rightInput.drop 3072) = rows := by
  change prefix006 ++ mergeCollectedSlices replayPatternDescending
    ((315, 512) :: schedule.drop 7) (leftInput.drop 1128) (rightInput.drop 3072) = rows
  exact attachCheckedSlice leftInput rightInput prefix006
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows rows
    1128 3072 315 512 1443 3584 (schedule.drop 7) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.checked)
    foldAt007

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121FoldSplitSteps000To005 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit


theorem foldAt005 :
    prefix005 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 5)
      (leftInput.drop 756) (rightInput.drop 2560) = rows := by
  change prefix005 ++ mergeCollectedSlices replayPatternDescending
    ((372, 512) :: schedule.drop 6) (leftInput.drop 756) (rightInput.drop 2560) = rows
  exact attachCheckedSlice leftInput rightInput prefix005
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows rows
    756 2560 372 512 1128 3072 (schedule.drop 6) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.checked)
    foldAt006

theorem foldAt004 :
    prefix004 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 4)
      (leftInput.drop 327) (rightInput.drop 2048) = rows := by
  change prefix004 ++ mergeCollectedSlices replayPatternDescending
    ((429, 512) :: schedule.drop 5) (leftInput.drop 327) (rightInput.drop 2048) = rows
  exact attachCheckedSlice leftInput rightInput prefix004
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows rows
    327 2048 429 512 756 2560 (schedule.drop 5) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.checked)
    foldAt005

theorem foldAt003 :
    prefix003 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 3)
      (leftInput.drop 0) (rightInput.drop 1536) = rows := by
  change prefix003 ++ mergeCollectedSlices replayPatternDescending
    ((327, 512) :: schedule.drop 4) (leftInput.drop 0) (rightInput.drop 1536) = rows
  exact attachCheckedSlice leftInput rightInput prefix003
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.rows rows
    0 1536 327 512 327 2048 (schedule.drop 4) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.checked)
    foldAt004

theorem foldAt002 :
    prefix002 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 2)
      (leftInput.drop 0) (rightInput.drop 1024) = rows := by
  change prefix002 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 3) (leftInput.drop 0) (rightInput.drop 1024) = rows
  exact attachCheckedSlice leftInput rightInput prefix002
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.rows rows
    0 1024 0 512 0 1536 (schedule.drop 3) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.checked)
    foldAt003

theorem foldAt001 :
    prefix001 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 1)
      (leftInput.drop 0) (rightInput.drop 512) = rows := by
  change prefix001 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 2) (leftInput.drop 0) (rightInput.drop 512) = rows
  exact attachCheckedSlice leftInput rightInput prefix001
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.rows rows
    0 512 0 512 0 1024 (schedule.drop 2) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.checked)
    foldAt002

theorem foldAt000 :
    prefix000 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 0)
      (leftInput.drop 0) (rightInput.drop 0) = rows := by
  change prefix000 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 1) (leftInput.drop 0) (rightInput.drop 0) = rows
  exact attachCheckedSlice leftInput rightInput prefix000
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.rows rows
    0 0 0 512 0 512 (schedule.drop 1) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.checked)
    foldAt001

end EN.Certificate.ReplayResidualRows.Merge03Part0121.FoldSplit
end
end
end

/- EN.Certificate.ReplayResidualRows.Merge03Part0121 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0121



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0242.source ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243.source

-- Residual merge aggregate fold split format v6

private theorem attachFirstCheckedSlice (left right page result : ReplayTerms)
    (a b : ℕ) (rest : List (ℕ × ℕ))
    (head : mergeCollected replayPatternDescending (a + b) (left.take a) (right.take b) = page)
    (tail : page ++ mergeCollectedSlices replayPatternDescending rest
      (left.drop a) (right.drop b) = result) :
    mergeCollectedSlices replayPatternDescending ((a, b) :: rest) left right = result := by
  simpa only [DataOnlyMerge.mergeCollectedSlices, head] using tail

theorem rowsMatch : mergeCollectedSlices replayPatternDescending schedule
    EN.Certificate.ReplayResidualRows.Merge02Part0242.rows
    EN.Certificate.ReplayResidualRows.Merge02Part0243.rows = rows := by
  have hs : schedule = (0, 512) :: schedule.drop 1 := rfl
  exact (congrArg (fun tiles => mergeCollectedSlices replayPatternDescending tiles
    EN.Certificate.ReplayResidualRows.Merge02Part0242.rows
    EN.Certificate.ReplayResidualRows.Merge02Part0243.rows) hs).trans
    (attachFirstCheckedSlice EN.Certificate.ReplayResidualRows.Merge02Part0242.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0243.rows
      EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.rows rows 0 512
      (schedule.drop 1) EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.checked
        FoldSplit.foldAt001)

theorem checked : ReplayCoefficientsEq source rows :=
  ReplayCoefficientsEq.trans (u := source) (v :=
    EN.Certificate.ReplayResidualRows.Merge02Part0242.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243.rows) (w := rows)
    (ReplayCoefficientsEq.append (u := EN.Certificate.ReplayResidualRows.Merge02Part0242.source)
      (u' := EN.Certificate.ReplayResidualRows.Merge02Part0242.rows)
      (v := EN.Certificate.ReplayResidualRows.Merge02Part0243.source) (v' :=
        EN.Certificate.ReplayResidualRows.Merge02Part0243.rows)
        EN.Certificate.ReplayResidualRows.Merge02Part0242.checked
        EN.Certificate.ReplayResidualRows.Merge02Part0243.checked)
    (replayCoefficientsEq_mergeSlices replayPatternDescending schedule
      EN.Certificate.ReplayResidualRows.Merge02Part0242.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0243.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  ReplaySameKeys.trans (u := source) (v :=
    EN.Certificate.ReplayResidualRows.Merge02Part0242.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243.rows) (w := rows)
    (ReplaySameKeys.append (u := EN.Certificate.ReplayResidualRows.Merge02Part0242.source) (u'
      := EN.Certificate.ReplayResidualRows.Merge02Part0242.rows)
      (v := EN.Certificate.ReplayResidualRows.Merge02Part0243.source) (v' :=
        EN.Certificate.ReplayResidualRows.Merge02Part0243.rows)
        EN.Certificate.ReplayResidualRows.Merge02Part0242.keysMatch
        EN.Certificate.ReplayResidualRows.Merge02Part0243.keysMatch)
    (replaySameKeys_mergeSlices replayPatternDescending schedule
      EN.Certificate.ReplayResidualRows.Merge02Part0242.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0243.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge03Part0121
end
end
