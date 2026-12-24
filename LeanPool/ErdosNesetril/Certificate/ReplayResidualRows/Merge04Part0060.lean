/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0060Slice000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0060Slice026
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0060Slice047
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0060Slice067
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0060Slice076

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitBase -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060


/-- The successive input slice sizes used by this coefficient collection stage. -/
noncomputable def schedule : List (ℕ × ℕ) := [(0, 512), (0, 512), (0, 512), (0, 512), (0, 512),
    (0, 512), (0, 512), (0, 512), (442, 412), (512, 506), (512, 512), (512, 511), (512, 512),
    (506, 511), (504, 512), (504, 512), (507, 512), (498, 512), (460, 512), (464, 491), (512,
    512), (495, 483), (503, 512), (503, 511), (502, 512), (494, 507), (506, 512), (506, 512),
    (503, 512), (503, 512), (467, 511), (498, 512), (462, 512), (439, 508), (508, 509), (505,
    510), (512, 512), (510, 512), (508, 510), (501, 504), (495, 512), (487, 512), (504, 505),
    (492, 502), (472, 505), (440, 496), (471, 511), (445, 509), (447, 512), (447, 507), (340,
    483), (449, 423), (506, 406), (509, 468), (489, 485), (476, 479), (480, 458), (469, 454),
    (452, 439), (502, 451), (417, 469), (401, 314), (406, 508), (426, 512), (372, 511), (406,
    512), (374, 512), (342, 512), (233, 512), (359, 446), (510, 505), (510, 466), (509, 512),
    (492, 457), (473, 509), (386, 512), (481, 452), (490, 506), (464, 370), (498, 497), (402,
    507), (409, 492), (439, 382), (264, 356), (436, 291), (438, 503), (420, 512), (203, 512),
    (368, 379), (439, 244), (237, 261)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows

end EN.Certificate.ReplayResidualRows.Merge04Part0060

namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


/-- The left list of weighted patterns supplied to this merge step. -/
noncomputable def leftInput : ReplayTerms := EN.Certificate.ReplayResidualRows.Merge03Part0120.rows
/-- The right list of weighted patterns supplied to this merge step. -/
noncomputable def rightInput : ReplayTerms := EN.Certificate.ReplayResidualRows.Merge03Part0121.rows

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
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice000.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice001.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice002.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice003.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice004.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice005.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice006.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice007.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice008.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice009.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice010.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice011.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice012.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice013.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice014.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice015.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice016.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice017.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice018.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice019.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice020.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice021.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice022.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice023.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice024.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice025.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice026.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice027.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice028.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice029.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice030.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice031.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice032.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice033.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice034.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice035.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice036.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice037.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice038.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice039.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice040.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice041.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice042.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice043.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice044.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice045.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice046.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice047.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice048.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice049.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice050.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice051.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice052.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice053.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice054.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice055.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice056.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice057.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice058.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice059.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice060.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice061.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice062.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice063.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice064.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice065.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice066.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice067.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice068.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage069 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice069.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage070 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice070.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage071 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice071.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage072 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice072.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage073 :
    EN.Certificate.ReplayResidualRows.Merge03Part0120Slice073.rows.length = 470 := by
  decide +kernel

theorem leftLength : leftInput.length = 37846 := by
  change EN.Certificate.ReplayResidualRows.Merge03Part0120.rows.length = 37846
  unfold EN.Certificate.ReplayResidualRows.Merge03Part0120.rows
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
    (appendLength (leftLengthPage000) leftLengthPage001) leftLengthPage002) leftLengthPage003)
    leftLengthPage004) leftLengthPage005) leftLengthPage006) leftLengthPage007)
    leftLengthPage008) leftLengthPage009) leftLengthPage010) leftLengthPage011)
    leftLengthPage012) leftLengthPage013) leftLengthPage014) leftLengthPage015)
    leftLengthPage016) leftLengthPage017) leftLengthPage018) leftLengthPage019)
    leftLengthPage020) leftLengthPage021) leftLengthPage022) leftLengthPage023)
    leftLengthPage024) leftLengthPage025) leftLengthPage026) leftLengthPage027)
    leftLengthPage028) leftLengthPage029) leftLengthPage030) leftLengthPage031)
    leftLengthPage032) leftLengthPage033) leftLengthPage034) leftLengthPage035)
    leftLengthPage036) leftLengthPage037) leftLengthPage038) leftLengthPage039)
    leftLengthPage040) leftLengthPage041) leftLengthPage042) leftLengthPage043)
    leftLengthPage044) leftLengthPage045) leftLengthPage046) leftLengthPage047)
    leftLengthPage048) leftLengthPage049) leftLengthPage050) leftLengthPage051)
    leftLengthPage052) leftLengthPage053) leftLengthPage054) leftLengthPage055)
    leftLengthPage056) leftLengthPage057) leftLengthPage058) leftLengthPage059)
    leftLengthPage060) leftLengthPage061) leftLengthPage062) leftLengthPage063)
    leftLengthPage064) leftLengthPage065) leftLengthPage066) leftLengthPage067)
    leftLengthPage068) leftLengthPage069) leftLengthPage070) leftLengthPage071)
    leftLengthPage072) leftLengthPage073

theorem rightLengthPage000 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice000.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice001.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice002.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice003.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice004.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice005.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice006.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice007.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice008.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice009.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice010.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice011.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice012.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice013.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice014.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice015.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice016.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice017.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice018.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice019.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice020.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice021.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice022.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice023.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice024.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice025.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice026.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice027.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice028.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice029.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice030.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice031.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice032.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice033.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice034.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice035.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice036.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice037.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice038.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice039.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice040.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice041.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice042.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice043.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice044.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice045.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice046.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice047.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice048.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice049.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice050.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice051.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice052.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice053.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice054.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice055.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice056.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice057.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice058.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice059.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice060.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice061.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice062.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice063.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice064.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice065.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice066.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice067.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice068.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage069 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice069.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage070 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice070.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage071 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice071.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage072 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice072.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage073 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice073.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage074 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice074.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage075 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice075.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage076 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice076.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage077 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice077.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage078 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice078.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage079 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice079.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage080 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice080.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage081 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice081.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage082 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice082.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage083 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice083.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage084 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice084.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage085 :
    EN.Certificate.ReplayResidualRows.Merge03Part0121Slice085.rows.length = 426 := by
  decide +kernel

theorem rightLength : rightInput.length = 43946 := by
  change EN.Certificate.ReplayResidualRows.Merge03Part0121.rows.length = 43946
  unfold EN.Certificate.ReplayResidualRows.Merge03Part0121.rows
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
    rightLengthPage083) rightLengthPage084) rightLengthPage085

/-- The accumulated weighted patterns through prefix 000. -/
noncomputable def prefix000 : ReplayTerms := []
/-- The accumulated weighted patterns through prefix 001. -/
noncomputable def prefix001 : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.rows
/-- The accumulated weighted patterns through prefix 002. -/
noncomputable def prefix002 : ReplayTerms := prefix001 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.rows
/-- The accumulated weighted patterns through prefix 003. -/
noncomputable def prefix003 : ReplayTerms := prefix002 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.rows
/-- The accumulated weighted patterns through prefix 004. -/
noncomputable def prefix004 : ReplayTerms := prefix003 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.rows
/-- The accumulated weighted patterns through prefix 005. -/
noncomputable def prefix005 : ReplayTerms := prefix004 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.rows
/-- The accumulated weighted patterns through prefix 006. -/
noncomputable def prefix006 : ReplayTerms := prefix005 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.rows
/-- The accumulated weighted patterns through prefix 007. -/
noncomputable def prefix007 : ReplayTerms := prefix006 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.rows
/-- The accumulated weighted patterns through prefix 008. -/
noncomputable def prefix008 : ReplayTerms := prefix007 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.rows
/-- The accumulated weighted patterns through prefix 009. -/
noncomputable def prefix009 : ReplayTerms := prefix008 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.rows
/-- The accumulated weighted patterns through prefix 010. -/
noncomputable def prefix010 : ReplayTerms := prefix009 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.rows
/-- The accumulated weighted patterns through prefix 011. -/
noncomputable def prefix011 : ReplayTerms := prefix010 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.rows
/-- The accumulated weighted patterns through prefix 012. -/
noncomputable def prefix012 : ReplayTerms := prefix011 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.rows
/-- The accumulated weighted patterns through prefix 013. -/
noncomputable def prefix013 : ReplayTerms := prefix012 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.rows
/-- The accumulated weighted patterns through prefix 014. -/
noncomputable def prefix014 : ReplayTerms := prefix013 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.rows
/-- The accumulated weighted patterns through prefix 015. -/
noncomputable def prefix015 : ReplayTerms := prefix014 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.rows
/-- The accumulated weighted patterns through prefix 016. -/
noncomputable def prefix016 : ReplayTerms := prefix015 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.rows
/-- The accumulated weighted patterns through prefix 017. -/
noncomputable def prefix017 : ReplayTerms := prefix016 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.rows
/-- The accumulated weighted patterns through prefix 018. -/
noncomputable def prefix018 : ReplayTerms := prefix017 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.rows
/-- The accumulated weighted patterns through prefix 019. -/
noncomputable def prefix019 : ReplayTerms := prefix018 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.rows
/-- The accumulated weighted patterns through prefix 020. -/
noncomputable def prefix020 : ReplayTerms := prefix019 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.rows
/-- The accumulated weighted patterns through prefix 021. -/
noncomputable def prefix021 : ReplayTerms := prefix020 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.rows
/-- The accumulated weighted patterns through prefix 022. -/
noncomputable def prefix022 : ReplayTerms := prefix021 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.rows
/-- The accumulated weighted patterns through prefix 023. -/
noncomputable def prefix023 : ReplayTerms := prefix022 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.rows
/-- The accumulated weighted patterns through prefix 024. -/
noncomputable def prefix024 : ReplayTerms := prefix023 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.rows
/-- The accumulated weighted patterns through prefix 025. -/
noncomputable def prefix025 : ReplayTerms := prefix024 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.rows
/-- The accumulated weighted patterns through prefix 026. -/
noncomputable def prefix026 : ReplayTerms := prefix025 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.rows
/-- The accumulated weighted patterns through prefix 027. -/
noncomputable def prefix027 : ReplayTerms := prefix026 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.rows
/-- The accumulated weighted patterns through prefix 028. -/
noncomputable def prefix028 : ReplayTerms := prefix027 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.rows
/-- The accumulated weighted patterns through prefix 029. -/
noncomputable def prefix029 : ReplayTerms := prefix028 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.rows
/-- The accumulated weighted patterns through prefix 030. -/
noncomputable def prefix030 : ReplayTerms := prefix029 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows
/-- The accumulated weighted patterns through prefix 031. -/
noncomputable def prefix031 : ReplayTerms := prefix030 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows
/-- The accumulated weighted patterns through prefix 032. -/
noncomputable def prefix032 : ReplayTerms := prefix031 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows
/-- The accumulated weighted patterns through prefix 033. -/
noncomputable def prefix033 : ReplayTerms := prefix032 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows
/-- The accumulated weighted patterns through prefix 034. -/
noncomputable def prefix034 : ReplayTerms := prefix033 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows
/-- The accumulated weighted patterns through prefix 035. -/
noncomputable def prefix035 : ReplayTerms := prefix034 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows
/-- The accumulated weighted patterns through prefix 036. -/
noncomputable def prefix036 : ReplayTerms := prefix035 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows
/-- The accumulated weighted patterns through prefix 037. -/
noncomputable def prefix037 : ReplayTerms := prefix036 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows
/-- The accumulated weighted patterns through prefix 038. -/
noncomputable def prefix038 : ReplayTerms := prefix037 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows
/-- The accumulated weighted patterns through prefix 039. -/
noncomputable def prefix039 : ReplayTerms := prefix038 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows
/-- The accumulated weighted patterns through prefix 040. -/
noncomputable def prefix040 : ReplayTerms := prefix039 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows
/-- The accumulated weighted patterns through prefix 041. -/
noncomputable def prefix041 : ReplayTerms := prefix040 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows
/-- The accumulated weighted patterns through prefix 042. -/
noncomputable def prefix042 : ReplayTerms := prefix041 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows
/-- The accumulated weighted patterns through prefix 043. -/
noncomputable def prefix043 : ReplayTerms := prefix042 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows
/-- The accumulated weighted patterns through prefix 044. -/
noncomputable def prefix044 : ReplayTerms := prefix043 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows
/-- The accumulated weighted patterns through prefix 045. -/
noncomputable def prefix045 : ReplayTerms := prefix044 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows
/-- The accumulated weighted patterns through prefix 046. -/
noncomputable def prefix046 : ReplayTerms := prefix045 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows
/-- The accumulated weighted patterns through prefix 047. -/
noncomputable def prefix047 : ReplayTerms := prefix046 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows
/-- The accumulated weighted patterns through prefix 048. -/
noncomputable def prefix048 : ReplayTerms := prefix047 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows
/-- The accumulated weighted patterns through prefix 049. -/
noncomputable def prefix049 : ReplayTerms := prefix048 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows
/-- The accumulated weighted patterns through prefix 050. -/
noncomputable def prefix050 : ReplayTerms := prefix049 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows
/-- The accumulated weighted patterns through prefix 051. -/
noncomputable def prefix051 : ReplayTerms := prefix050 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows
/-- The accumulated weighted patterns through prefix 052. -/
noncomputable def prefix052 : ReplayTerms := prefix051 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows
/-- The accumulated weighted patterns through prefix 053. -/
noncomputable def prefix053 : ReplayTerms := prefix052 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows
/-- The accumulated weighted patterns through prefix 054. -/
noncomputable def prefix054 : ReplayTerms := prefix053 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows
/-- The accumulated weighted patterns through prefix 055. -/
noncomputable def prefix055 : ReplayTerms := prefix054 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows
/-- The accumulated weighted patterns through prefix 056. -/
noncomputable def prefix056 : ReplayTerms := prefix055 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows
/-- The accumulated weighted patterns through prefix 057. -/
noncomputable def prefix057 : ReplayTerms := prefix056 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows
/-- The accumulated weighted patterns through prefix 058. -/
noncomputable def prefix058 : ReplayTerms := prefix057 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows
/-- The accumulated weighted patterns through prefix 059. -/
noncomputable def prefix059 : ReplayTerms := prefix058 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows
/-- The accumulated weighted patterns through prefix 060. -/
noncomputable def prefix060 : ReplayTerms := prefix059 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows
/-- The accumulated weighted patterns through prefix 061. -/
noncomputable def prefix061 : ReplayTerms := prefix060 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows
/-- The accumulated weighted patterns through prefix 062. -/
noncomputable def prefix062 : ReplayTerms := prefix061 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows
/-- The accumulated weighted patterns through prefix 063. -/
noncomputable def prefix063 : ReplayTerms := prefix062 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows
/-- The accumulated weighted patterns through prefix 064. -/
noncomputable def prefix064 : ReplayTerms := prefix063 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows
/-- The accumulated weighted patterns through prefix 065. -/
noncomputable def prefix065 : ReplayTerms := prefix064 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows
/-- The accumulated weighted patterns through prefix 066. -/
noncomputable def prefix066 : ReplayTerms := prefix065 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows
/-- The accumulated weighted patterns through prefix 067. -/
noncomputable def prefix067 : ReplayTerms := prefix066 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows
/-- The accumulated weighted patterns through prefix 068. -/
noncomputable def prefix068 : ReplayTerms := prefix067 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows
/-- The accumulated weighted patterns through prefix 069. -/
noncomputable def prefix069 : ReplayTerms := prefix068 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows
/-- The accumulated weighted patterns through prefix 070. -/
noncomputable def prefix070 : ReplayTerms := prefix069 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows
/-- The accumulated weighted patterns through prefix 071. -/
noncomputable def prefix071 : ReplayTerms := prefix070 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows
/-- The accumulated weighted patterns through prefix 072. -/
noncomputable def prefix072 : ReplayTerms := prefix071 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows
/-- The accumulated weighted patterns through prefix 073. -/
noncomputable def prefix073 : ReplayTerms := prefix072 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows
/-- The accumulated weighted patterns through prefix 074. -/
noncomputable def prefix074 : ReplayTerms := prefix073 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows
/-- The accumulated weighted patterns through prefix 075. -/
noncomputable def prefix075 : ReplayTerms := prefix074 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows
/-- The accumulated weighted patterns through prefix 076. -/
noncomputable def prefix076 : ReplayTerms := prefix075 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows
/-- The accumulated weighted patterns through prefix 077. -/
noncomputable def prefix077 : ReplayTerms := prefix076 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows
/-- The accumulated weighted patterns through prefix 078. -/
noncomputable def prefix078 : ReplayTerms := prefix077 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows
/-- The accumulated weighted patterns through prefix 079. -/
noncomputable def prefix079 : ReplayTerms := prefix078 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows
/-- The accumulated weighted patterns through prefix 080. -/
noncomputable def prefix080 : ReplayTerms := prefix079 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows
/-- The accumulated weighted patterns through prefix 081. -/
noncomputable def prefix081 : ReplayTerms := prefix080 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows
/-- The accumulated weighted patterns through prefix 082. -/
noncomputable def prefix082 : ReplayTerms := prefix081 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows
/-- The accumulated weighted patterns through prefix 083. -/
noncomputable def prefix083 : ReplayTerms := prefix082 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows
/-- The accumulated weighted patterns through prefix 084. -/
noncomputable def prefix084 : ReplayTerms := prefix083 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows
/-- The accumulated weighted patterns through prefix 085. -/
noncomputable def prefix085 : ReplayTerms := prefix084 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows
/-- The accumulated weighted patterns through prefix 086. -/
noncomputable def prefix086 : ReplayTerms := prefix085 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows
/-- The accumulated weighted patterns through prefix 087. -/
noncomputable def prefix087 : ReplayTerms := prefix086 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows
/-- The accumulated weighted patterns through prefix 088. -/
noncomputable def prefix088 : ReplayTerms := prefix087 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows
/-- The accumulated weighted patterns through prefix 089. -/
noncomputable def prefix089 : ReplayTerms := prefix088 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows
/-- The accumulated weighted patterns through prefix 090. -/
noncomputable def prefix090 : ReplayTerms := prefix089 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows
/-- The accumulated weighted patterns through prefix 091. -/
noncomputable def prefix091 : ReplayTerms := prefix090 ++
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows

theorem prefixRows : prefix091 = rows := by
  simp only [rows, List.append_assoc,
    prefix091, prefix090, prefix089, prefix088, prefix087, prefix086, prefix085, prefix084,
    prefix083, prefix082, prefix081, prefix080, prefix079, prefix078, prefix077, prefix076,
    prefix075, prefix074, prefix073, prefix072, prefix071, prefix070, prefix069, prefix068,
    prefix067, prefix066, prefix065, prefix064, prefix063, prefix062, prefix061, prefix060,
    prefix059, prefix058, prefix057, prefix056, prefix055, prefix054, prefix053, prefix052,
    prefix051, prefix050, prefix049, prefix048, prefix047, prefix046, prefix045, prefix044,
    prefix043, prefix042, prefix041, prefix040, prefix039, prefix038, prefix037, prefix036,
    prefix035, prefix034, prefix033, prefix032, prefix031, prefix030, prefix029, prefix028,
    prefix027, prefix026, prefix025, prefix024, prefix023, prefix022, prefix021, prefix020,
    prefix019, prefix018, prefix017, prefix016, prefix015, prefix014, prefix013, prefix012,
    prefix011, prefix010, prefix009, prefix008, prefix007, prefix006, prefix005, prefix004,
    prefix003, prefix002, prefix001]

theorem foldAt091 :
    prefix091 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 91)
      (leftInput.drop 37846) (rightInput.drop 43946) = rows := by
  have endSchedule : schedule.drop 91 = [] := by decide +kernel
  have leftEnd : leftInput.drop 37846 = [] := List.drop_eq_nil_of_le leftLength.le
  have rightEnd : rightInput.drop 43946 = [] := List.drop_eq_nil_of_le rightLength.le
  have suffixEnd : mergeCollectedSlices replayPatternDescending (schedule.drop 91)
      (leftInput.drop 37846) (rightInput.drop 43946) = [] := by
    simp only [endSchedule, leftEnd, rightEnd, DataOnlyMerge.mergeCollectedSlices, List.nil_append]
  exact (congrArg (fun suffix => prefix091 ++ suffix) suffixEnd).trans
    ((List.append_nil prefix091).trans prefixRows)

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps019To026 -/
section
/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps083To090 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt090 :
    prefix090 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 90)
      (leftInput.drop 37609) (rightInput.drop 43685) = rows := by
  change prefix090 ++ mergeCollectedSlices replayPatternDescending
    ((237, 261) :: schedule.drop 91) (leftInput.drop 37609) (rightInput.drop 43685) = rows
  exact attachCheckedSlice leftInput rightInput prefix090
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows rows
    37609 43685 237 261 37846 43946 (schedule.drop 91) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.checked)
    foldAt091

theorem foldAt089 :
    prefix089 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 89)
      (leftInput.drop 37170) (rightInput.drop 43441) = rows := by
  change prefix089 ++ mergeCollectedSlices replayPatternDescending
    ((439, 244) :: schedule.drop 90) (leftInput.drop 37170) (rightInput.drop 43441) = rows
  exact attachCheckedSlice leftInput rightInput prefix089
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows rows
    37170 43441 439 244 37609 43685 (schedule.drop 90) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.checked)
    foldAt090

theorem foldAt088 :
    prefix088 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 88)
      (leftInput.drop 36802) (rightInput.drop 43062) = rows := by
  change prefix088 ++ mergeCollectedSlices replayPatternDescending
    ((368, 379) :: schedule.drop 89) (leftInput.drop 36802) (rightInput.drop 43062) = rows
  exact attachCheckedSlice leftInput rightInput prefix088
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows rows
    36802 43062 368 379 37170 43441 (schedule.drop 89) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.checked)
    foldAt089

theorem foldAt087 :
    prefix087 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 87)
      (leftInput.drop 36599) (rightInput.drop 42550) = rows := by
  change prefix087 ++ mergeCollectedSlices replayPatternDescending
    ((203, 512) :: schedule.drop 88) (leftInput.drop 36599) (rightInput.drop 42550) = rows
  exact attachCheckedSlice leftInput rightInput prefix087
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows rows
    36599 42550 203 512 36802 43062 (schedule.drop 88) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.checked)
    foldAt088

theorem foldAt086 :
    prefix086 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 86)
      (leftInput.drop 36179) (rightInput.drop 42038) = rows := by
  change prefix086 ++ mergeCollectedSlices replayPatternDescending
    ((420, 512) :: schedule.drop 87) (leftInput.drop 36179) (rightInput.drop 42038) = rows
  exact attachCheckedSlice leftInput rightInput prefix086
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows rows
    36179 42038 420 512 36599 42550 (schedule.drop 87) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.checked)
    foldAt087

theorem foldAt085 :
    prefix085 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 85)
      (leftInput.drop 35741) (rightInput.drop 41535) = rows := by
  change prefix085 ++ mergeCollectedSlices replayPatternDescending
    ((438, 503) :: schedule.drop 86) (leftInput.drop 35741) (rightInput.drop 41535) = rows
  exact attachCheckedSlice leftInput rightInput prefix085
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows rows
    35741 41535 438 503 36179 42038 (schedule.drop 86) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.checked)
    foldAt086

theorem foldAt084 :
    prefix084 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 84)
      (leftInput.drop 35305) (rightInput.drop 41244) = rows := by
  change prefix084 ++ mergeCollectedSlices replayPatternDescending
    ((436, 291) :: schedule.drop 85) (leftInput.drop 35305) (rightInput.drop 41244) = rows
  exact attachCheckedSlice leftInput rightInput prefix084
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows rows
    35305 41244 436 291 35741 41535 (schedule.drop 85) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.checked)
    foldAt085

theorem foldAt083 :
    prefix083 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 83)
      (leftInput.drop 35041) (rightInput.drop 40888) = rows := by
  change prefix083 ++ mergeCollectedSlices replayPatternDescending
    ((264, 356) :: schedule.drop 84) (leftInput.drop 35041) (rightInput.drop 40888) = rows
  exact attachCheckedSlice leftInput rightInput prefix083
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows rows
    35041 40888 264 356 35305 41244 (schedule.drop 84) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.checked)
    foldAt084

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps075To082 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt082 :
    prefix082 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 82)
      (leftInput.drop 34602) (rightInput.drop 40506) = rows := by
  change prefix082 ++ mergeCollectedSlices replayPatternDescending
    ((439, 382) :: schedule.drop 83) (leftInput.drop 34602) (rightInput.drop 40506) = rows
  exact attachCheckedSlice leftInput rightInput prefix082
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows rows
    34602 40506 439 382 35041 40888 (schedule.drop 83) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.checked)
    foldAt083

theorem foldAt081 :
    prefix081 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 81)
      (leftInput.drop 34193) (rightInput.drop 40014) = rows := by
  change prefix081 ++ mergeCollectedSlices replayPatternDescending
    ((409, 492) :: schedule.drop 82) (leftInput.drop 34193) (rightInput.drop 40014) = rows
  exact attachCheckedSlice leftInput rightInput prefix081
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows rows
    34193 40014 409 492 34602 40506 (schedule.drop 82) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.checked)
    foldAt082

theorem foldAt080 :
    prefix080 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 80)
      (leftInput.drop 33791) (rightInput.drop 39507) = rows := by
  change prefix080 ++ mergeCollectedSlices replayPatternDescending
    ((402, 507) :: schedule.drop 81) (leftInput.drop 33791) (rightInput.drop 39507) = rows
  exact attachCheckedSlice leftInput rightInput prefix080
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows rows
    33791 39507 402 507 34193 40014 (schedule.drop 81) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.checked)
    foldAt081

theorem foldAt079 :
    prefix079 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 79)
      (leftInput.drop 33293) (rightInput.drop 39010) = rows := by
  change prefix079 ++ mergeCollectedSlices replayPatternDescending
    ((498, 497) :: schedule.drop 80) (leftInput.drop 33293) (rightInput.drop 39010) = rows
  exact attachCheckedSlice leftInput rightInput prefix079
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows rows
    33293 39010 498 497 33791 39507 (schedule.drop 80) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.checked)
    foldAt080

theorem foldAt078 :
    prefix078 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 78)
      (leftInput.drop 32829) (rightInput.drop 38640) = rows := by
  change prefix078 ++ mergeCollectedSlices replayPatternDescending
    ((464, 370) :: schedule.drop 79) (leftInput.drop 32829) (rightInput.drop 38640) = rows
  exact attachCheckedSlice leftInput rightInput prefix078
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows rows
    32829 38640 464 370 33293 39010 (schedule.drop 79) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.checked)
    foldAt079

theorem foldAt077 :
    prefix077 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 77)
      (leftInput.drop 32339) (rightInput.drop 38134) = rows := by
  change prefix077 ++ mergeCollectedSlices replayPatternDescending
    ((490, 506) :: schedule.drop 78) (leftInput.drop 32339) (rightInput.drop 38134) = rows
  exact attachCheckedSlice leftInput rightInput prefix077
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows rows
    32339 38134 490 506 32829 38640 (schedule.drop 78) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.checked)
    foldAt078

theorem foldAt076 :
    prefix076 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 76)
      (leftInput.drop 31858) (rightInput.drop 37682) = rows := by
  change prefix076 ++ mergeCollectedSlices replayPatternDescending
    ((481, 452) :: schedule.drop 77) (leftInput.drop 31858) (rightInput.drop 37682) = rows
  exact attachCheckedSlice leftInput rightInput prefix076
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows rows
    31858 37682 481 452 32339 38134 (schedule.drop 77) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.checked)
    foldAt077

theorem foldAt075 :
    prefix075 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 75)
      (leftInput.drop 31472) (rightInput.drop 37170) = rows := by
  change prefix075 ++ mergeCollectedSlices replayPatternDescending
    ((386, 512) :: schedule.drop 76) (leftInput.drop 31472) (rightInput.drop 37170) = rows
  exact attachCheckedSlice leftInput rightInput prefix075
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows rows
    31472 37170 386 512 31858 37682 (schedule.drop 76) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.checked)
    foldAt076

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps067To074 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt074 :
    prefix074 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 74)
      (leftInput.drop 30999) (rightInput.drop 36661) = rows := by
  change prefix074 ++ mergeCollectedSlices replayPatternDescending
    ((473, 509) :: schedule.drop 75) (leftInput.drop 30999) (rightInput.drop 36661) = rows
  exact attachCheckedSlice leftInput rightInput prefix074
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows rows
    30999 36661 473 509 31472 37170 (schedule.drop 75) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.checked)
    foldAt075

theorem foldAt073 :
    prefix073 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 73)
      (leftInput.drop 30507) (rightInput.drop 36204) = rows := by
  change prefix073 ++ mergeCollectedSlices replayPatternDescending
    ((492, 457) :: schedule.drop 74) (leftInput.drop 30507) (rightInput.drop 36204) = rows
  exact attachCheckedSlice leftInput rightInput prefix073
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows rows
    30507 36204 492 457 30999 36661 (schedule.drop 74) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.checked)
    foldAt074

theorem foldAt072 :
    prefix072 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 72)
      (leftInput.drop 29998) (rightInput.drop 35692) = rows := by
  change prefix072 ++ mergeCollectedSlices replayPatternDescending
    ((509, 512) :: schedule.drop 73) (leftInput.drop 29998) (rightInput.drop 35692) = rows
  exact attachCheckedSlice leftInput rightInput prefix072
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows rows
    29998 35692 509 512 30507 36204 (schedule.drop 73) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.checked)
    foldAt073

theorem foldAt071 :
    prefix071 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 71)
      (leftInput.drop 29488) (rightInput.drop 35226) = rows := by
  change prefix071 ++ mergeCollectedSlices replayPatternDescending
    ((510, 466) :: schedule.drop 72) (leftInput.drop 29488) (rightInput.drop 35226) = rows
  exact attachCheckedSlice leftInput rightInput prefix071
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows rows
    29488 35226 510 466 29998 35692 (schedule.drop 72) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.checked)
    foldAt072

theorem foldAt070 :
    prefix070 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 70)
      (leftInput.drop 28978) (rightInput.drop 34721) = rows := by
  change prefix070 ++ mergeCollectedSlices replayPatternDescending
    ((510, 505) :: schedule.drop 71) (leftInput.drop 28978) (rightInput.drop 34721) = rows
  exact attachCheckedSlice leftInput rightInput prefix070
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows rows
    28978 34721 510 505 29488 35226 (schedule.drop 71) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.checked)
    foldAt071

theorem foldAt069 :
    prefix069 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 69)
      (leftInput.drop 28619) (rightInput.drop 34275) = rows := by
  change prefix069 ++ mergeCollectedSlices replayPatternDescending
    ((359, 446) :: schedule.drop 70) (leftInput.drop 28619) (rightInput.drop 34275) = rows
  exact attachCheckedSlice leftInput rightInput prefix069
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows rows
    28619 34275 359 446 28978 34721 (schedule.drop 70) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.checked)
    foldAt070

theorem foldAt068 :
    prefix068 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 68)
      (leftInput.drop 28386) (rightInput.drop 33763) = rows := by
  change prefix068 ++ mergeCollectedSlices replayPatternDescending
    ((233, 512) :: schedule.drop 69) (leftInput.drop 28386) (rightInput.drop 33763) = rows
  exact attachCheckedSlice leftInput rightInput prefix068
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows rows
    28386 33763 233 512 28619 34275 (schedule.drop 69) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.checked)
    foldAt069

theorem foldAt067 :
    prefix067 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 67)
      (leftInput.drop 28044) (rightInput.drop 33251) = rows := by
  change prefix067 ++ mergeCollectedSlices replayPatternDescending
    ((342, 512) :: schedule.drop 68) (leftInput.drop 28044) (rightInput.drop 33251) = rows
  exact attachCheckedSlice leftInput rightInput prefix067
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows rows
    28044 33251 342 512 28386 33763 (schedule.drop 68) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.checked)
    foldAt068

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps059To066 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt066 :
    prefix066 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 66)
      (leftInput.drop 27670) (rightInput.drop 32739) = rows := by
  change prefix066 ++ mergeCollectedSlices replayPatternDescending
    ((374, 512) :: schedule.drop 67) (leftInput.drop 27670) (rightInput.drop 32739) = rows
  exact attachCheckedSlice leftInput rightInput prefix066
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows rows
    27670 32739 374 512 28044 33251 (schedule.drop 67) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.checked)
    foldAt067

theorem foldAt065 :
    prefix065 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 65)
      (leftInput.drop 27264) (rightInput.drop 32227) = rows := by
  change prefix065 ++ mergeCollectedSlices replayPatternDescending
    ((406, 512) :: schedule.drop 66) (leftInput.drop 27264) (rightInput.drop 32227) = rows
  exact attachCheckedSlice leftInput rightInput prefix065
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows rows
    27264 32227 406 512 27670 32739 (schedule.drop 66) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.checked)
    foldAt066

theorem foldAt064 :
    prefix064 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 64)
      (leftInput.drop 26892) (rightInput.drop 31716) = rows := by
  change prefix064 ++ mergeCollectedSlices replayPatternDescending
    ((372, 511) :: schedule.drop 65) (leftInput.drop 26892) (rightInput.drop 31716) = rows
  exact attachCheckedSlice leftInput rightInput prefix064
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows rows
    26892 31716 372 511 27264 32227 (schedule.drop 65) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.checked)
    foldAt065

theorem foldAt063 :
    prefix063 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 63)
      (leftInput.drop 26466) (rightInput.drop 31204) = rows := by
  change prefix063 ++ mergeCollectedSlices replayPatternDescending
    ((426, 512) :: schedule.drop 64) (leftInput.drop 26466) (rightInput.drop 31204) = rows
  exact attachCheckedSlice leftInput rightInput prefix063
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows rows
    26466 31204 426 512 26892 31716 (schedule.drop 64) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.checked)
    foldAt064

theorem foldAt062 :
    prefix062 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 62)
      (leftInput.drop 26060) (rightInput.drop 30696) = rows := by
  change prefix062 ++ mergeCollectedSlices replayPatternDescending
    ((406, 508) :: schedule.drop 63) (leftInput.drop 26060) (rightInput.drop 30696) = rows
  exact attachCheckedSlice leftInput rightInput prefix062
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows rows
    26060 30696 406 508 26466 31204 (schedule.drop 63) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.checked)
    foldAt063

theorem foldAt061 :
    prefix061 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 61)
      (leftInput.drop 25659) (rightInput.drop 30382) = rows := by
  change prefix061 ++ mergeCollectedSlices replayPatternDescending
    ((401, 314) :: schedule.drop 62) (leftInput.drop 25659) (rightInput.drop 30382) = rows
  exact attachCheckedSlice leftInput rightInput prefix061
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows rows
    25659 30382 401 314 26060 30696 (schedule.drop 62) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.checked)
    foldAt062

theorem foldAt060 :
    prefix060 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 60)
      (leftInput.drop 25242) (rightInput.drop 29913) = rows := by
  change prefix060 ++ mergeCollectedSlices replayPatternDescending
    ((417, 469) :: schedule.drop 61) (leftInput.drop 25242) (rightInput.drop 29913) = rows
  exact attachCheckedSlice leftInput rightInput prefix060
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows rows
    25242 29913 417 469 25659 30382 (schedule.drop 61) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.checked)
    foldAt061

theorem foldAt059 :
    prefix059 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 59)
      (leftInput.drop 24740) (rightInput.drop 29462) = rows := by
  change prefix059 ++ mergeCollectedSlices replayPatternDescending
    ((502, 451) :: schedule.drop 60) (leftInput.drop 24740) (rightInput.drop 29462) = rows
  exact attachCheckedSlice leftInput rightInput prefix059
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows rows
    24740 29462 502 451 25242 29913 (schedule.drop 60) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.checked)
    foldAt060

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps051To058 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt058 :
    prefix058 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 58)
      (leftInput.drop 24288) (rightInput.drop 29023) = rows := by
  change prefix058 ++ mergeCollectedSlices replayPatternDescending
    ((452, 439) :: schedule.drop 59) (leftInput.drop 24288) (rightInput.drop 29023) = rows
  exact attachCheckedSlice leftInput rightInput prefix058
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows rows
    24288 29023 452 439 24740 29462 (schedule.drop 59) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.checked)
    foldAt059

theorem foldAt057 :
    prefix057 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 57)
      (leftInput.drop 23819) (rightInput.drop 28569) = rows := by
  change prefix057 ++ mergeCollectedSlices replayPatternDescending
    ((469, 454) :: schedule.drop 58) (leftInput.drop 23819) (rightInput.drop 28569) = rows
  exact attachCheckedSlice leftInput rightInput prefix057
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows rows
    23819 28569 469 454 24288 29023 (schedule.drop 58) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.checked)
    foldAt058

theorem foldAt056 :
    prefix056 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 56)
      (leftInput.drop 23339) (rightInput.drop 28111) = rows := by
  change prefix056 ++ mergeCollectedSlices replayPatternDescending
    ((480, 458) :: schedule.drop 57) (leftInput.drop 23339) (rightInput.drop 28111) = rows
  exact attachCheckedSlice leftInput rightInput prefix056
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows rows
    23339 28111 480 458 23819 28569 (schedule.drop 57) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.checked)
    foldAt057

theorem foldAt055 :
    prefix055 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 55)
      (leftInput.drop 22863) (rightInput.drop 27632) = rows := by
  change prefix055 ++ mergeCollectedSlices replayPatternDescending
    ((476, 479) :: schedule.drop 56) (leftInput.drop 22863) (rightInput.drop 27632) = rows
  exact attachCheckedSlice leftInput rightInput prefix055
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows rows
    22863 27632 476 479 23339 28111 (schedule.drop 56) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.checked)
    foldAt056

theorem foldAt054 :
    prefix054 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 54)
      (leftInput.drop 22374) (rightInput.drop 27147) = rows := by
  change prefix054 ++ mergeCollectedSlices replayPatternDescending
    ((489, 485) :: schedule.drop 55) (leftInput.drop 22374) (rightInput.drop 27147) = rows
  exact attachCheckedSlice leftInput rightInput prefix054
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows rows
    22374 27147 489 485 22863 27632 (schedule.drop 55) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.checked)
    foldAt055

theorem foldAt053 :
    prefix053 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 53)
      (leftInput.drop 21865) (rightInput.drop 26679) = rows := by
  change prefix053 ++ mergeCollectedSlices replayPatternDescending
    ((509, 468) :: schedule.drop 54) (leftInput.drop 21865) (rightInput.drop 26679) = rows
  exact attachCheckedSlice leftInput rightInput prefix053
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows rows
    21865 26679 509 468 22374 27147 (schedule.drop 54) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.checked)
    foldAt054

theorem foldAt052 :
    prefix052 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 52)
      (leftInput.drop 21359) (rightInput.drop 26273) = rows := by
  change prefix052 ++ mergeCollectedSlices replayPatternDescending
    ((506, 406) :: schedule.drop 53) (leftInput.drop 21359) (rightInput.drop 26273) = rows
  exact attachCheckedSlice leftInput rightInput prefix052
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows rows
    21359 26273 506 406 21865 26679 (schedule.drop 53) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.checked)
    foldAt053

theorem foldAt051 :
    prefix051 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 51)
      (leftInput.drop 20910) (rightInput.drop 25850) = rows := by
  change prefix051 ++ mergeCollectedSlices replayPatternDescending
    ((449, 423) :: schedule.drop 52) (leftInput.drop 20910) (rightInput.drop 25850) = rows
  exact attachCheckedSlice leftInput rightInput prefix051
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows rows
    20910 25850 449 423 21359 26273 (schedule.drop 52) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.checked)
    foldAt052

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps043To050 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt050 :
    prefix050 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 50)
      (leftInput.drop 20570) (rightInput.drop 25367) = rows := by
  change prefix050 ++ mergeCollectedSlices replayPatternDescending
    ((340, 483) :: schedule.drop 51) (leftInput.drop 20570) (rightInput.drop 25367) = rows
  exact attachCheckedSlice leftInput rightInput prefix050
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows rows
    20570 25367 340 483 20910 25850 (schedule.drop 51) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.checked)
    foldAt051

theorem foldAt049 :
    prefix049 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 49)
      (leftInput.drop 20123) (rightInput.drop 24860) = rows := by
  change prefix049 ++ mergeCollectedSlices replayPatternDescending
    ((447, 507) :: schedule.drop 50) (leftInput.drop 20123) (rightInput.drop 24860) = rows
  exact attachCheckedSlice leftInput rightInput prefix049
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows rows
    20123 24860 447 507 20570 25367 (schedule.drop 50) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.checked)
    foldAt050

theorem foldAt048 :
    prefix048 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 48)
      (leftInput.drop 19676) (rightInput.drop 24348) = rows := by
  change prefix048 ++ mergeCollectedSlices replayPatternDescending
    ((447, 512) :: schedule.drop 49) (leftInput.drop 19676) (rightInput.drop 24348) = rows
  exact attachCheckedSlice leftInput rightInput prefix048
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows rows
    19676 24348 447 512 20123 24860 (schedule.drop 49) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.checked)
    foldAt049

theorem foldAt047 :
    prefix047 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 47)
      (leftInput.drop 19231) (rightInput.drop 23839) = rows := by
  change prefix047 ++ mergeCollectedSlices replayPatternDescending
    ((445, 509) :: schedule.drop 48) (leftInput.drop 19231) (rightInput.drop 23839) = rows
  exact attachCheckedSlice leftInput rightInput prefix047
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows rows
    19231 23839 445 509 19676 24348 (schedule.drop 48) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.checked)
    foldAt048

theorem foldAt046 :
    prefix046 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 46)
      (leftInput.drop 18760) (rightInput.drop 23328) = rows := by
  change prefix046 ++ mergeCollectedSlices replayPatternDescending
    ((471, 511) :: schedule.drop 47) (leftInput.drop 18760) (rightInput.drop 23328) = rows
  exact attachCheckedSlice leftInput rightInput prefix046
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows rows
    18760 23328 471 511 19231 23839 (schedule.drop 47) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.checked)
    foldAt047

theorem foldAt045 :
    prefix045 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 45)
      (leftInput.drop 18320) (rightInput.drop 22832) = rows := by
  change prefix045 ++ mergeCollectedSlices replayPatternDescending
    ((440, 496) :: schedule.drop 46) (leftInput.drop 18320) (rightInput.drop 22832) = rows
  exact attachCheckedSlice leftInput rightInput prefix045
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows rows
    18320 22832 440 496 18760 23328 (schedule.drop 46) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.checked)
    foldAt046

theorem foldAt044 :
    prefix044 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 44)
      (leftInput.drop 17848) (rightInput.drop 22327) = rows := by
  change prefix044 ++ mergeCollectedSlices replayPatternDescending
    ((472, 505) :: schedule.drop 45) (leftInput.drop 17848) (rightInput.drop 22327) = rows
  exact attachCheckedSlice leftInput rightInput prefix044
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows rows
    17848 22327 472 505 18320 22832 (schedule.drop 45) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.checked)
    foldAt045

theorem foldAt043 :
    prefix043 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 43)
      (leftInput.drop 17356) (rightInput.drop 21825) = rows := by
  change prefix043 ++ mergeCollectedSlices replayPatternDescending
    ((492, 502) :: schedule.drop 44) (leftInput.drop 17356) (rightInput.drop 21825) = rows
  exact attachCheckedSlice leftInput rightInput prefix043
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows rows
    17356 21825 492 502 17848 22327 (schedule.drop 44) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.checked)
    foldAt044

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps035To042 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt042 :
    prefix042 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 42)
      (leftInput.drop 16852) (rightInput.drop 21320) = rows := by
  change prefix042 ++ mergeCollectedSlices replayPatternDescending
    ((504, 505) :: schedule.drop 43) (leftInput.drop 16852) (rightInput.drop 21320) = rows
  exact attachCheckedSlice leftInput rightInput prefix042
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows rows
    16852 21320 504 505 17356 21825 (schedule.drop 43) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.checked)
    foldAt043

theorem foldAt041 :
    prefix041 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 41)
      (leftInput.drop 16365) (rightInput.drop 20808) = rows := by
  change prefix041 ++ mergeCollectedSlices replayPatternDescending
    ((487, 512) :: schedule.drop 42) (leftInput.drop 16365) (rightInput.drop 20808) = rows
  exact attachCheckedSlice leftInput rightInput prefix041
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows rows
    16365 20808 487 512 16852 21320 (schedule.drop 42) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.checked)
    foldAt042

theorem foldAt040 :
    prefix040 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 40)
      (leftInput.drop 15870) (rightInput.drop 20296) = rows := by
  change prefix040 ++ mergeCollectedSlices replayPatternDescending
    ((495, 512) :: schedule.drop 41) (leftInput.drop 15870) (rightInput.drop 20296) = rows
  exact attachCheckedSlice leftInput rightInput prefix040
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows rows
    15870 20296 495 512 16365 20808 (schedule.drop 41) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.checked)
    foldAt041

theorem foldAt039 :
    prefix039 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 39)
      (leftInput.drop 15369) (rightInput.drop 19792) = rows := by
  change prefix039 ++ mergeCollectedSlices replayPatternDescending
    ((501, 504) :: schedule.drop 40) (leftInput.drop 15369) (rightInput.drop 19792) = rows
  exact attachCheckedSlice leftInput rightInput prefix039
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows rows
    15369 19792 501 504 15870 20296 (schedule.drop 40) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.checked)
    foldAt040

theorem foldAt038 :
    prefix038 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 38)
      (leftInput.drop 14861) (rightInput.drop 19282) = rows := by
  change prefix038 ++ mergeCollectedSlices replayPatternDescending
    ((508, 510) :: schedule.drop 39) (leftInput.drop 14861) (rightInput.drop 19282) = rows
  exact attachCheckedSlice leftInput rightInput prefix038
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows rows
    14861 19282 508 510 15369 19792 (schedule.drop 39) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.checked)
    foldAt039

theorem foldAt037 :
    prefix037 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 37)
      (leftInput.drop 14351) (rightInput.drop 18770) = rows := by
  change prefix037 ++ mergeCollectedSlices replayPatternDescending
    ((510, 512) :: schedule.drop 38) (leftInput.drop 14351) (rightInput.drop 18770) = rows
  exact attachCheckedSlice leftInput rightInput prefix037
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows rows
    14351 18770 510 512 14861 19282 (schedule.drop 38) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.checked)
    foldAt038

theorem foldAt036 :
    prefix036 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 36)
      (leftInput.drop 13839) (rightInput.drop 18258) = rows := by
  change prefix036 ++ mergeCollectedSlices replayPatternDescending
    ((512, 512) :: schedule.drop 37) (leftInput.drop 13839) (rightInput.drop 18258) = rows
  exact attachCheckedSlice leftInput rightInput prefix036
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows rows
    13839 18258 512 512 14351 18770 (schedule.drop 37) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.checked)
    foldAt037

theorem foldAt035 :
    prefix035 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 35)
      (leftInput.drop 13334) (rightInput.drop 17748) = rows := by
  change prefix035 ++ mergeCollectedSlices replayPatternDescending
    ((505, 510) :: schedule.drop 36) (leftInput.drop 13334) (rightInput.drop 17748) = rows
  exact attachCheckedSlice leftInput rightInput prefix035
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows rows
    13334 17748 505 510 13839 18258 (schedule.drop 36) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.checked)
    foldAt036

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps027To034 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt034 :
    prefix034 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 34)
      (leftInput.drop 12826) (rightInput.drop 17239) = rows := by
  change prefix034 ++ mergeCollectedSlices replayPatternDescending
    ((508, 509) :: schedule.drop 35) (leftInput.drop 12826) (rightInput.drop 17239) = rows
  exact attachCheckedSlice leftInput rightInput prefix034
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows rows
    12826 17239 508 509 13334 17748 (schedule.drop 35) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.checked)
    foldAt035

theorem foldAt033 :
    prefix033 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 33)
      (leftInput.drop 12387) (rightInput.drop 16731) = rows := by
  change prefix033 ++ mergeCollectedSlices replayPatternDescending
    ((439, 508) :: schedule.drop 34) (leftInput.drop 12387) (rightInput.drop 16731) = rows
  exact attachCheckedSlice leftInput rightInput prefix033
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows rows
    12387 16731 439 508 12826 17239 (schedule.drop 34) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.checked)
    foldAt034

theorem foldAt032 :
    prefix032 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 32)
      (leftInput.drop 11925) (rightInput.drop 16219) = rows := by
  change prefix032 ++ mergeCollectedSlices replayPatternDescending
    ((462, 512) :: schedule.drop 33) (leftInput.drop 11925) (rightInput.drop 16219) = rows
  exact attachCheckedSlice leftInput rightInput prefix032
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows rows
    11925 16219 462 512 12387 16731 (schedule.drop 33) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.checked)
    foldAt033

theorem foldAt031 :
    prefix031 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 31)
      (leftInput.drop 11427) (rightInput.drop 15707) = rows := by
  change prefix031 ++ mergeCollectedSlices replayPatternDescending
    ((498, 512) :: schedule.drop 32) (leftInput.drop 11427) (rightInput.drop 15707) = rows
  exact attachCheckedSlice leftInput rightInput prefix031
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows rows
    11427 15707 498 512 11925 16219 (schedule.drop 32) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.checked)
    foldAt032

theorem foldAt030 :
    prefix030 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 30)
      (leftInput.drop 10960) (rightInput.drop 15196) = rows := by
  change prefix030 ++ mergeCollectedSlices replayPatternDescending
    ((467, 511) :: schedule.drop 31) (leftInput.drop 10960) (rightInput.drop 15196) = rows
  exact attachCheckedSlice leftInput rightInput prefix030
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows rows
    10960 15196 467 511 11427 15707 (schedule.drop 31) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.checked)
    foldAt031

theorem foldAt029 :
    prefix029 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 29)
      (leftInput.drop 10457) (rightInput.drop 14684) = rows := by
  change prefix029 ++ mergeCollectedSlices replayPatternDescending
    ((503, 512) :: schedule.drop 30) (leftInput.drop 10457) (rightInput.drop 14684) = rows
  exact attachCheckedSlice leftInput rightInput prefix029
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows rows
    10457 14684 503 512 10960 15196 (schedule.drop 30) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.checked)
    foldAt030

theorem foldAt028 :
    prefix028 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 28)
      (leftInput.drop 9954) (rightInput.drop 14172) = rows := by
  change prefix028 ++ mergeCollectedSlices replayPatternDescending
    ((503, 512) :: schedule.drop 29) (leftInput.drop 9954) (rightInput.drop 14172) = rows
  exact attachCheckedSlice leftInput rightInput prefix028
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.rows rows
    9954 14172 503 512 10457 14684 (schedule.drop 29) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.checked)
    foldAt029

theorem foldAt027 :
    prefix027 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 27)
      (leftInput.drop 9448) (rightInput.drop 13660) = rows := by
  change prefix027 ++ mergeCollectedSlices replayPatternDescending
    ((506, 512) :: schedule.drop 28) (leftInput.drop 9448) (rightInput.drop 13660) = rows
  exact attachCheckedSlice leftInput rightInput prefix027
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.rows rows
    9448 13660 506 512 9954 14172 (schedule.drop 28) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.checked)
    foldAt028

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps019To026 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt026 :
    prefix026 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 26)
      (leftInput.drop 8942) (rightInput.drop 13148) = rows := by
  change prefix026 ++ mergeCollectedSlices replayPatternDescending
    ((506, 512) :: schedule.drop 27) (leftInput.drop 8942) (rightInput.drop 13148) = rows
  exact attachCheckedSlice leftInput rightInput prefix026
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.rows rows
    8942 13148 506 512 9448 13660 (schedule.drop 27) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.checked)
    foldAt027

theorem foldAt025 :
    prefix025 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 25)
      (leftInput.drop 8448) (rightInput.drop 12641) = rows := by
  change prefix025 ++ mergeCollectedSlices replayPatternDescending
    ((494, 507) :: schedule.drop 26) (leftInput.drop 8448) (rightInput.drop 12641) = rows
  exact attachCheckedSlice leftInput rightInput prefix025
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.rows rows
    8448 12641 494 507 8942 13148 (schedule.drop 26) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.checked)
    foldAt026

theorem foldAt024 :
    prefix024 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 24)
      (leftInput.drop 7946) (rightInput.drop 12129) = rows := by
  change prefix024 ++ mergeCollectedSlices replayPatternDescending
    ((502, 512) :: schedule.drop 25) (leftInput.drop 7946) (rightInput.drop 12129) = rows
  exact attachCheckedSlice leftInput rightInput prefix024
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.rows rows
    7946 12129 502 512 8448 12641 (schedule.drop 25) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.checked)
    foldAt025

theorem foldAt023 :
    prefix023 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 23)
      (leftInput.drop 7443) (rightInput.drop 11618) = rows := by
  change prefix023 ++ mergeCollectedSlices replayPatternDescending
    ((503, 511) :: schedule.drop 24) (leftInput.drop 7443) (rightInput.drop 11618) = rows
  exact attachCheckedSlice leftInput rightInput prefix023
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.rows rows
    7443 11618 503 511 7946 12129 (schedule.drop 24) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.checked)
    foldAt024

theorem foldAt022 :
    prefix022 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 22)
      (leftInput.drop 6940) (rightInput.drop 11106) = rows := by
  change prefix022 ++ mergeCollectedSlices replayPatternDescending
    ((503, 512) :: schedule.drop 23) (leftInput.drop 6940) (rightInput.drop 11106) = rows
  exact attachCheckedSlice leftInput rightInput prefix022
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.rows rows
    6940 11106 503 512 7443 11618 (schedule.drop 23) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.checked)
    foldAt023

theorem foldAt021 :
    prefix021 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 21)
      (leftInput.drop 6445) (rightInput.drop 10623) = rows := by
  change prefix021 ++ mergeCollectedSlices replayPatternDescending
    ((495, 483) :: schedule.drop 22) (leftInput.drop 6445) (rightInput.drop 10623) = rows
  exact attachCheckedSlice leftInput rightInput prefix021
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.rows rows
    6445 10623 495 483 6940 11106 (schedule.drop 22) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.checked)
    foldAt022

theorem foldAt020 :
    prefix020 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 20)
      (leftInput.drop 5933) (rightInput.drop 10111) = rows := by
  change prefix020 ++ mergeCollectedSlices replayPatternDescending
    ((512, 512) :: schedule.drop 21) (leftInput.drop 5933) (rightInput.drop 10111) = rows
  exact attachCheckedSlice leftInput rightInput prefix020
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.rows rows
    5933 10111 512 512 6445 10623 (schedule.drop 21) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.checked)
    foldAt021

theorem foldAt019 :
    prefix019 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 19)
      (leftInput.drop 5469) (rightInput.drop 9620) = rows := by
  change prefix019 ++ mergeCollectedSlices replayPatternDescending
    ((464, 491) :: schedule.drop 20) (leftInput.drop 5469) (rightInput.drop 9620) = rows
  exact attachCheckedSlice leftInput rightInput prefix019
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.rows rows
    5469 9620 464 491 5933 10111 (schedule.drop 20) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.checked)
    foldAt020

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps000To002 -/
section
/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps011To018 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt018 :
    prefix018 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 18)
      (leftInput.drop 5009) (rightInput.drop 9108) = rows := by
  change prefix018 ++ mergeCollectedSlices replayPatternDescending
    ((460, 512) :: schedule.drop 19) (leftInput.drop 5009) (rightInput.drop 9108) = rows
  exact attachCheckedSlice leftInput rightInput prefix018
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.rows rows
    5009 9108 460 512 5469 9620 (schedule.drop 19) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.checked)
    foldAt019

theorem foldAt017 :
    prefix017 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 17)
      (leftInput.drop 4511) (rightInput.drop 8596) = rows := by
  change prefix017 ++ mergeCollectedSlices replayPatternDescending
    ((498, 512) :: schedule.drop 18) (leftInput.drop 4511) (rightInput.drop 8596) = rows
  exact attachCheckedSlice leftInput rightInput prefix017
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.rows rows
    4511 8596 498 512 5009 9108 (schedule.drop 18) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.checked)
    foldAt018

theorem foldAt016 :
    prefix016 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 16)
      (leftInput.drop 4004) (rightInput.drop 8084) = rows := by
  change prefix016 ++ mergeCollectedSlices replayPatternDescending
    ((507, 512) :: schedule.drop 17) (leftInput.drop 4004) (rightInput.drop 8084) = rows
  exact attachCheckedSlice leftInput rightInput prefix016
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.rows rows
    4004 8084 507 512 4511 8596 (schedule.drop 17) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.checked)
    foldAt017

theorem foldAt015 :
    prefix015 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 15)
      (leftInput.drop 3500) (rightInput.drop 7572) = rows := by
  change prefix015 ++ mergeCollectedSlices replayPatternDescending
    ((504, 512) :: schedule.drop 16) (leftInput.drop 3500) (rightInput.drop 7572) = rows
  exact attachCheckedSlice leftInput rightInput prefix015
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.rows rows
    3500 7572 504 512 4004 8084 (schedule.drop 16) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.checked)
    foldAt016

theorem foldAt014 :
    prefix014 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 14)
      (leftInput.drop 2996) (rightInput.drop 7060) = rows := by
  change prefix014 ++ mergeCollectedSlices replayPatternDescending
    ((504, 512) :: schedule.drop 15) (leftInput.drop 2996) (rightInput.drop 7060) = rows
  exact attachCheckedSlice leftInput rightInput prefix014
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.rows rows
    2996 7060 504 512 3500 7572 (schedule.drop 15) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.checked)
    foldAt015

theorem foldAt013 :
    prefix013 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 13)
      (leftInput.drop 2490) (rightInput.drop 6549) = rows := by
  change prefix013 ++ mergeCollectedSlices replayPatternDescending
    ((506, 511) :: schedule.drop 14) (leftInput.drop 2490) (rightInput.drop 6549) = rows
  exact attachCheckedSlice leftInput rightInput prefix013
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.rows rows
    2490 6549 506 511 2996 7060 (schedule.drop 14) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.checked)
    foldAt014

theorem foldAt012 :
    prefix012 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 12)
      (leftInput.drop 1978) (rightInput.drop 6037) = rows := by
  change prefix012 ++ mergeCollectedSlices replayPatternDescending
    ((512, 512) :: schedule.drop 13) (leftInput.drop 1978) (rightInput.drop 6037) = rows
  exact attachCheckedSlice leftInput rightInput prefix012
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.rows rows
    1978 6037 512 512 2490 6549 (schedule.drop 13) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.checked)
    foldAt013

theorem foldAt011 :
    prefix011 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 11)
      (leftInput.drop 1466) (rightInput.drop 5526) = rows := by
  change prefix011 ++ mergeCollectedSlices replayPatternDescending
    ((512, 511) :: schedule.drop 12) (leftInput.drop 1466) (rightInput.drop 5526) = rows
  exact attachCheckedSlice leftInput rightInput prefix011
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.rows rows
    1466 5526 512 511 1978 6037 (schedule.drop 12) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.checked)
    foldAt012

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps003To010 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt010 :
    prefix010 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 10)
      (leftInput.drop 954) (rightInput.drop 5014) = rows := by
  change prefix010 ++ mergeCollectedSlices replayPatternDescending
    ((512, 512) :: schedule.drop 11) (leftInput.drop 954) (rightInput.drop 5014) = rows
  exact attachCheckedSlice leftInput rightInput prefix010
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.rows rows
    954 5014 512 512 1466 5526 (schedule.drop 11) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.checked)
    foldAt011

theorem foldAt009 :
    prefix009 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 9)
      (leftInput.drop 442) (rightInput.drop 4508) = rows := by
  change prefix009 ++ mergeCollectedSlices replayPatternDescending
    ((512, 506) :: schedule.drop 10) (leftInput.drop 442) (rightInput.drop 4508) = rows
  exact attachCheckedSlice leftInput rightInput prefix009
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.rows rows
    442 4508 512 506 954 5014 (schedule.drop 10) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.checked)
    foldAt010

theorem foldAt008 :
    prefix008 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 8)
      (leftInput.drop 0) (rightInput.drop 4096) = rows := by
  change prefix008 ++ mergeCollectedSlices replayPatternDescending
    ((442, 412) :: schedule.drop 9) (leftInput.drop 0) (rightInput.drop 4096) = rows
  exact attachCheckedSlice leftInput rightInput prefix008
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.rows rows
    0 4096 442 412 442 4508 (schedule.drop 9) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.checked)
    foldAt009

theorem foldAt007 :
    prefix007 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 7)
      (leftInput.drop 0) (rightInput.drop 3584) = rows := by
  change prefix007 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 8) (leftInput.drop 0) (rightInput.drop 3584) = rows
  exact attachCheckedSlice leftInput rightInput prefix007
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.rows rows
    0 3584 0 512 0 4096 (schedule.drop 8) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.checked)
    foldAt008

theorem foldAt006 :
    prefix006 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 6)
      (leftInput.drop 0) (rightInput.drop 3072) = rows := by
  change prefix006 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 7) (leftInput.drop 0) (rightInput.drop 3072) = rows
  exact attachCheckedSlice leftInput rightInput prefix006
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.rows rows
    0 3072 0 512 0 3584 (schedule.drop 7) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.checked)
    foldAt007

theorem foldAt005 :
    prefix005 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 5)
      (leftInput.drop 0) (rightInput.drop 2560) = rows := by
  change prefix005 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 6) (leftInput.drop 0) (rightInput.drop 2560) = rows
  exact attachCheckedSlice leftInput rightInput prefix005
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.rows rows
    0 2560 0 512 0 3072 (schedule.drop 6) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.checked)
    foldAt006

theorem foldAt004 :
    prefix004 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 4)
      (leftInput.drop 0) (rightInput.drop 2048) = rows := by
  change prefix004 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 5) (leftInput.drop 0) (rightInput.drop 2048) = rows
  exact attachCheckedSlice leftInput rightInput prefix004
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.rows rows
    0 2048 0 512 0 2560 (schedule.drop 5) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.checked)
    foldAt005

theorem foldAt003 :
    prefix003 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 3)
      (leftInput.drop 0) (rightInput.drop 1536) = rows := by
  change prefix003 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 4) (leftInput.drop 0) (rightInput.drop 1536) = rows
  exact attachCheckedSlice leftInput rightInput prefix003
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.rows rows
    0 1536 0 512 0 2048 (schedule.drop 4) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.checked)
    foldAt004

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060FoldSplitSteps000To002 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit


theorem foldAt002 :
    prefix002 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 2)
      (leftInput.drop 0) (rightInput.drop 1024) = rows := by
  change prefix002 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 3) (leftInput.drop 0) (rightInput.drop 1024) = rows
  exact attachCheckedSlice leftInput rightInput prefix002
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.rows rows
    0 1024 0 512 0 1536 (schedule.drop 3) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.checked)
    foldAt003

theorem foldAt001 :
    prefix001 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 1)
      (leftInput.drop 0) (rightInput.drop 512) = rows := by
  change prefix001 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 2) (leftInput.drop 0) (rightInput.drop 512) = rows
  exact attachCheckedSlice leftInput rightInput prefix001
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.rows rows
    0 512 0 512 0 1024 (schedule.drop 2) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.checked)
    foldAt002

theorem foldAt000 :
    prefix000 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 0)
      (leftInput.drop 0) (rightInput.drop 0) = rows := by
  change prefix000 ++ mergeCollectedSlices replayPatternDescending
    ((0, 512) :: schedule.drop 1) (leftInput.drop 0) (rightInput.drop 0) = rows
  exact attachCheckedSlice leftInput rightInput prefix000
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.rows rows
    0 0 0 512 0 512 (schedule.drop 1) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.checked)
    foldAt001

end EN.Certificate.ReplayResidualRows.Merge04Part0060.FoldSplit
end
end
end

/- EN.Certificate.ReplayResidualRows.Merge04Part0060 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0060



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0120.source ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121.source

-- Residual merge aggregate fold split format v6

private theorem attachFirstCheckedSlice (left right page result : ReplayTerms)
    (a b : ℕ) (rest : List (ℕ × ℕ))
    (head : mergeCollected replayPatternDescending (a + b) (left.take a) (right.take b) = page)
    (tail : page ++ mergeCollectedSlices replayPatternDescending rest
      (left.drop a) (right.drop b) = result) :
    mergeCollectedSlices replayPatternDescending ((a, b) :: rest) left right = result := by
  simpa only [DataOnlyMerge.mergeCollectedSlices, head] using tail

theorem rowsMatch : mergeCollectedSlices replayPatternDescending schedule
    EN.Certificate.ReplayResidualRows.Merge03Part0120.rows
    EN.Certificate.ReplayResidualRows.Merge03Part0121.rows = rows := by
  have hs : schedule = (0, 512) :: schedule.drop 1 := rfl
  exact (congrArg (fun tiles => mergeCollectedSlices replayPatternDescending tiles
    EN.Certificate.ReplayResidualRows.Merge03Part0120.rows
    EN.Certificate.ReplayResidualRows.Merge03Part0121.rows) hs).trans
    (attachFirstCheckedSlice EN.Certificate.ReplayResidualRows.Merge03Part0120.rows
      EN.Certificate.ReplayResidualRows.Merge03Part0121.rows
      EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.rows rows 0 512
      (schedule.drop 1) EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.checked
        FoldSplit.foldAt001)

theorem checked : ReplayCoefficientsEq source rows :=
  ReplayCoefficientsEq.trans (u := source) (v :=
    EN.Certificate.ReplayResidualRows.Merge03Part0120.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121.rows) (w := rows)
    (ReplayCoefficientsEq.append (u := EN.Certificate.ReplayResidualRows.Merge03Part0120.source)
      (u' := EN.Certificate.ReplayResidualRows.Merge03Part0120.rows)
      (v := EN.Certificate.ReplayResidualRows.Merge03Part0121.source) (v' :=
        EN.Certificate.ReplayResidualRows.Merge03Part0121.rows)
        EN.Certificate.ReplayResidualRows.Merge03Part0120.checked
        EN.Certificate.ReplayResidualRows.Merge03Part0121.checked)
    (replayCoefficientsEq_mergeSlices replayPatternDescending schedule
      EN.Certificate.ReplayResidualRows.Merge03Part0120.rows
      EN.Certificate.ReplayResidualRows.Merge03Part0121.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  ReplaySameKeys.trans (u := source) (v :=
    EN.Certificate.ReplayResidualRows.Merge03Part0120.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0121.rows) (w := rows)
    (ReplaySameKeys.append (u := EN.Certificate.ReplayResidualRows.Merge03Part0120.source) (u'
      := EN.Certificate.ReplayResidualRows.Merge03Part0120.rows)
      (v := EN.Certificate.ReplayResidualRows.Merge03Part0121.source) (v' :=
        EN.Certificate.ReplayResidualRows.Merge03Part0121.rows)
        EN.Certificate.ReplayResidualRows.Merge03Part0120.keysMatch
        EN.Certificate.ReplayResidualRows.Merge03Part0121.keysMatch)
    (replaySameKeys_mergeSlices replayPatternDescending schedule
      EN.Certificate.ReplayResidualRows.Merge03Part0120.rows
      EN.Certificate.ReplayResidualRows.Merge03Part0121.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge04Part0060
end
end
