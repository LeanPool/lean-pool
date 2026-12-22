/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0003Slice083
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice007



public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge09Part0001Slice071

public import LeanPool.ErdosNesetril.Certificate.ReplayDataCore
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataTable
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0003DataTable

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
open EN.Certificate.DataOnlyMerge (ReplayTerms)

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001


/-- The successive input slice sizes used by this coefficient collection stage. -/
noncomputable def schedule : List (Nat × Nat) := [(512, 512), (512, 512), (509, 512), (508,
    512), (472, 512), (431, 512), (450, 512), (394, 512), (422, 512), (439, 512), (475, 512),
    (480, 512), (422, 512), (453, 512), (412, 512), (455, 512), (423, 512), (447, 512), (371,
    512), (404, 512), (458, 512), (428, 512), (465, 512), (255, 512), (289, 512), (314, 512),
    (451, 512), (431, 512), (466, 512), (413, 512), (388, 512), (363, 512), (411, 512), (400,
    512), (426, 512), (361, 512), (382, 512), (374, 512), (353, 512), (411, 512), (445, 512),
    (354, 512), (415, 512), (420, 512), (317, 512), (321, 512), (311, 512), (357, 512), (269,
    512), (266, 512), (308, 512), (198, 512), (313, 512), (342, 512), (304, 512), (323, 512),
    (398, 512), (426, 512), (345, 512), (323, 512), (318, 512), (356, 512), (449, 512), (512,
    512), (512, 512), (481, 512), (289, 512), (360, 512), (423, 512), (277, 512), (229, 512),
    (359, 512), (374, 512), (426, 512), (467, 512), (231, 512), (298, 512), (395, 512), (381,
    512), (297, 512), (366, 512), (340, 512), (416, 512), (329, 512), (282, 512), (315, 512),
    (310, 512), (401, 512), (412, 512), (356, 512), (358, 512), (354, 512), (426, 494), (229,
    271)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice066.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice067.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice068.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice069.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice070.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice071.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice072.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice073.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice074.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice075.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice076.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice077.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice078.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice079.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice080.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice081.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice082.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice083.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice084.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice085.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice086.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice087.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice088.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice089.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice090.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice091.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice092.rows ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice093.rows

end EN.Certificate.ReplayResidualRows.Merge09Part0001

namespace EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit


/-- The left list of weighted patterns supplied to this merge step. -/
noncomputable def leftInput : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows
/-- The right list of weighted patterns supplied to this merge step. -/
noncomputable def rightInput : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows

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
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage000.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage001.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage002.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage003.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage004.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage005.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage006.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage007.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage008.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage009.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage010.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage069 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage070 :
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows.length = 73 := by
  decide +kernel

theorem leftLength : leftInput.length = 35913 := by
  change EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows.length = 35913
  unfold EN.Certificate.ReplayResidualRows.Merge08Part0002DataTable.rows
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
    (appendLength (appendLength (appendLength (appendLength (leftLengthPage000)
    leftLengthPage001) leftLengthPage002) leftLengthPage003) leftLengthPage004)
    leftLengthPage005) leftLengthPage006) leftLengthPage007) leftLengthPage008)
    leftLengthPage009) leftLengthPage010) leftLengthPage011) leftLengthPage012)
    leftLengthPage013) leftLengthPage014) leftLengthPage015) leftLengthPage016)
    leftLengthPage017) leftLengthPage018) leftLengthPage019) leftLengthPage020)
    leftLengthPage021) leftLengthPage022) leftLengthPage023) leftLengthPage024)
    leftLengthPage025) leftLengthPage026) leftLengthPage027) leftLengthPage028)
    leftLengthPage029) leftLengthPage030) leftLengthPage031) leftLengthPage032)
    leftLengthPage033) leftLengthPage034) leftLengthPage035) leftLengthPage036)
    leftLengthPage037) leftLengthPage038) leftLengthPage039) leftLengthPage040)
    leftLengthPage041) leftLengthPage042) leftLengthPage043) leftLengthPage044)
    leftLengthPage045) leftLengthPage046) leftLengthPage047) leftLengthPage048)
    leftLengthPage049) leftLengthPage050) leftLengthPage051) leftLengthPage052)
    leftLengthPage053) leftLengthPage054) leftLengthPage055) leftLengthPage056)
    leftLengthPage057) leftLengthPage058) leftLengthPage059) leftLengthPage060)
    leftLengthPage061) leftLengthPage062) leftLengthPage063) leftLengthPage064)
    leftLengthPage065) leftLengthPage066) leftLengthPage067) leftLengthPage068)
    leftLengthPage069) leftLengthPage070

theorem rightLengthPage000 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage000.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage001.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage002.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage003.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage004.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage005.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage006.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage007.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage008.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage009.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage010.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage011.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage012.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage013.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage014.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage015.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage016.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage017.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage018.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage019.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage020.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage021.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage022.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage023.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage024.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage025.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage026.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage027.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage028.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage029.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage030.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage031.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage032.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage033.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage034.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage035.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage036.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage037.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage038.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage039.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage040.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage041.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage042.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage043.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage044.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage045.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage046.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage047.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage048.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage049.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage050.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage051.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage052.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage053.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage054.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage055.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage056.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage057.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage058.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage059.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage060.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage061.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage062.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage063.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage064.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage065.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage066.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage067.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage068.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage069 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage069.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage070 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage070.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage071 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage071.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage072 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage072.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage073 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage073.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage074 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage074.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage075 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage075.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage076 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage076.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage077 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage077.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage078 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage078.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage079 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage079.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage080 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage080.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage081 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage081.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage082 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage082.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage083 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage083.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage084 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage084.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage085 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage085.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage086 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage086.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage087 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage087.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage088 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage088.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage089 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage089.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage090 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage090.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage091 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage091.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage092 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage092.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage093 :
    EN.Certificate.ReplayResidualRows.Merge08Part0003DataPage093.rows.length = 253 := by
  decide +kernel

theorem rightLength : rightInput.length = 47869 := by
  change EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows.length = 47869
  unfold EN.Certificate.ReplayResidualRows.Merge08Part0003DataTable.rows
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
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice000.rows
/-- The accumulated weighted patterns through prefix 002. -/
noncomputable def prefix002 : ReplayTerms := prefix001 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice001.rows
/-- The accumulated weighted patterns through prefix 003. -/
noncomputable def prefix003 : ReplayTerms := prefix002 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice002.rows
/-- The accumulated weighted patterns through prefix 004. -/
noncomputable def prefix004 : ReplayTerms := prefix003 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice003.rows
/-- The accumulated weighted patterns through prefix 005. -/
noncomputable def prefix005 : ReplayTerms := prefix004 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice004.rows
/-- The accumulated weighted patterns through prefix 006. -/
noncomputable def prefix006 : ReplayTerms := prefix005 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice005.rows
/-- The accumulated weighted patterns through prefix 007. -/
noncomputable def prefix007 : ReplayTerms := prefix006 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice006.rows
/-- The accumulated weighted patterns through prefix 008. -/
noncomputable def prefix008 : ReplayTerms := prefix007 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice007.rows
/-- The accumulated weighted patterns through prefix 009. -/
noncomputable def prefix009 : ReplayTerms := prefix008 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice008.rows
/-- The accumulated weighted patterns through prefix 010. -/
noncomputable def prefix010 : ReplayTerms := prefix009 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice009.rows
/-- The accumulated weighted patterns through prefix 011. -/
noncomputable def prefix011 : ReplayTerms := prefix010 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice010.rows
/-- The accumulated weighted patterns through prefix 012. -/
noncomputable def prefix012 : ReplayTerms := prefix011 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice011.rows
/-- The accumulated weighted patterns through prefix 013. -/
noncomputable def prefix013 : ReplayTerms := prefix012 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice012.rows
/-- The accumulated weighted patterns through prefix 014. -/
noncomputable def prefix014 : ReplayTerms := prefix013 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice013.rows
/-- The accumulated weighted patterns through prefix 015. -/
noncomputable def prefix015 : ReplayTerms := prefix014 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice014.rows
/-- The accumulated weighted patterns through prefix 016. -/
noncomputable def prefix016 : ReplayTerms := prefix015 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice015.rows
/-- The accumulated weighted patterns through prefix 017. -/
noncomputable def prefix017 : ReplayTerms := prefix016 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice016.rows
/-- The accumulated weighted patterns through prefix 018. -/
noncomputable def prefix018 : ReplayTerms := prefix017 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice017.rows
/-- The accumulated weighted patterns through prefix 019. -/
noncomputable def prefix019 : ReplayTerms := prefix018 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice018.rows
/-- The accumulated weighted patterns through prefix 020. -/
noncomputable def prefix020 : ReplayTerms := prefix019 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice019.rows
/-- The accumulated weighted patterns through prefix 021. -/
noncomputable def prefix021 : ReplayTerms := prefix020 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice020.rows
/-- The accumulated weighted patterns through prefix 022. -/
noncomputable def prefix022 : ReplayTerms := prefix021 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice021.rows
/-- The accumulated weighted patterns through prefix 023. -/
noncomputable def prefix023 : ReplayTerms := prefix022 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice022.rows
/-- The accumulated weighted patterns through prefix 024. -/
noncomputable def prefix024 : ReplayTerms := prefix023 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice023.rows
/-- The accumulated weighted patterns through prefix 025. -/
noncomputable def prefix025 : ReplayTerms := prefix024 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice024.rows
/-- The accumulated weighted patterns through prefix 026. -/
noncomputable def prefix026 : ReplayTerms := prefix025 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice025.rows
/-- The accumulated weighted patterns through prefix 027. -/
noncomputable def prefix027 : ReplayTerms := prefix026 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice026.rows
/-- The accumulated weighted patterns through prefix 028. -/
noncomputable def prefix028 : ReplayTerms := prefix027 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice027.rows
/-- The accumulated weighted patterns through prefix 029. -/
noncomputable def prefix029 : ReplayTerms := prefix028 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice028.rows
/-- The accumulated weighted patterns through prefix 030. -/
noncomputable def prefix030 : ReplayTerms := prefix029 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice029.rows
/-- The accumulated weighted patterns through prefix 031. -/
noncomputable def prefix031 : ReplayTerms := prefix030 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice030.rows
/-- The accumulated weighted patterns through prefix 032. -/
noncomputable def prefix032 : ReplayTerms := prefix031 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice031.rows
/-- The accumulated weighted patterns through prefix 033. -/
noncomputable def prefix033 : ReplayTerms := prefix032 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice032.rows
/-- The accumulated weighted patterns through prefix 034. -/
noncomputable def prefix034 : ReplayTerms := prefix033 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice033.rows
/-- The accumulated weighted patterns through prefix 035. -/
noncomputable def prefix035 : ReplayTerms := prefix034 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice034.rows
/-- The accumulated weighted patterns through prefix 036. -/
noncomputable def prefix036 : ReplayTerms := prefix035 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice035.rows
/-- The accumulated weighted patterns through prefix 037. -/
noncomputable def prefix037 : ReplayTerms := prefix036 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice036.rows
/-- The accumulated weighted patterns through prefix 038. -/
noncomputable def prefix038 : ReplayTerms := prefix037 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice037.rows
/-- The accumulated weighted patterns through prefix 039. -/
noncomputable def prefix039 : ReplayTerms := prefix038 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice038.rows
/-- The accumulated weighted patterns through prefix 040. -/
noncomputable def prefix040 : ReplayTerms := prefix039 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice039.rows
/-- The accumulated weighted patterns through prefix 041. -/
noncomputable def prefix041 : ReplayTerms := prefix040 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice040.rows
/-- The accumulated weighted patterns through prefix 042. -/
noncomputable def prefix042 : ReplayTerms := prefix041 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice041.rows
/-- The accumulated weighted patterns through prefix 043. -/
noncomputable def prefix043 : ReplayTerms := prefix042 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice042.rows
/-- The accumulated weighted patterns through prefix 044. -/
noncomputable def prefix044 : ReplayTerms := prefix043 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice043.rows
/-- The accumulated weighted patterns through prefix 045. -/
noncomputable def prefix045 : ReplayTerms := prefix044 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice044.rows
/-- The accumulated weighted patterns through prefix 046. -/
noncomputable def prefix046 : ReplayTerms := prefix045 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice045.rows
/-- The accumulated weighted patterns through prefix 047. -/
noncomputable def prefix047 : ReplayTerms := prefix046 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice046.rows
/-- The accumulated weighted patterns through prefix 048. -/
noncomputable def prefix048 : ReplayTerms := prefix047 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice047.rows
/-- The accumulated weighted patterns through prefix 049. -/
noncomputable def prefix049 : ReplayTerms := prefix048 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice048.rows
/-- The accumulated weighted patterns through prefix 050. -/
noncomputable def prefix050 : ReplayTerms := prefix049 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice049.rows
/-- The accumulated weighted patterns through prefix 051. -/
noncomputable def prefix051 : ReplayTerms := prefix050 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice050.rows
/-- The accumulated weighted patterns through prefix 052. -/
noncomputable def prefix052 : ReplayTerms := prefix051 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice051.rows
/-- The accumulated weighted patterns through prefix 053. -/
noncomputable def prefix053 : ReplayTerms := prefix052 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice052.rows
/-- The accumulated weighted patterns through prefix 054. -/
noncomputable def prefix054 : ReplayTerms := prefix053 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice053.rows
/-- The accumulated weighted patterns through prefix 055. -/
noncomputable def prefix055 : ReplayTerms := prefix054 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice054.rows
/-- The accumulated weighted patterns through prefix 056. -/
noncomputable def prefix056 : ReplayTerms := prefix055 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice055.rows
/-- The accumulated weighted patterns through prefix 057. -/
noncomputable def prefix057 : ReplayTerms := prefix056 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice056.rows
/-- The accumulated weighted patterns through prefix 058. -/
noncomputable def prefix058 : ReplayTerms := prefix057 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice057.rows
/-- The accumulated weighted patterns through prefix 059. -/
noncomputable def prefix059 : ReplayTerms := prefix058 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice058.rows
/-- The accumulated weighted patterns through prefix 060. -/
noncomputable def prefix060 : ReplayTerms := prefix059 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice059.rows
/-- The accumulated weighted patterns through prefix 061. -/
noncomputable def prefix061 : ReplayTerms := prefix060 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice060.rows
/-- The accumulated weighted patterns through prefix 062. -/
noncomputable def prefix062 : ReplayTerms := prefix061 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice061.rows
/-- The accumulated weighted patterns through prefix 063. -/
noncomputable def prefix063 : ReplayTerms := prefix062 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice062.rows
/-- The accumulated weighted patterns through prefix 064. -/
noncomputable def prefix064 : ReplayTerms := prefix063 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice063.rows
/-- The accumulated weighted patterns through prefix 065. -/
noncomputable def prefix065 : ReplayTerms := prefix064 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice064.rows
/-- The accumulated weighted patterns through prefix 066. -/
noncomputable def prefix066 : ReplayTerms := prefix065 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice065.rows
/-- The accumulated weighted patterns through prefix 067. -/
noncomputable def prefix067 : ReplayTerms := prefix066 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice066.rows
/-- The accumulated weighted patterns through prefix 068. -/
noncomputable def prefix068 : ReplayTerms := prefix067 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice067.rows
/-- The accumulated weighted patterns through prefix 069. -/
noncomputable def prefix069 : ReplayTerms := prefix068 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice068.rows
/-- The accumulated weighted patterns through prefix 070. -/
noncomputable def prefix070 : ReplayTerms := prefix069 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice069.rows
/-- The accumulated weighted patterns through prefix 071. -/
noncomputable def prefix071 : ReplayTerms := prefix070 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice070.rows
/-- The accumulated weighted patterns through prefix 072. -/
noncomputable def prefix072 : ReplayTerms := prefix071 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice071.rows
/-- The accumulated weighted patterns through prefix 073. -/
noncomputable def prefix073 : ReplayTerms := prefix072 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice072.rows
/-- The accumulated weighted patterns through prefix 074. -/
noncomputable def prefix074 : ReplayTerms := prefix073 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice073.rows
/-- The accumulated weighted patterns through prefix 075. -/
noncomputable def prefix075 : ReplayTerms := prefix074 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice074.rows
/-- The accumulated weighted patterns through prefix 076. -/
noncomputable def prefix076 : ReplayTerms := prefix075 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice075.rows
/-- The accumulated weighted patterns through prefix 077. -/
noncomputable def prefix077 : ReplayTerms := prefix076 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice076.rows
/-- The accumulated weighted patterns through prefix 078. -/
noncomputable def prefix078 : ReplayTerms := prefix077 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice077.rows
/-- The accumulated weighted patterns through prefix 079. -/
noncomputable def prefix079 : ReplayTerms := prefix078 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice078.rows
/-- The accumulated weighted patterns through prefix 080. -/
noncomputable def prefix080 : ReplayTerms := prefix079 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice079.rows
/-- The accumulated weighted patterns through prefix 081. -/
noncomputable def prefix081 : ReplayTerms := prefix080 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice080.rows
/-- The accumulated weighted patterns through prefix 082. -/
noncomputable def prefix082 : ReplayTerms := prefix081 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice081.rows
/-- The accumulated weighted patterns through prefix 083. -/
noncomputable def prefix083 : ReplayTerms := prefix082 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice082.rows
/-- The accumulated weighted patterns through prefix 084. -/
noncomputable def prefix084 : ReplayTerms := prefix083 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice083.rows
/-- The accumulated weighted patterns through prefix 085. -/
noncomputable def prefix085 : ReplayTerms := prefix084 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice084.rows
/-- The accumulated weighted patterns through prefix 086. -/
noncomputable def prefix086 : ReplayTerms := prefix085 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice085.rows
/-- The accumulated weighted patterns through prefix 087. -/
noncomputable def prefix087 : ReplayTerms := prefix086 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice086.rows
/-- The accumulated weighted patterns through prefix 088. -/
noncomputable def prefix088 : ReplayTerms := prefix087 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice087.rows
/-- The accumulated weighted patterns through prefix 089. -/
noncomputable def prefix089 : ReplayTerms := prefix088 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice088.rows
/-- The accumulated weighted patterns through prefix 090. -/
noncomputable def prefix090 : ReplayTerms := prefix089 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice089.rows
/-- The accumulated weighted patterns through prefix 091. -/
noncomputable def prefix091 : ReplayTerms := prefix090 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice090.rows
/-- The accumulated weighted patterns through prefix 092. -/
noncomputable def prefix092 : ReplayTerms := prefix091 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice091.rows
/-- The accumulated weighted patterns through prefix 093. -/
noncomputable def prefix093 : ReplayTerms := prefix092 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice092.rows
/-- The accumulated weighted patterns through prefix 094. -/
noncomputable def prefix094 : ReplayTerms := prefix093 ++
    EN.Certificate.ReplayResidualRows.Merge09Part0001Slice093.rows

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
      (leftInput.drop 35913) (rightInput.drop 47869) = rows := by
  have endSchedule : schedule.drop 94 = [] := by decide +kernel
  have leftEnd : leftInput.drop 35913 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq leftLength)
  have rightEnd : rightInput.drop 47869 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq rightLength)
  have suffixEnd : EN.Certificate.DataOnlyMerge.mergeCollectedSlices
    EN.Certificate.DataOnlyMerge.replayPatternDescending (schedule.drop 94)
      (leftInput.drop 35913) (rightInput.drop 47869) = [] := by
    simp only [endSchedule, leftEnd, rightEnd,
      EN.Certificate.DataOnlyMerge.mergeCollectedSlices, List.nil_append]
  exact (congrArg (fun suffix => prefix094 ++ suffix) suffixEnd).trans
    ((List.append_nil prefix094).trans prefixRows)

end EN.Certificate.ReplayResidualRows.Merge09Part0001.FoldSplit
end
