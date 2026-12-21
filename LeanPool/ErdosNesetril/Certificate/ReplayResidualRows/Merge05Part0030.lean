/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge05Part0030Slice000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge05Part0030Slice026
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge05Part0030Slice058

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitBase -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030


/-- The successive input slice sizes used by this coefficient collection stage. -/
noncomputable def schedule : List (ℕ × ℕ) := [(428, 512), (506, 497), (512, 496), (511, 500),
    (512, 441), (511, 336), (511, 458), (512, 400), (512, 444), (512, 456), (512, 447), (512,
    347), (512, 374), (512, 250), (512, 450), (512, 490), (512, 406), (512, 254), (512, 276),
    (512, 414), (512, 234), (511, 353), (512, 284), (512, 293), (512, 325), (512, 199), (512,
    445), (512, 297), (512, 102), (512, 185), (512, 82), (512, 363), (512, 306), (512, 275),
    (512, 224), (512, 223), (512, 214), (512, 164), (512, 102), (512, 0), (512, 266), (512,
    257), (512, 108), (512, 96), (512, 57), (512, 67), (512, 205), (512, 171), (512, 236), (512,
    167), (512, 37), (512, 264), (512, 234), (512, 86), (512, 187), (512, 85), (512, 69), (512,
    53), (511, 104), (512, 55), (512, 31), (503, 41), (464, 506), (511, 501), (510, 176), (512,
    454), (512, 287), (512, 158), (512, 0), (512, 321), (512, 399), (512, 176), (512, 52), (512,
    0), (512, 216), (512, 188), (511, 73), (512, 61), (512, 0), (512, 164), (512, 0), (512, 0),
    (512, 0), (512, 0), (507, 57), (483, 456), (512, 0), (512, 0), (512, 0), (512, 0), (512, 0),
    (19, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice066.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice067.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice068.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice069.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice070.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice071.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice072.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice073.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice074.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice075.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice076.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice077.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice078.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice080.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice081.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice082.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice083.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice084.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice085.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice086.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice087.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice088.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice090.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice091.rows

end EN.Certificate.ReplayResidualRows.Merge05Part0030

namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


/-- The left list of weighted patterns supplied to this merge step. -/
noncomputable def leftInput : ReplayTerms := EN.Certificate.ReplayResidualRows.Merge04Part0060.rows
/-- The right list of weighted patterns supplied to this merge step. -/
noncomputable def rightInput : ReplayTerms := EN.Certificate.ReplayResidualRows.Merge01Part0488.rows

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
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice000.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice001.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice002.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice003.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice004.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice005.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice006.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice007.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice008.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice009.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice010.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice011.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice012.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice013.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice014.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice015.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice016.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice017.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice018.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice019.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice020.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice021.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice022.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice023.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice024.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice025.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice026.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice027.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice028.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice029.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice030.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice031.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice032.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice033.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice034.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice035.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice036.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice037.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice038.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice039.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage040 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice040.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage041 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice041.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage042 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice042.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage043 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice043.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage044 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice044.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage045 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice045.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage046 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice046.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage047 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice047.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage048 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice048.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage049 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice049.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage050 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice050.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage051 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice051.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage052 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice052.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage053 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice053.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage054 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice054.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage055 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice055.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage056 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice056.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage057 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice057.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage058 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice058.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage059 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice059.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage060 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice060.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage061 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice061.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage062 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice062.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage063 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice063.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage064 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice064.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage065 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice065.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage066 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice066.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage067 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice067.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage068 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice068.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage069 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice069.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage070 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice070.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage071 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice071.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage072 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice072.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage073 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice073.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage074 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice074.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage075 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice075.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage076 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice076.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage077 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice077.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage078 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice078.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage079 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice079.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage080 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice080.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage081 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice081.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage082 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice082.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage083 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice083.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage084 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice084.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage085 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice085.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage086 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice086.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage087 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice087.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage088 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice088.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage089 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice089.rows.length = 512 := by
  decide +kernel

theorem leftLengthPage090 :
    EN.Certificate.ReplayResidualRows.Merge04Part0060Slice090.rows.length = 341 := by
  decide +kernel

theorem leftLength : leftInput.length = 46421 := by
  change EN.Certificate.ReplayResidualRows.Merge04Part0060.rows.length = 46421
  unfold EN.Certificate.ReplayResidualRows.Merge04Part0060.rows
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
    (leftLengthPage000) leftLengthPage001) leftLengthPage002) leftLengthPage003)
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
    leftLengthPage072) leftLengthPage073) leftLengthPage074) leftLengthPage075)
    leftLengthPage076) leftLengthPage077) leftLengthPage078) leftLengthPage079)
    leftLengthPage080) leftLengthPage081) leftLengthPage082) leftLengthPage083)
    leftLengthPage084) leftLengthPage085) leftLengthPage086) leftLengthPage087)
    leftLengthPage088) leftLengthPage089) leftLengthPage090

theorem rightLengthPage000 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice000.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage001 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice001.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage002 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice002.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage003 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice003.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage004 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice004.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage005 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice005.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage006 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice006.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage007 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice007.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage008 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice008.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage009 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice009.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage010 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice010.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage011 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice011.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage012 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice012.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage013 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice013.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage014 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice014.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage015 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice015.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage016 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice016.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage017 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice017.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage018 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice018.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage019 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice019.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage020 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice020.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage021 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice021.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage022 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice022.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage023 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice023.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage024 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice024.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage025 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice025.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage026 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice026.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage027 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice027.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage028 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice028.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage029 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice029.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage030 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice030.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage031 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice031.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage032 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice032.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage033 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice033.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage034 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice034.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage035 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice035.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage036 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice036.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage037 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice037.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage038 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice038.rows.length = 512 := by
  decide +kernel

theorem rightLengthPage039 :
    EN.Certificate.ReplayResidualRows.Merge01Part0488Slice039.rows.length = 71 := by
  decide +kernel

theorem rightLength : rightInput.length = 20039 := by
  change EN.Certificate.ReplayResidualRows.Merge01Part0488.rows.length = 20039
  unfold EN.Certificate.ReplayResidualRows.Merge01Part0488.rows
  exact appendLength (appendLength (appendLength (appendLength (appendLength (appendLength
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
    rightLengthPage038) rightLengthPage039

/-- The accumulated weighted patterns through prefix 000. -/
noncomputable def prefix000 : ReplayTerms := []
/-- The accumulated weighted patterns through prefix 001. -/
noncomputable def prefix001 : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice000.rows
/-- The accumulated weighted patterns through prefix 002. -/
noncomputable def prefix002 : ReplayTerms := prefix001 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice001.rows
/-- The accumulated weighted patterns through prefix 003. -/
noncomputable def prefix003 : ReplayTerms := prefix002 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice002.rows
/-- The accumulated weighted patterns through prefix 004. -/
noncomputable def prefix004 : ReplayTerms := prefix003 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice003.rows
/-- The accumulated weighted patterns through prefix 005. -/
noncomputable def prefix005 : ReplayTerms := prefix004 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice004.rows
/-- The accumulated weighted patterns through prefix 006. -/
noncomputable def prefix006 : ReplayTerms := prefix005 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice005.rows
/-- The accumulated weighted patterns through prefix 007. -/
noncomputable def prefix007 : ReplayTerms := prefix006 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice006.rows
/-- The accumulated weighted patterns through prefix 008. -/
noncomputable def prefix008 : ReplayTerms := prefix007 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice007.rows
/-- The accumulated weighted patterns through prefix 009. -/
noncomputable def prefix009 : ReplayTerms := prefix008 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice008.rows
/-- The accumulated weighted patterns through prefix 010. -/
noncomputable def prefix010 : ReplayTerms := prefix009 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice009.rows
/-- The accumulated weighted patterns through prefix 011. -/
noncomputable def prefix011 : ReplayTerms := prefix010 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice010.rows
/-- The accumulated weighted patterns through prefix 012. -/
noncomputable def prefix012 : ReplayTerms := prefix011 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice011.rows
/-- The accumulated weighted patterns through prefix 013. -/
noncomputable def prefix013 : ReplayTerms := prefix012 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice012.rows
/-- The accumulated weighted patterns through prefix 014. -/
noncomputable def prefix014 : ReplayTerms := prefix013 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice013.rows
/-- The accumulated weighted patterns through prefix 015. -/
noncomputable def prefix015 : ReplayTerms := prefix014 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice014.rows
/-- The accumulated weighted patterns through prefix 016. -/
noncomputable def prefix016 : ReplayTerms := prefix015 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice015.rows
/-- The accumulated weighted patterns through prefix 017. -/
noncomputable def prefix017 : ReplayTerms := prefix016 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice016.rows
/-- The accumulated weighted patterns through prefix 018. -/
noncomputable def prefix018 : ReplayTerms := prefix017 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice017.rows
/-- The accumulated weighted patterns through prefix 019. -/
noncomputable def prefix019 : ReplayTerms := prefix018 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice018.rows
/-- The accumulated weighted patterns through prefix 020. -/
noncomputable def prefix020 : ReplayTerms := prefix019 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice019.rows
/-- The accumulated weighted patterns through prefix 021. -/
noncomputable def prefix021 : ReplayTerms := prefix020 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice020.rows
/-- The accumulated weighted patterns through prefix 022. -/
noncomputable def prefix022 : ReplayTerms := prefix021 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice021.rows
/-- The accumulated weighted patterns through prefix 023. -/
noncomputable def prefix023 : ReplayTerms := prefix022 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice022.rows
/-- The accumulated weighted patterns through prefix 024. -/
noncomputable def prefix024 : ReplayTerms := prefix023 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice023.rows
/-- The accumulated weighted patterns through prefix 025. -/
noncomputable def prefix025 : ReplayTerms := prefix024 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice024.rows
/-- The accumulated weighted patterns through prefix 026. -/
noncomputable def prefix026 : ReplayTerms := prefix025 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice025.rows
/-- The accumulated weighted patterns through prefix 027. -/
noncomputable def prefix027 : ReplayTerms := prefix026 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice026.rows
/-- The accumulated weighted patterns through prefix 028. -/
noncomputable def prefix028 : ReplayTerms := prefix027 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice027.rows
/-- The accumulated weighted patterns through prefix 029. -/
noncomputable def prefix029 : ReplayTerms := prefix028 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice028.rows
/-- The accumulated weighted patterns through prefix 030. -/
noncomputable def prefix030 : ReplayTerms := prefix029 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice029.rows
/-- The accumulated weighted patterns through prefix 031. -/
noncomputable def prefix031 : ReplayTerms := prefix030 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice030.rows
/-- The accumulated weighted patterns through prefix 032. -/
noncomputable def prefix032 : ReplayTerms := prefix031 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice031.rows
/-- The accumulated weighted patterns through prefix 033. -/
noncomputable def prefix033 : ReplayTerms := prefix032 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice032.rows
/-- The accumulated weighted patterns through prefix 034. -/
noncomputable def prefix034 : ReplayTerms := prefix033 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice033.rows
/-- The accumulated weighted patterns through prefix 035. -/
noncomputable def prefix035 : ReplayTerms := prefix034 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice034.rows
/-- The accumulated weighted patterns through prefix 036. -/
noncomputable def prefix036 : ReplayTerms := prefix035 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice035.rows
/-- The accumulated weighted patterns through prefix 037. -/
noncomputable def prefix037 : ReplayTerms := prefix036 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice036.rows
/-- The accumulated weighted patterns through prefix 038. -/
noncomputable def prefix038 : ReplayTerms := prefix037 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice037.rows
/-- The accumulated weighted patterns through prefix 039. -/
noncomputable def prefix039 : ReplayTerms := prefix038 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice038.rows
/-- The accumulated weighted patterns through prefix 040. -/
noncomputable def prefix040 : ReplayTerms := prefix039 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice039.rows
/-- The accumulated weighted patterns through prefix 041. -/
noncomputable def prefix041 : ReplayTerms := prefix040 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice040.rows
/-- The accumulated weighted patterns through prefix 042. -/
noncomputable def prefix042 : ReplayTerms := prefix041 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice041.rows
/-- The accumulated weighted patterns through prefix 043. -/
noncomputable def prefix043 : ReplayTerms := prefix042 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice042.rows
/-- The accumulated weighted patterns through prefix 044. -/
noncomputable def prefix044 : ReplayTerms := prefix043 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice043.rows
/-- The accumulated weighted patterns through prefix 045. -/
noncomputable def prefix045 : ReplayTerms := prefix044 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice044.rows
/-- The accumulated weighted patterns through prefix 046. -/
noncomputable def prefix046 : ReplayTerms := prefix045 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice045.rows
/-- The accumulated weighted patterns through prefix 047. -/
noncomputable def prefix047 : ReplayTerms := prefix046 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice046.rows
/-- The accumulated weighted patterns through prefix 048. -/
noncomputable def prefix048 : ReplayTerms := prefix047 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice047.rows
/-- The accumulated weighted patterns through prefix 049. -/
noncomputable def prefix049 : ReplayTerms := prefix048 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice048.rows
/-- The accumulated weighted patterns through prefix 050. -/
noncomputable def prefix050 : ReplayTerms := prefix049 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice049.rows
/-- The accumulated weighted patterns through prefix 051. -/
noncomputable def prefix051 : ReplayTerms := prefix050 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice050.rows
/-- The accumulated weighted patterns through prefix 052. -/
noncomputable def prefix052 : ReplayTerms := prefix051 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice051.rows
/-- The accumulated weighted patterns through prefix 053. -/
noncomputable def prefix053 : ReplayTerms := prefix052 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice052.rows
/-- The accumulated weighted patterns through prefix 054. -/
noncomputable def prefix054 : ReplayTerms := prefix053 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice053.rows
/-- The accumulated weighted patterns through prefix 055. -/
noncomputable def prefix055 : ReplayTerms := prefix054 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice054.rows
/-- The accumulated weighted patterns through prefix 056. -/
noncomputable def prefix056 : ReplayTerms := prefix055 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice055.rows
/-- The accumulated weighted patterns through prefix 057. -/
noncomputable def prefix057 : ReplayTerms := prefix056 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice056.rows
/-- The accumulated weighted patterns through prefix 058. -/
noncomputable def prefix058 : ReplayTerms := prefix057 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice057.rows
/-- The accumulated weighted patterns through prefix 059. -/
noncomputable def prefix059 : ReplayTerms := prefix058 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice058.rows
/-- The accumulated weighted patterns through prefix 060. -/
noncomputable def prefix060 : ReplayTerms := prefix059 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice059.rows
/-- The accumulated weighted patterns through prefix 061. -/
noncomputable def prefix061 : ReplayTerms := prefix060 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice060.rows
/-- The accumulated weighted patterns through prefix 062. -/
noncomputable def prefix062 : ReplayTerms := prefix061 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice061.rows
/-- The accumulated weighted patterns through prefix 063. -/
noncomputable def prefix063 : ReplayTerms := prefix062 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice062.rows
/-- The accumulated weighted patterns through prefix 064. -/
noncomputable def prefix064 : ReplayTerms := prefix063 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice063.rows
/-- The accumulated weighted patterns through prefix 065. -/
noncomputable def prefix065 : ReplayTerms := prefix064 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice064.rows
/-- The accumulated weighted patterns through prefix 066. -/
noncomputable def prefix066 : ReplayTerms := prefix065 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice065.rows
/-- The accumulated weighted patterns through prefix 067. -/
noncomputable def prefix067 : ReplayTerms := prefix066 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice066.rows
/-- The accumulated weighted patterns through prefix 068. -/
noncomputable def prefix068 : ReplayTerms := prefix067 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice067.rows
/-- The accumulated weighted patterns through prefix 069. -/
noncomputable def prefix069 : ReplayTerms := prefix068 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice068.rows
/-- The accumulated weighted patterns through prefix 070. -/
noncomputable def prefix070 : ReplayTerms := prefix069 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice069.rows
/-- The accumulated weighted patterns through prefix 071. -/
noncomputable def prefix071 : ReplayTerms := prefix070 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice070.rows
/-- The accumulated weighted patterns through prefix 072. -/
noncomputable def prefix072 : ReplayTerms := prefix071 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice071.rows
/-- The accumulated weighted patterns through prefix 073. -/
noncomputable def prefix073 : ReplayTerms := prefix072 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice072.rows
/-- The accumulated weighted patterns through prefix 074. -/
noncomputable def prefix074 : ReplayTerms := prefix073 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice073.rows
/-- The accumulated weighted patterns through prefix 075. -/
noncomputable def prefix075 : ReplayTerms := prefix074 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice074.rows
/-- The accumulated weighted patterns through prefix 076. -/
noncomputable def prefix076 : ReplayTerms := prefix075 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice075.rows
/-- The accumulated weighted patterns through prefix 077. -/
noncomputable def prefix077 : ReplayTerms := prefix076 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice076.rows
/-- The accumulated weighted patterns through prefix 078. -/
noncomputable def prefix078 : ReplayTerms := prefix077 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice077.rows
/-- The accumulated weighted patterns through prefix 079. -/
noncomputable def prefix079 : ReplayTerms := prefix078 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice078.rows
/-- The accumulated weighted patterns through prefix 080. -/
noncomputable def prefix080 : ReplayTerms := prefix079 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079.rows
/-- The accumulated weighted patterns through prefix 081. -/
noncomputable def prefix081 : ReplayTerms := prefix080 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice080.rows
/-- The accumulated weighted patterns through prefix 082. -/
noncomputable def prefix082 : ReplayTerms := prefix081 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice081.rows
/-- The accumulated weighted patterns through prefix 083. -/
noncomputable def prefix083 : ReplayTerms := prefix082 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice082.rows
/-- The accumulated weighted patterns through prefix 084. -/
noncomputable def prefix084 : ReplayTerms := prefix083 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice083.rows
/-- The accumulated weighted patterns through prefix 085. -/
noncomputable def prefix085 : ReplayTerms := prefix084 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice084.rows
/-- The accumulated weighted patterns through prefix 086. -/
noncomputable def prefix086 : ReplayTerms := prefix085 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice085.rows
/-- The accumulated weighted patterns through prefix 087. -/
noncomputable def prefix087 : ReplayTerms := prefix086 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice086.rows
/-- The accumulated weighted patterns through prefix 088. -/
noncomputable def prefix088 : ReplayTerms := prefix087 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice087.rows
/-- The accumulated weighted patterns through prefix 089. -/
noncomputable def prefix089 : ReplayTerms := prefix088 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice088.rows
/-- The accumulated weighted patterns through prefix 090. -/
noncomputable def prefix090 : ReplayTerms := prefix089 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089.rows
/-- The accumulated weighted patterns through prefix 091. -/
noncomputable def prefix091 : ReplayTerms := prefix090 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice090.rows
/-- The accumulated weighted patterns through prefix 092. -/
noncomputable def prefix092 : ReplayTerms := prefix091 ++
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice091.rows

theorem prefixRows : prefix092 = rows := by
  simp only [rows, List.append_assoc,
    prefix092, prefix091, prefix090, prefix089, prefix088, prefix087, prefix086, prefix085,
    prefix084, prefix083, prefix082, prefix081, prefix080, prefix079, prefix078, prefix077,
    prefix076, prefix075, prefix074, prefix073, prefix072, prefix071, prefix070, prefix069,
    prefix068, prefix067, prefix066, prefix065, prefix064, prefix063, prefix062, prefix061,
    prefix060, prefix059, prefix058, prefix057, prefix056, prefix055, prefix054, prefix053,
    prefix052, prefix051, prefix050, prefix049, prefix048, prefix047, prefix046, prefix045,
    prefix044, prefix043, prefix042, prefix041, prefix040, prefix039, prefix038, prefix037,
    prefix036, prefix035, prefix034, prefix033, prefix032, prefix031, prefix030, prefix029,
    prefix028, prefix027, prefix026, prefix025, prefix024, prefix023, prefix022, prefix021,
    prefix020, prefix019, prefix018, prefix017, prefix016, prefix015, prefix014, prefix013,
    prefix012, prefix011, prefix010, prefix009, prefix008, prefix007, prefix006, prefix005,
    prefix004, prefix003, prefix002, prefix001]

theorem foldAt092 :
    prefix092 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 92)
      (leftInput.drop 46421) (rightInput.drop 20039) = rows := by
  have endSchedule : schedule.drop 92 = [] := by decide +kernel
  have leftEnd : leftInput.drop 46421 = [] := List.drop_eq_nil_of_le leftLength.le
  have rightEnd : rightInput.drop 20039 = [] := List.drop_eq_nil_of_le rightLength.le
  have suffixEnd : mergeCollectedSlices replayPatternDescending (schedule.drop 92)
      (leftInput.drop 46421) (rightInput.drop 20039) = [] := by
    simp only [endSchedule, leftEnd, rightEnd, DataOnlyMerge.mergeCollectedSlices, List.nil_append]
  exact (congrArg (fun suffix => prefix092 ++ suffix) suffixEnd).trans
    ((List.append_nil prefix092).trans prefixRows)

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps020To027 -/
section
/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps084To091 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt091 :
    prefix091 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 91)
      (leftInput.drop 46402) (rightInput.drop 20039) = rows := by
  change prefix091 ++ mergeCollectedSlices replayPatternDescending
    ((19, 0) :: schedule.drop 92) (leftInput.drop 46402) (rightInput.drop 20039) = rows
  exact attachCheckedSlice leftInput rightInput prefix091
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice091.rows rows
    46402 20039 19 0 46421 20039 (schedule.drop 92) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice091.checked)
    foldAt092

theorem foldAt090 :
    prefix090 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 90)
      (leftInput.drop 45890) (rightInput.drop 20039) = rows := by
  change prefix090 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 91) (leftInput.drop 45890) (rightInput.drop 20039) = rows
  exact attachCheckedSlice leftInput rightInput prefix090
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice090.rows rows
    45890 20039 512 0 46402 20039 (schedule.drop 91) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice090.checked)
    foldAt091

theorem foldAt089 :
    prefix089 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 89)
      (leftInput.drop 45378) (rightInput.drop 20039) = rows := by
  change prefix089 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 90) (leftInput.drop 45378) (rightInput.drop 20039) = rows
  exact attachCheckedSlice leftInput rightInput prefix089
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089.rows rows
    45378 20039 512 0 45890 20039 (schedule.drop 90) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice089.checked)
    foldAt090

theorem foldAt088 :
    prefix088 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 88)
      (leftInput.drop 44866) (rightInput.drop 20039) = rows := by
  change prefix088 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 89) (leftInput.drop 44866) (rightInput.drop 20039) = rows
  exact attachCheckedSlice leftInput rightInput prefix088
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice088.rows rows
    44866 20039 512 0 45378 20039 (schedule.drop 89) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice088.checked)
    foldAt089

theorem foldAt087 :
    prefix087 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 87)
      (leftInput.drop 44354) (rightInput.drop 20039) = rows := by
  change prefix087 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 88) (leftInput.drop 44354) (rightInput.drop 20039) = rows
  exact attachCheckedSlice leftInput rightInput prefix087
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice087.rows rows
    44354 20039 512 0 44866 20039 (schedule.drop 88) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice087.checked)
    foldAt088

theorem foldAt086 :
    prefix086 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 86)
      (leftInput.drop 43842) (rightInput.drop 20039) = rows := by
  change prefix086 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 87) (leftInput.drop 43842) (rightInput.drop 20039) = rows
  exact attachCheckedSlice leftInput rightInput prefix086
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice086.rows rows
    43842 20039 512 0 44354 20039 (schedule.drop 87) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice086.checked)
    foldAt087

theorem foldAt085 :
    prefix085 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 85)
      (leftInput.drop 43359) (rightInput.drop 19583) = rows := by
  change prefix085 ++ mergeCollectedSlices replayPatternDescending
    ((483, 456) :: schedule.drop 86) (leftInput.drop 43359) (rightInput.drop 19583) = rows
  exact attachCheckedSlice leftInput rightInput prefix085
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice085.rows rows
    43359 19583 483 456 43842 20039 (schedule.drop 86) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice085.checked)
    foldAt086

theorem foldAt084 :
    prefix084 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 84)
      (leftInput.drop 42852) (rightInput.drop 19526) = rows := by
  change prefix084 ++ mergeCollectedSlices replayPatternDescending
    ((507, 57) :: schedule.drop 85) (leftInput.drop 42852) (rightInput.drop 19526) = rows
  exact attachCheckedSlice leftInput rightInput prefix084
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice084.rows rows
    42852 19526 507 57 43359 19583 (schedule.drop 85) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice084.checked)
    foldAt085

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps076To083 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt083 :
    prefix083 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 83)
      (leftInput.drop 42340) (rightInput.drop 19526) = rows := by
  change prefix083 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 84) (leftInput.drop 42340) (rightInput.drop 19526) = rows
  exact attachCheckedSlice leftInput rightInput prefix083
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice083.rows rows
    42340 19526 512 0 42852 19526 (schedule.drop 84) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice083.checked)
    foldAt084

theorem foldAt082 :
    prefix082 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 82)
      (leftInput.drop 41828) (rightInput.drop 19526) = rows := by
  change prefix082 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 83) (leftInput.drop 41828) (rightInput.drop 19526) = rows
  exact attachCheckedSlice leftInput rightInput prefix082
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice082.rows rows
    41828 19526 512 0 42340 19526 (schedule.drop 83) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice082.checked)
    foldAt083

theorem foldAt081 :
    prefix081 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 81)
      (leftInput.drop 41316) (rightInput.drop 19526) = rows := by
  change prefix081 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 82) (leftInput.drop 41316) (rightInput.drop 19526) = rows
  exact attachCheckedSlice leftInput rightInput prefix081
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice081.rows rows
    41316 19526 512 0 41828 19526 (schedule.drop 82) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice081.checked)
    foldAt082

theorem foldAt080 :
    prefix080 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 80)
      (leftInput.drop 40804) (rightInput.drop 19526) = rows := by
  change prefix080 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 81) (leftInput.drop 40804) (rightInput.drop 19526) = rows
  exact attachCheckedSlice leftInput rightInput prefix080
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice080.rows rows
    40804 19526 512 0 41316 19526 (schedule.drop 81) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice080.checked)
    foldAt081

theorem foldAt079 :
    prefix079 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 79)
      (leftInput.drop 40292) (rightInput.drop 19362) = rows := by
  change prefix079 ++ mergeCollectedSlices replayPatternDescending
    ((512, 164) :: schedule.drop 80) (leftInput.drop 40292) (rightInput.drop 19362) = rows
  exact attachCheckedSlice leftInput rightInput prefix079
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079.rows rows
    40292 19362 512 164 40804 19526 (schedule.drop 80) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice079.checked)
    foldAt080

theorem foldAt078 :
    prefix078 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 78)
      (leftInput.drop 39780) (rightInput.drop 19362) = rows := by
  change prefix078 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 79) (leftInput.drop 39780) (rightInput.drop 19362) = rows
  exact attachCheckedSlice leftInput rightInput prefix078
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice078.rows rows
    39780 19362 512 0 40292 19362 (schedule.drop 79) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice078.checked)
    foldAt079

theorem foldAt077 :
    prefix077 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 77)
      (leftInput.drop 39268) (rightInput.drop 19301) = rows := by
  change prefix077 ++ mergeCollectedSlices replayPatternDescending
    ((512, 61) :: schedule.drop 78) (leftInput.drop 39268) (rightInput.drop 19301) = rows
  exact attachCheckedSlice leftInput rightInput prefix077
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice077.rows rows
    39268 19301 512 61 39780 19362 (schedule.drop 78) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice077.checked)
    foldAt078

theorem foldAt076 :
    prefix076 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 76)
      (leftInput.drop 38757) (rightInput.drop 19228) = rows := by
  change prefix076 ++ mergeCollectedSlices replayPatternDescending
    ((511, 73) :: schedule.drop 77) (leftInput.drop 38757) (rightInput.drop 19228) = rows
  exact attachCheckedSlice leftInput rightInput prefix076
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice076.rows rows
    38757 19228 511 73 39268 19301 (schedule.drop 77) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice076.checked)
    foldAt077

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps068To075 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt075 :
    prefix075 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 75)
      (leftInput.drop 38245) (rightInput.drop 19040) = rows := by
  change prefix075 ++ mergeCollectedSlices replayPatternDescending
    ((512, 188) :: schedule.drop 76) (leftInput.drop 38245) (rightInput.drop 19040) = rows
  exact attachCheckedSlice leftInput rightInput prefix075
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice075.rows rows
    38245 19040 512 188 38757 19228 (schedule.drop 76) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice075.checked)
    foldAt076

theorem foldAt074 :
    prefix074 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 74)
      (leftInput.drop 37733) (rightInput.drop 18824) = rows := by
  change prefix074 ++ mergeCollectedSlices replayPatternDescending
    ((512, 216) :: schedule.drop 75) (leftInput.drop 37733) (rightInput.drop 18824) = rows
  exact attachCheckedSlice leftInput rightInput prefix074
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice074.rows rows
    37733 18824 512 216 38245 19040 (schedule.drop 75) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice074.checked)
    foldAt075

theorem foldAt073 :
    prefix073 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 73)
      (leftInput.drop 37221) (rightInput.drop 18824) = rows := by
  change prefix073 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 74) (leftInput.drop 37221) (rightInput.drop 18824) = rows
  exact attachCheckedSlice leftInput rightInput prefix073
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice073.rows rows
    37221 18824 512 0 37733 18824 (schedule.drop 74) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice073.checked)
    foldAt074

theorem foldAt072 :
    prefix072 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 72)
      (leftInput.drop 36709) (rightInput.drop 18772) = rows := by
  change prefix072 ++ mergeCollectedSlices replayPatternDescending
    ((512, 52) :: schedule.drop 73) (leftInput.drop 36709) (rightInput.drop 18772) = rows
  exact attachCheckedSlice leftInput rightInput prefix072
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice072.rows rows
    36709 18772 512 52 37221 18824 (schedule.drop 73) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice072.checked)
    foldAt073

theorem foldAt071 :
    prefix071 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 71)
      (leftInput.drop 36197) (rightInput.drop 18596) = rows := by
  change prefix071 ++ mergeCollectedSlices replayPatternDescending
    ((512, 176) :: schedule.drop 72) (leftInput.drop 36197) (rightInput.drop 18596) = rows
  exact attachCheckedSlice leftInput rightInput prefix071
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice071.rows rows
    36197 18596 512 176 36709 18772 (schedule.drop 72) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice071.checked)
    foldAt072

theorem foldAt070 :
    prefix070 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 70)
      (leftInput.drop 35685) (rightInput.drop 18197) = rows := by
  change prefix070 ++ mergeCollectedSlices replayPatternDescending
    ((512, 399) :: schedule.drop 71) (leftInput.drop 35685) (rightInput.drop 18197) = rows
  exact attachCheckedSlice leftInput rightInput prefix070
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice070.rows rows
    35685 18197 512 399 36197 18596 (schedule.drop 71) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice070.checked)
    foldAt071

theorem foldAt069 :
    prefix069 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 69)
      (leftInput.drop 35173) (rightInput.drop 17876) = rows := by
  change prefix069 ++ mergeCollectedSlices replayPatternDescending
    ((512, 321) :: schedule.drop 70) (leftInput.drop 35173) (rightInput.drop 17876) = rows
  exact attachCheckedSlice leftInput rightInput prefix069
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice069.rows rows
    35173 17876 512 321 35685 18197 (schedule.drop 70) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice069.checked)
    foldAt070

theorem foldAt068 :
    prefix068 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 68)
      (leftInput.drop 34661) (rightInput.drop 17876) = rows := by
  change prefix068 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 69) (leftInput.drop 34661) (rightInput.drop 17876) = rows
  exact attachCheckedSlice leftInput rightInput prefix068
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice068.rows rows
    34661 17876 512 0 35173 17876 (schedule.drop 69) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice068.checked)
    foldAt069

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps060To067 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt067 :
    prefix067 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 67)
      (leftInput.drop 34149) (rightInput.drop 17718) = rows := by
  change prefix067 ++ mergeCollectedSlices replayPatternDescending
    ((512, 158) :: schedule.drop 68) (leftInput.drop 34149) (rightInput.drop 17718) = rows
  exact attachCheckedSlice leftInput rightInput prefix067
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice067.rows rows
    34149 17718 512 158 34661 17876 (schedule.drop 68) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice067.checked)
    foldAt068

theorem foldAt066 :
    prefix066 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 66)
      (leftInput.drop 33637) (rightInput.drop 17431) = rows := by
  change prefix066 ++ mergeCollectedSlices replayPatternDescending
    ((512, 287) :: schedule.drop 67) (leftInput.drop 33637) (rightInput.drop 17431) = rows
  exact attachCheckedSlice leftInput rightInput prefix066
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice066.rows rows
    33637 17431 512 287 34149 17718 (schedule.drop 67) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice066.checked)
    foldAt067

theorem foldAt065 :
    prefix065 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 65)
      (leftInput.drop 33125) (rightInput.drop 16977) = rows := by
  change prefix065 ++ mergeCollectedSlices replayPatternDescending
    ((512, 454) :: schedule.drop 66) (leftInput.drop 33125) (rightInput.drop 16977) = rows
  exact attachCheckedSlice leftInput rightInput prefix065
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice065.rows rows
    33125 16977 512 454 33637 17431 (schedule.drop 66) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice065.checked)
    foldAt066

theorem foldAt064 :
    prefix064 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 64)
      (leftInput.drop 32615) (rightInput.drop 16801) = rows := by
  change prefix064 ++ mergeCollectedSlices replayPatternDescending
    ((510, 176) :: schedule.drop 65) (leftInput.drop 32615) (rightInput.drop 16801) = rows
  exact attachCheckedSlice leftInput rightInput prefix064
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice064.rows rows
    32615 16801 510 176 33125 16977 (schedule.drop 65) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice064.checked)
    foldAt065

theorem foldAt063 :
    prefix063 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 63)
      (leftInput.drop 32104) (rightInput.drop 16300) = rows := by
  change prefix063 ++ mergeCollectedSlices replayPatternDescending
    ((511, 501) :: schedule.drop 64) (leftInput.drop 32104) (rightInput.drop 16300) = rows
  exact attachCheckedSlice leftInput rightInput prefix063
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice063.rows rows
    32104 16300 511 501 32615 16801 (schedule.drop 64) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice063.checked)
    foldAt064

theorem foldAt062 :
    prefix062 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 62)
      (leftInput.drop 31640) (rightInput.drop 15794) = rows := by
  change prefix062 ++ mergeCollectedSlices replayPatternDescending
    ((464, 506) :: schedule.drop 63) (leftInput.drop 31640) (rightInput.drop 15794) = rows
  exact attachCheckedSlice leftInput rightInput prefix062
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice062.rows rows
    31640 15794 464 506 32104 16300 (schedule.drop 63) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice062.checked)
    foldAt063

theorem foldAt061 :
    prefix061 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 61)
      (leftInput.drop 31137) (rightInput.drop 15753) = rows := by
  change prefix061 ++ mergeCollectedSlices replayPatternDescending
    ((503, 41) :: schedule.drop 62) (leftInput.drop 31137) (rightInput.drop 15753) = rows
  exact attachCheckedSlice leftInput rightInput prefix061
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice061.rows rows
    31137 15753 503 41 31640 15794 (schedule.drop 62) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice061.checked)
    foldAt062

theorem foldAt060 :
    prefix060 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 60)
      (leftInput.drop 30625) (rightInput.drop 15722) = rows := by
  change prefix060 ++ mergeCollectedSlices replayPatternDescending
    ((512, 31) :: schedule.drop 61) (leftInput.drop 30625) (rightInput.drop 15722) = rows
  exact attachCheckedSlice leftInput rightInput prefix060
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice060.rows rows
    30625 15722 512 31 31137 15753 (schedule.drop 61) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice060.checked)
    foldAt061

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps052To059 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt059 :
    prefix059 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 59)
      (leftInput.drop 30113) (rightInput.drop 15667) = rows := by
  change prefix059 ++ mergeCollectedSlices replayPatternDescending
    ((512, 55) :: schedule.drop 60) (leftInput.drop 30113) (rightInput.drop 15667) = rows
  exact attachCheckedSlice leftInput rightInput prefix059
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice059.rows rows
    30113 15667 512 55 30625 15722 (schedule.drop 60) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice059.checked)
    foldAt060

theorem foldAt058 :
    prefix058 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 58)
      (leftInput.drop 29602) (rightInput.drop 15563) = rows := by
  change prefix058 ++ mergeCollectedSlices replayPatternDescending
    ((511, 104) :: schedule.drop 59) (leftInput.drop 29602) (rightInput.drop 15563) = rows
  exact attachCheckedSlice leftInput rightInput prefix058
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice058.rows rows
    29602 15563 511 104 30113 15667 (schedule.drop 59) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice058.checked)
    foldAt059

theorem foldAt057 :
    prefix057 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 57)
      (leftInput.drop 29090) (rightInput.drop 15510) = rows := by
  change prefix057 ++ mergeCollectedSlices replayPatternDescending
    ((512, 53) :: schedule.drop 58) (leftInput.drop 29090) (rightInput.drop 15510) = rows
  exact attachCheckedSlice leftInput rightInput prefix057
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice057.rows rows
    29090 15510 512 53 29602 15563 (schedule.drop 58) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice057.checked)
    foldAt058

theorem foldAt056 :
    prefix056 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 56)
      (leftInput.drop 28578) (rightInput.drop 15441) = rows := by
  change prefix056 ++ mergeCollectedSlices replayPatternDescending
    ((512, 69) :: schedule.drop 57) (leftInput.drop 28578) (rightInput.drop 15441) = rows
  exact attachCheckedSlice leftInput rightInput prefix056
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice056.rows rows
    28578 15441 512 69 29090 15510 (schedule.drop 57) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice056.checked)
    foldAt057

theorem foldAt055 :
    prefix055 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 55)
      (leftInput.drop 28066) (rightInput.drop 15356) = rows := by
  change prefix055 ++ mergeCollectedSlices replayPatternDescending
    ((512, 85) :: schedule.drop 56) (leftInput.drop 28066) (rightInput.drop 15356) = rows
  exact attachCheckedSlice leftInput rightInput prefix055
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice055.rows rows
    28066 15356 512 85 28578 15441 (schedule.drop 56) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice055.checked)
    foldAt056

theorem foldAt054 :
    prefix054 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 54)
      (leftInput.drop 27554) (rightInput.drop 15169) = rows := by
  change prefix054 ++ mergeCollectedSlices replayPatternDescending
    ((512, 187) :: schedule.drop 55) (leftInput.drop 27554) (rightInput.drop 15169) = rows
  exact attachCheckedSlice leftInput rightInput prefix054
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice054.rows rows
    27554 15169 512 187 28066 15356 (schedule.drop 55) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice054.checked)
    foldAt055

theorem foldAt053 :
    prefix053 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 53)
      (leftInput.drop 27042) (rightInput.drop 15083) = rows := by
  change prefix053 ++ mergeCollectedSlices replayPatternDescending
    ((512, 86) :: schedule.drop 54) (leftInput.drop 27042) (rightInput.drop 15083) = rows
  exact attachCheckedSlice leftInput rightInput prefix053
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice053.rows rows
    27042 15083 512 86 27554 15169 (schedule.drop 54) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice053.checked)
    foldAt054

theorem foldAt052 :
    prefix052 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 52)
      (leftInput.drop 26530) (rightInput.drop 14849) = rows := by
  change prefix052 ++ mergeCollectedSlices replayPatternDescending
    ((512, 234) :: schedule.drop 53) (leftInput.drop 26530) (rightInput.drop 14849) = rows
  exact attachCheckedSlice leftInput rightInput prefix052
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice052.rows rows
    26530 14849 512 234 27042 15083 (schedule.drop 53) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice052.checked)
    foldAt053

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps044To051 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt051 :
    prefix051 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 51)
      (leftInput.drop 26018) (rightInput.drop 14585) = rows := by
  change prefix051 ++ mergeCollectedSlices replayPatternDescending
    ((512, 264) :: schedule.drop 52) (leftInput.drop 26018) (rightInput.drop 14585) = rows
  exact attachCheckedSlice leftInput rightInput prefix051
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice051.rows rows
    26018 14585 512 264 26530 14849 (schedule.drop 52) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice051.checked)
    foldAt052

theorem foldAt050 :
    prefix050 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 50)
      (leftInput.drop 25506) (rightInput.drop 14548) = rows := by
  change prefix050 ++ mergeCollectedSlices replayPatternDescending
    ((512, 37) :: schedule.drop 51) (leftInput.drop 25506) (rightInput.drop 14548) = rows
  exact attachCheckedSlice leftInput rightInput prefix050
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice050.rows rows
    25506 14548 512 37 26018 14585 (schedule.drop 51) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice050.checked)
    foldAt051

theorem foldAt049 :
    prefix049 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 49)
      (leftInput.drop 24994) (rightInput.drop 14381) = rows := by
  change prefix049 ++ mergeCollectedSlices replayPatternDescending
    ((512, 167) :: schedule.drop 50) (leftInput.drop 24994) (rightInput.drop 14381) = rows
  exact attachCheckedSlice leftInput rightInput prefix049
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice049.rows rows
    24994 14381 512 167 25506 14548 (schedule.drop 50) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice049.checked)
    foldAt050

theorem foldAt048 :
    prefix048 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 48)
      (leftInput.drop 24482) (rightInput.drop 14145) = rows := by
  change prefix048 ++ mergeCollectedSlices replayPatternDescending
    ((512, 236) :: schedule.drop 49) (leftInput.drop 24482) (rightInput.drop 14145) = rows
  exact attachCheckedSlice leftInput rightInput prefix048
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice048.rows rows
    24482 14145 512 236 24994 14381 (schedule.drop 49) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice048.checked)
    foldAt049

theorem foldAt047 :
    prefix047 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 47)
      (leftInput.drop 23970) (rightInput.drop 13974) = rows := by
  change prefix047 ++ mergeCollectedSlices replayPatternDescending
    ((512, 171) :: schedule.drop 48) (leftInput.drop 23970) (rightInput.drop 13974) = rows
  exact attachCheckedSlice leftInput rightInput prefix047
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice047.rows rows
    23970 13974 512 171 24482 14145 (schedule.drop 48) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice047.checked)
    foldAt048

theorem foldAt046 :
    prefix046 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 46)
      (leftInput.drop 23458) (rightInput.drop 13769) = rows := by
  change prefix046 ++ mergeCollectedSlices replayPatternDescending
    ((512, 205) :: schedule.drop 47) (leftInput.drop 23458) (rightInput.drop 13769) = rows
  exact attachCheckedSlice leftInput rightInput prefix046
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice046.rows rows
    23458 13769 512 205 23970 13974 (schedule.drop 47) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice046.checked)
    foldAt047

theorem foldAt045 :
    prefix045 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 45)
      (leftInput.drop 22946) (rightInput.drop 13702) = rows := by
  change prefix045 ++ mergeCollectedSlices replayPatternDescending
    ((512, 67) :: schedule.drop 46) (leftInput.drop 22946) (rightInput.drop 13702) = rows
  exact attachCheckedSlice leftInput rightInput prefix045
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice045.rows rows
    22946 13702 512 67 23458 13769 (schedule.drop 46) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice045.checked)
    foldAt046

theorem foldAt044 :
    prefix044 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 44)
      (leftInput.drop 22434) (rightInput.drop 13645) = rows := by
  change prefix044 ++ mergeCollectedSlices replayPatternDescending
    ((512, 57) :: schedule.drop 45) (leftInput.drop 22434) (rightInput.drop 13645) = rows
  exact attachCheckedSlice leftInput rightInput prefix044
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice044.rows rows
    22434 13645 512 57 22946 13702 (schedule.drop 45) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice044.checked)
    foldAt045

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps036To043 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt043 :
    prefix043 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 43)
      (leftInput.drop 21922) (rightInput.drop 13549) = rows := by
  change prefix043 ++ mergeCollectedSlices replayPatternDescending
    ((512, 96) :: schedule.drop 44) (leftInput.drop 21922) (rightInput.drop 13549) = rows
  exact attachCheckedSlice leftInput rightInput prefix043
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice043.rows rows
    21922 13549 512 96 22434 13645 (schedule.drop 44) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice043.checked)
    foldAt044

theorem foldAt042 :
    prefix042 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 42)
      (leftInput.drop 21410) (rightInput.drop 13441) = rows := by
  change prefix042 ++ mergeCollectedSlices replayPatternDescending
    ((512, 108) :: schedule.drop 43) (leftInput.drop 21410) (rightInput.drop 13441) = rows
  exact attachCheckedSlice leftInput rightInput prefix042
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice042.rows rows
    21410 13441 512 108 21922 13549 (schedule.drop 43) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice042.checked)
    foldAt043

theorem foldAt041 :
    prefix041 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 41)
      (leftInput.drop 20898) (rightInput.drop 13184) = rows := by
  change prefix041 ++ mergeCollectedSlices replayPatternDescending
    ((512, 257) :: schedule.drop 42) (leftInput.drop 20898) (rightInput.drop 13184) = rows
  exact attachCheckedSlice leftInput rightInput prefix041
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice041.rows rows
    20898 13184 512 257 21410 13441 (schedule.drop 42) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice041.checked)
    foldAt042

theorem foldAt040 :
    prefix040 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 40)
      (leftInput.drop 20386) (rightInput.drop 12918) = rows := by
  change prefix040 ++ mergeCollectedSlices replayPatternDescending
    ((512, 266) :: schedule.drop 41) (leftInput.drop 20386) (rightInput.drop 12918) = rows
  exact attachCheckedSlice leftInput rightInput prefix040
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice040.rows rows
    20386 12918 512 266 20898 13184 (schedule.drop 41) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice040.checked)
    foldAt041

theorem foldAt039 :
    prefix039 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 39)
      (leftInput.drop 19874) (rightInput.drop 12918) = rows := by
  change prefix039 ++ mergeCollectedSlices replayPatternDescending
    ((512, 0) :: schedule.drop 40) (leftInput.drop 19874) (rightInput.drop 12918) = rows
  exact attachCheckedSlice leftInput rightInput prefix039
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice039.rows rows
    19874 12918 512 0 20386 12918 (schedule.drop 40) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice039.checked)
    foldAt040

theorem foldAt038 :
    prefix038 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 38)
      (leftInput.drop 19362) (rightInput.drop 12816) = rows := by
  change prefix038 ++ mergeCollectedSlices replayPatternDescending
    ((512, 102) :: schedule.drop 39) (leftInput.drop 19362) (rightInput.drop 12816) = rows
  exact attachCheckedSlice leftInput rightInput prefix038
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice038.rows rows
    19362 12816 512 102 19874 12918 (schedule.drop 39) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice038.checked)
    foldAt039

theorem foldAt037 :
    prefix037 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 37)
      (leftInput.drop 18850) (rightInput.drop 12652) = rows := by
  change prefix037 ++ mergeCollectedSlices replayPatternDescending
    ((512, 164) :: schedule.drop 38) (leftInput.drop 18850) (rightInput.drop 12652) = rows
  exact attachCheckedSlice leftInput rightInput prefix037
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice037.rows rows
    18850 12652 512 164 19362 12816 (schedule.drop 38) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice037.checked)
    foldAt038

theorem foldAt036 :
    prefix036 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 36)
      (leftInput.drop 18338) (rightInput.drop 12438) = rows := by
  change prefix036 ++ mergeCollectedSlices replayPatternDescending
    ((512, 214) :: schedule.drop 37) (leftInput.drop 18338) (rightInput.drop 12438) = rows
  exact attachCheckedSlice leftInput rightInput prefix036
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice036.rows rows
    18338 12438 512 214 18850 12652 (schedule.drop 37) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice036.checked)
    foldAt037

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps028To035 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt035 :
    prefix035 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 35)
      (leftInput.drop 17826) (rightInput.drop 12215) = rows := by
  change prefix035 ++ mergeCollectedSlices replayPatternDescending
    ((512, 223) :: schedule.drop 36) (leftInput.drop 17826) (rightInput.drop 12215) = rows
  exact attachCheckedSlice leftInput rightInput prefix035
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice035.rows rows
    17826 12215 512 223 18338 12438 (schedule.drop 36) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice035.checked)
    foldAt036

theorem foldAt034 :
    prefix034 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 34)
      (leftInput.drop 17314) (rightInput.drop 11991) = rows := by
  change prefix034 ++ mergeCollectedSlices replayPatternDescending
    ((512, 224) :: schedule.drop 35) (leftInput.drop 17314) (rightInput.drop 11991) = rows
  exact attachCheckedSlice leftInput rightInput prefix034
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice034.rows rows
    17314 11991 512 224 17826 12215 (schedule.drop 35) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice034.checked)
    foldAt035

theorem foldAt033 :
    prefix033 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 33)
      (leftInput.drop 16802) (rightInput.drop 11716) = rows := by
  change prefix033 ++ mergeCollectedSlices replayPatternDescending
    ((512, 275) :: schedule.drop 34) (leftInput.drop 16802) (rightInput.drop 11716) = rows
  exact attachCheckedSlice leftInput rightInput prefix033
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice033.rows rows
    16802 11716 512 275 17314 11991 (schedule.drop 34) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice033.checked)
    foldAt034

theorem foldAt032 :
    prefix032 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 32)
      (leftInput.drop 16290) (rightInput.drop 11410) = rows := by
  change prefix032 ++ mergeCollectedSlices replayPatternDescending
    ((512, 306) :: schedule.drop 33) (leftInput.drop 16290) (rightInput.drop 11410) = rows
  exact attachCheckedSlice leftInput rightInput prefix032
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice032.rows rows
    16290 11410 512 306 16802 11716 (schedule.drop 33) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice032.checked)
    foldAt033

theorem foldAt031 :
    prefix031 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 31)
      (leftInput.drop 15778) (rightInput.drop 11047) = rows := by
  change prefix031 ++ mergeCollectedSlices replayPatternDescending
    ((512, 363) :: schedule.drop 32) (leftInput.drop 15778) (rightInput.drop 11047) = rows
  exact attachCheckedSlice leftInput rightInput prefix031
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice031.rows rows
    15778 11047 512 363 16290 11410 (schedule.drop 32) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice031.checked)
    foldAt032

theorem foldAt030 :
    prefix030 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 30)
      (leftInput.drop 15266) (rightInput.drop 10965) = rows := by
  change prefix030 ++ mergeCollectedSlices replayPatternDescending
    ((512, 82) :: schedule.drop 31) (leftInput.drop 15266) (rightInput.drop 10965) = rows
  exact attachCheckedSlice leftInput rightInput prefix030
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice030.rows rows
    15266 10965 512 82 15778 11047 (schedule.drop 31) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice030.checked)
    foldAt031

theorem foldAt029 :
    prefix029 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 29)
      (leftInput.drop 14754) (rightInput.drop 10780) = rows := by
  change prefix029 ++ mergeCollectedSlices replayPatternDescending
    ((512, 185) :: schedule.drop 30) (leftInput.drop 14754) (rightInput.drop 10780) = rows
  exact attachCheckedSlice leftInput rightInput prefix029
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice029.rows rows
    14754 10780 512 185 15266 10965 (schedule.drop 30) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice029.checked)
    foldAt030

theorem foldAt028 :
    prefix028 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 28)
      (leftInput.drop 14242) (rightInput.drop 10678) = rows := by
  change prefix028 ++ mergeCollectedSlices replayPatternDescending
    ((512, 102) :: schedule.drop 29) (leftInput.drop 14242) (rightInput.drop 10678) = rows
  exact attachCheckedSlice leftInput rightInput prefix028
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice028.rows rows
    14242 10678 512 102 14754 10780 (schedule.drop 29) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice028.checked)
    foldAt029

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps020To027 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt027 :
    prefix027 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 27)
      (leftInput.drop 13730) (rightInput.drop 10381) = rows := by
  change prefix027 ++ mergeCollectedSlices replayPatternDescending
    ((512, 297) :: schedule.drop 28) (leftInput.drop 13730) (rightInput.drop 10381) = rows
  exact attachCheckedSlice leftInput rightInput prefix027
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice027.rows rows
    13730 10381 512 297 14242 10678 (schedule.drop 28) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice027.checked)
    foldAt028

theorem foldAt026 :
    prefix026 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 26)
      (leftInput.drop 13218) (rightInput.drop 9936) = rows := by
  change prefix026 ++ mergeCollectedSlices replayPatternDescending
    ((512, 445) :: schedule.drop 27) (leftInput.drop 13218) (rightInput.drop 9936) = rows
  exact attachCheckedSlice leftInput rightInput prefix026
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice026.rows rows
    13218 9936 512 445 13730 10381 (schedule.drop 27) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice026.checked)
    foldAt027

theorem foldAt025 :
    prefix025 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 25)
      (leftInput.drop 12706) (rightInput.drop 9737) = rows := by
  change prefix025 ++ mergeCollectedSlices replayPatternDescending
    ((512, 199) :: schedule.drop 26) (leftInput.drop 12706) (rightInput.drop 9737) = rows
  exact attachCheckedSlice leftInput rightInput prefix025
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice025.rows rows
    12706 9737 512 199 13218 9936 (schedule.drop 26) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice025.checked)
    foldAt026

theorem foldAt024 :
    prefix024 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 24)
      (leftInput.drop 12194) (rightInput.drop 9412) = rows := by
  change prefix024 ++ mergeCollectedSlices replayPatternDescending
    ((512, 325) :: schedule.drop 25) (leftInput.drop 12194) (rightInput.drop 9412) = rows
  exact attachCheckedSlice leftInput rightInput prefix024
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice024.rows rows
    12194 9412 512 325 12706 9737 (schedule.drop 25) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice024.checked)
    foldAt025

theorem foldAt023 :
    prefix023 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 23)
      (leftInput.drop 11682) (rightInput.drop 9119) = rows := by
  change prefix023 ++ mergeCollectedSlices replayPatternDescending
    ((512, 293) :: schedule.drop 24) (leftInput.drop 11682) (rightInput.drop 9119) = rows
  exact attachCheckedSlice leftInput rightInput prefix023
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice023.rows rows
    11682 9119 512 293 12194 9412 (schedule.drop 24) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice023.checked)
    foldAt024

theorem foldAt022 :
    prefix022 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 22)
      (leftInput.drop 11170) (rightInput.drop 8835) = rows := by
  change prefix022 ++ mergeCollectedSlices replayPatternDescending
    ((512, 284) :: schedule.drop 23) (leftInput.drop 11170) (rightInput.drop 8835) = rows
  exact attachCheckedSlice leftInput rightInput prefix022
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice022.rows rows
    11170 8835 512 284 11682 9119 (schedule.drop 23) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice022.checked)
    foldAt023

theorem foldAt021 :
    prefix021 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 21)
      (leftInput.drop 10659) (rightInput.drop 8482) = rows := by
  change prefix021 ++ mergeCollectedSlices replayPatternDescending
    ((511, 353) :: schedule.drop 22) (leftInput.drop 10659) (rightInput.drop 8482) = rows
  exact attachCheckedSlice leftInput rightInput prefix021
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice021.rows rows
    10659 8482 511 353 11170 8835 (schedule.drop 22) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice021.checked)
    foldAt022

theorem foldAt020 :
    prefix020 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 20)
      (leftInput.drop 10147) (rightInput.drop 8248) = rows := by
  change prefix020 ++ mergeCollectedSlices replayPatternDescending
    ((512, 234) :: schedule.drop 21) (leftInput.drop 10147) (rightInput.drop 8248) = rows
  exact attachCheckedSlice leftInput rightInput prefix020
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice020.rows rows
    10147 8248 512 234 10659 8482 (schedule.drop 21) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice020.checked)
    foldAt021

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps000To003 -/
section
/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps012To019 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt019 :
    prefix019 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 19)
      (leftInput.drop 9635) (rightInput.drop 7834) = rows := by
  change prefix019 ++ mergeCollectedSlices replayPatternDescending
    ((512, 414) :: schedule.drop 20) (leftInput.drop 9635) (rightInput.drop 7834) = rows
  exact attachCheckedSlice leftInput rightInput prefix019
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice019.rows rows
    9635 7834 512 414 10147 8248 (schedule.drop 20) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice019.checked)
    foldAt020

theorem foldAt018 :
    prefix018 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 18)
      (leftInput.drop 9123) (rightInput.drop 7558) = rows := by
  change prefix018 ++ mergeCollectedSlices replayPatternDescending
    ((512, 276) :: schedule.drop 19) (leftInput.drop 9123) (rightInput.drop 7558) = rows
  exact attachCheckedSlice leftInput rightInput prefix018
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice018.rows rows
    9123 7558 512 276 9635 7834 (schedule.drop 19) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice018.checked)
    foldAt019

theorem foldAt017 :
    prefix017 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 17)
      (leftInput.drop 8611) (rightInput.drop 7304) = rows := by
  change prefix017 ++ mergeCollectedSlices replayPatternDescending
    ((512, 254) :: schedule.drop 18) (leftInput.drop 8611) (rightInput.drop 7304) = rows
  exact attachCheckedSlice leftInput rightInput prefix017
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice017.rows rows
    8611 7304 512 254 9123 7558 (schedule.drop 18) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice017.checked)
    foldAt018

theorem foldAt016 :
    prefix016 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 16)
      (leftInput.drop 8099) (rightInput.drop 6898) = rows := by
  change prefix016 ++ mergeCollectedSlices replayPatternDescending
    ((512, 406) :: schedule.drop 17) (leftInput.drop 8099) (rightInput.drop 6898) = rows
  exact attachCheckedSlice leftInput rightInput prefix016
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice016.rows rows
    8099 6898 512 406 8611 7304 (schedule.drop 17) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice016.checked)
    foldAt017

theorem foldAt015 :
    prefix015 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 15)
      (leftInput.drop 7587) (rightInput.drop 6408) = rows := by
  change prefix015 ++ mergeCollectedSlices replayPatternDescending
    ((512, 490) :: schedule.drop 16) (leftInput.drop 7587) (rightInput.drop 6408) = rows
  exact attachCheckedSlice leftInput rightInput prefix015
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice015.rows rows
    7587 6408 512 490 8099 6898 (schedule.drop 16) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice015.checked)
    foldAt016

theorem foldAt014 :
    prefix014 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 14)
      (leftInput.drop 7075) (rightInput.drop 5958) = rows := by
  change prefix014 ++ mergeCollectedSlices replayPatternDescending
    ((512, 450) :: schedule.drop 15) (leftInput.drop 7075) (rightInput.drop 5958) = rows
  exact attachCheckedSlice leftInput rightInput prefix014
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice014.rows rows
    7075 5958 512 450 7587 6408 (schedule.drop 15) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice014.checked)
    foldAt015

theorem foldAt013 :
    prefix013 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 13)
      (leftInput.drop 6563) (rightInput.drop 5708) = rows := by
  change prefix013 ++ mergeCollectedSlices replayPatternDescending
    ((512, 250) :: schedule.drop 14) (leftInput.drop 6563) (rightInput.drop 5708) = rows
  exact attachCheckedSlice leftInput rightInput prefix013
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice013.rows rows
    6563 5708 512 250 7075 5958 (schedule.drop 14) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice013.checked)
    foldAt014

theorem foldAt012 :
    prefix012 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 12)
      (leftInput.drop 6051) (rightInput.drop 5334) = rows := by
  change prefix012 ++ mergeCollectedSlices replayPatternDescending
    ((512, 374) :: schedule.drop 13) (leftInput.drop 6051) (rightInput.drop 5334) = rows
  exact attachCheckedSlice leftInput rightInput prefix012
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice012.rows rows
    6051 5334 512 374 6563 5708 (schedule.drop 13) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice012.checked)
    foldAt013

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps004To011 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt011 :
    prefix011 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 11)
      (leftInput.drop 5539) (rightInput.drop 4987) = rows := by
  change prefix011 ++ mergeCollectedSlices replayPatternDescending
    ((512, 347) :: schedule.drop 12) (leftInput.drop 5539) (rightInput.drop 4987) = rows
  exact attachCheckedSlice leftInput rightInput prefix011
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice011.rows rows
    5539 4987 512 347 6051 5334 (schedule.drop 12) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice011.checked)
    foldAt012

theorem foldAt010 :
    prefix010 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 10)
      (leftInput.drop 5027) (rightInput.drop 4540) = rows := by
  change prefix010 ++ mergeCollectedSlices replayPatternDescending
    ((512, 447) :: schedule.drop 11) (leftInput.drop 5027) (rightInput.drop 4540) = rows
  exact attachCheckedSlice leftInput rightInput prefix010
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice010.rows rows
    5027 4540 512 447 5539 4987 (schedule.drop 11) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice010.checked)
    foldAt011

theorem foldAt009 :
    prefix009 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 9)
      (leftInput.drop 4515) (rightInput.drop 4084) = rows := by
  change prefix009 ++ mergeCollectedSlices replayPatternDescending
    ((512, 456) :: schedule.drop 10) (leftInput.drop 4515) (rightInput.drop 4084) = rows
  exact attachCheckedSlice leftInput rightInput prefix009
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice009.rows rows
    4515 4084 512 456 5027 4540 (schedule.drop 10) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice009.checked)
    foldAt010

theorem foldAt008 :
    prefix008 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 8)
      (leftInput.drop 4003) (rightInput.drop 3640) = rows := by
  change prefix008 ++ mergeCollectedSlices replayPatternDescending
    ((512, 444) :: schedule.drop 9) (leftInput.drop 4003) (rightInput.drop 3640) = rows
  exact attachCheckedSlice leftInput rightInput prefix008
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice008.rows rows
    4003 3640 512 444 4515 4084 (schedule.drop 9) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice008.checked)
    foldAt009

theorem foldAt007 :
    prefix007 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 7)
      (leftInput.drop 3491) (rightInput.drop 3240) = rows := by
  change prefix007 ++ mergeCollectedSlices replayPatternDescending
    ((512, 400) :: schedule.drop 8) (leftInput.drop 3491) (rightInput.drop 3240) = rows
  exact attachCheckedSlice leftInput rightInput prefix007
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice007.rows rows
    3491 3240 512 400 4003 3640 (schedule.drop 8) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice007.checked)
    foldAt008

theorem foldAt006 :
    prefix006 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 6)
      (leftInput.drop 2980) (rightInput.drop 2782) = rows := by
  change prefix006 ++ mergeCollectedSlices replayPatternDescending
    ((511, 458) :: schedule.drop 7) (leftInput.drop 2980) (rightInput.drop 2782) = rows
  exact attachCheckedSlice leftInput rightInput prefix006
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice006.rows rows
    2980 2782 511 458 3491 3240 (schedule.drop 7) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice006.checked)
    foldAt007

theorem foldAt005 :
    prefix005 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 5)
      (leftInput.drop 2469) (rightInput.drop 2446) = rows := by
  change prefix005 ++ mergeCollectedSlices replayPatternDescending
    ((511, 336) :: schedule.drop 6) (leftInput.drop 2469) (rightInput.drop 2446) = rows
  exact attachCheckedSlice leftInput rightInput prefix005
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice005.rows rows
    2469 2446 511 336 2980 2782 (schedule.drop 6) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice005.checked)
    foldAt006

theorem foldAt004 :
    prefix004 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 4)
      (leftInput.drop 1957) (rightInput.drop 2005) = rows := by
  change prefix004 ++ mergeCollectedSlices replayPatternDescending
    ((512, 441) :: schedule.drop 5) (leftInput.drop 1957) (rightInput.drop 2005) = rows
  exact attachCheckedSlice leftInput rightInput prefix004
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice004.rows rows
    1957 2005 512 441 2469 2446 (schedule.drop 5) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice004.checked)
    foldAt005

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030FoldSplitSteps000To003 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit


theorem foldAt003 :
    prefix003 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 3)
      (leftInput.drop 1446) (rightInput.drop 1505) = rows := by
  change prefix003 ++ mergeCollectedSlices replayPatternDescending
    ((511, 500) :: schedule.drop 4) (leftInput.drop 1446) (rightInput.drop 1505) = rows
  exact attachCheckedSlice leftInput rightInput prefix003
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice003.rows rows
    1446 1505 511 500 1957 2005 (schedule.drop 4) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice003.checked)
    foldAt004

theorem foldAt002 :
    prefix002 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 2)
      (leftInput.drop 934) (rightInput.drop 1009) = rows := by
  change prefix002 ++ mergeCollectedSlices replayPatternDescending
    ((512, 496) :: schedule.drop 3) (leftInput.drop 934) (rightInput.drop 1009) = rows
  exact attachCheckedSlice leftInput rightInput prefix002
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice002.rows rows
    934 1009 512 496 1446 1505 (schedule.drop 3) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice002.checked)
    foldAt003

theorem foldAt001 :
    prefix001 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 1)
      (leftInput.drop 428) (rightInput.drop 512) = rows := by
  change prefix001 ++ mergeCollectedSlices replayPatternDescending
    ((506, 497) :: schedule.drop 2) (leftInput.drop 428) (rightInput.drop 512) = rows
  exact attachCheckedSlice leftInput rightInput prefix001
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice001.rows rows
    428 512 506 497 934 1009 (schedule.drop 2) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice001.checked)
    foldAt002

theorem foldAt000 :
    prefix000 ++ mergeCollectedSlices replayPatternDescending (schedule.drop 0)
      (leftInput.drop 0) (rightInput.drop 0) = rows := by
  change prefix000 ++ mergeCollectedSlices replayPatternDescending
    ((428, 512) :: schedule.drop 1) (leftInput.drop 0) (rightInput.drop 0) = rows
  exact attachCheckedSlice leftInput rightInput prefix000
    EN.Certificate.ReplayResidualRows.Merge05Part0030Slice000.rows rows
    0 0 428 512 428 512 (schedule.drop 1) rfl rfl
    (by simpa only [leftInput, rightInput, List.drop_zero, List.take_zero, Nat.reduceAdd] using
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice000.checked)
    foldAt001

end EN.Certificate.ReplayResidualRows.Merge05Part0030.FoldSplit
end
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0030 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0030



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0060.source ++
    EN.Certificate.ReplayResidualRows.Merge01Part0488.source

-- Residual merge aggregate fold split format v6

private theorem attachFirstCheckedSlice (left right page result : ReplayTerms)
    (a b : ℕ) (rest : List (ℕ × ℕ))
    (head : mergeCollected replayPatternDescending (a + b) (left.take a) (right.take b) = page)
    (tail : page ++ mergeCollectedSlices replayPatternDescending rest
      (left.drop a) (right.drop b) = result) :
    mergeCollectedSlices replayPatternDescending ((a, b) :: rest) left right = result := by
  simpa only [DataOnlyMerge.mergeCollectedSlices, head] using tail

theorem rowsMatch : mergeCollectedSlices replayPatternDescending schedule
    EN.Certificate.ReplayResidualRows.Merge04Part0060.rows
    EN.Certificate.ReplayResidualRows.Merge01Part0488.rows = rows := by
  have hs : schedule = (428, 512) :: schedule.drop 1 := rfl
  exact (congrArg (fun tiles => mergeCollectedSlices replayPatternDescending tiles
    EN.Certificate.ReplayResidualRows.Merge04Part0060.rows
    EN.Certificate.ReplayResidualRows.Merge01Part0488.rows) hs).trans
    (attachFirstCheckedSlice EN.Certificate.ReplayResidualRows.Merge04Part0060.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0488.rows
      EN.Certificate.ReplayResidualRows.Merge05Part0030Slice000.rows rows 428 512
      (schedule.drop 1) EN.Certificate.ReplayResidualRows.Merge05Part0030Slice000.checked
        FoldSplit.foldAt001)

theorem checked : ReplayCoefficientsEq source rows :=
  ReplayCoefficientsEq.trans (u := source) (v :=
    EN.Certificate.ReplayResidualRows.Merge04Part0060.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0488.rows) (w := rows)
    (ReplayCoefficientsEq.append (u := EN.Certificate.ReplayResidualRows.Merge04Part0060.source)
      (u' := EN.Certificate.ReplayResidualRows.Merge04Part0060.rows)
      (v := EN.Certificate.ReplayResidualRows.Merge01Part0488.source) (v' :=
        EN.Certificate.ReplayResidualRows.Merge01Part0488.rows)
        EN.Certificate.ReplayResidualRows.Merge04Part0060.checked
        EN.Certificate.ReplayResidualRows.Merge01Part0488.checked)
    (replayCoefficientsEq_mergeSlices replayPatternDescending schedule
      EN.Certificate.ReplayResidualRows.Merge04Part0060.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0488.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  ReplaySameKeys.trans (u := source) (v :=
    EN.Certificate.ReplayResidualRows.Merge04Part0060.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0488.rows) (w := rows)
    (ReplaySameKeys.append (u := EN.Certificate.ReplayResidualRows.Merge04Part0060.source) (u'
      := EN.Certificate.ReplayResidualRows.Merge04Part0060.rows)
      (v := EN.Certificate.ReplayResidualRows.Merge01Part0488.source) (v' :=
        EN.Certificate.ReplayResidualRows.Merge01Part0488.rows)
        EN.Certificate.ReplayResidualRows.Merge04Part0060.keysMatch
        EN.Certificate.ReplayResidualRows.Merge01Part0488.keysMatch)
    (replaySameKeys_mergeSlices replayPatternDescending schedule
      EN.Certificate.ReplayResidualRows.Merge04Part0060.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0488.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge05Part0030
end
end
