/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0168
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0169
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow

public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0084Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice000.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice000.prefixPageLength

theorem checked : mergeCollected replayPatternDescending 512
    (EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0084Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice001.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice001.prefixPageLength

-- Residual merge page-window format v1
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice000.prefixPageLength
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice001.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0168Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength1 (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 512).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0084Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice002.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice002.prefixPageLength

-- Residual merge page-window format v1
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice002.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0168Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice002.leftWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge03Part0084Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0084Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice003.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice003.prefixPageLength

-- Residual merge page-window format v1
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice003.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0168Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice003.leftWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge03Part0084Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0084Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.prefixPageLength

-- Residual merge page-window format v1
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice004.leftWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.rows
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 512
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge03Part0084Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0084Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 79 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.prefixPageLength

-- Residual merge page-window format v1
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.rows.length = 79 :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 2560).take 79) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.rows).drop 0).take 79 := by
  have h := PrefixCheckMain.one 0 79 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.leftWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice002.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice003.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice004.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice005.leftWindowLength5 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : mergeCollected replayPatternDescending 79
    ((EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 2560).take 79) [] = rows := by
  rw [leftWindow]
  decide +kernel



end EN.Certificate.ReplayResidualRows.Merge03Part0084Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0084



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0168.source ++
    EN.Certificate.ReplayResidualRows.Merge02Part0169.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ) := [(512, 0), (512, 0), (512, 0), (512, 0), (512, 0),
    (79, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice005.rows

theorem rowsMatch : mergeCollectedSlices replayPatternDescending schedule
    EN.Certificate.ReplayResidualRows.Merge02Part0168.rows
    EN.Certificate.ReplayResidualRows.Merge02Part0169.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge02Part0168.rows.drop 2639 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0168Slice005.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge02Part0169.rows.drop 0 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, DataOnlyMerge.mergeCollectedSlices,
    List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge03Part0084Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge03Part0084Slice005.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge02Part0168.checked.append
    EN.Certificate.ReplayResidualRows.Merge02Part0169.checked).trans
    (replayCoefficientsEq_mergeSlices _ _ EN.Certificate.ReplayResidualRows.Merge02Part0168.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0169.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge02Part0168.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge02Part0169.keysMatch).trans
    (replaySameKeys_mergeSlices _ _ EN.Certificate.ReplayResidualRows.Merge02Part0168.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0169.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge03Part0084
end
