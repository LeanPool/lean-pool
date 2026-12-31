/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0116
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0463
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0118

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge03Part0117Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice000.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice000.windowLength

theorem checked : ReplayPlan000325.merge 512 0
    (EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice001.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice001.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 512).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice002.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice002.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice003.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice003.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice004.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice004.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice005.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice005.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 2560).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice006.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice006.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 3072).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice007.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice007.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 3584).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice008.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice008.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 4096).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice009.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice009.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 4608).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice010.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice010.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 5120).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice011.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice011.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 5632).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice012.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice012.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 6144).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice013.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice013.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 6656).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice014.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice014.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 7168).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice015.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 7680).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice015
end
end

/- ENReplay.Coefficients.Merge03Part0117Slice016 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice016.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 8192).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice017.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 8704).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice018.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice018.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 9216).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice019.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice019.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 9728).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice020.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice020.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 10240).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice021.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice021.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 10752).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice022.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice022.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 11264).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice023.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice023.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 11776).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 11776).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice024.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice024.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 12288).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 12288).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice025.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0468Slice025.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 12800).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 12800).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice026



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-4208331871 -48 27021733059887616;908\
    2767797797 -51 27021733059887168;-22540774080893 -51 27021733059887105;-166423378696835 -5\
    1 27021733059887104;-1699420563623 -49 27021733057822720;38969343608887 -51 27021733057790\
    464;-20018874373945 -51 27021733057789953;-6443963734843 -49 27021733057789952;56993460244\
    403 -51 27021733055725568;14871170637655 -51 27021733055696896;-7220976684223 -49 27021733\
    055693312;-7164655650081 -50 27021733055692801;23769179068693 -49 27021733055692800;930720\
    0318683 -51 22519095647797257;42282658308431 -51 22519095645700105;11325328599203 -50 2251\
    9095641505801;22409238663741 -50 22519095639408649;9352005964241 -51 22519095515676681;961\
    6910710911 -51 22519095505190921;36060219884203 -52 22519095503093769;-20640927509619 -49 \
    22519061493579785;-42926717500027 -51 22519061489386048;-30139649452441 -50 22519061489385\
    481;-57245881942177 -51 22519061487288329;20226390456269 -51 22519061155938880;-1019680752\
    3539 -50 22519061155938313;5207961032215 -51 22519061151744576;-2903309210895 -50 22519061\
    151744009;9616910710911 -51 22519061145452553;11325328599203 -50 22519061143355968;3606021\
    9884203 -52 22519061143355401;22409238663741 -50 22519061141258816;-411966975241 -48 22518\
    546229625856;-3197877921979 -51 22518546229625352;3424862637221 -50 22518546229625345;-362\
    05870892357 -51 22518546229625344;3912985269293 -50 22518545961197568;-2264115614307 -50 2\
    2518545961193480;6931681078647 -51 22518545961193473;6539074908669 -51 22518545961193472;-\
    2788180473825 -50 22518545961190400;1121473549379 -48 22518545961189896;-1862310091877 -5\
    1 22518545961189889;-11063351064193 -51 22518545961189888;15451719624491 -51 2251854596118\
    9385;11573672629 -42 22518545959093248;-5748959712389 -51 22518545959092744;58468889993 -4\
    5 22518545959092737;22578414883897 -51 22518545959092736;464770522571 -47 2251854595909223\
    3;8159993708719 -51 22518545952808960;803276318181 -51 22518545952804872;-4932973606267 -5\
    1 22518545952804865;14806417469427 -51 22518545952804864;401826095291 -46 2251854595280077\
    7;32787895149459 -51 22518545826979840;-170746830685 -48 22518545826975808;-6781812998479 \
    -51 22518545826975752;7411208103823 -50 22518545826975745;-8939997481917 -50 2251854582697\
    5744;1241429194713 -47 22518545826972672;4495532818689 -50 22518545826972224;-234614555298\
    7 -49 22518545826972168;745203283405 -47 22518545826972161;20594044035677 -49 225185458269\
    72160;12174508786725 -51 22518545826971713;1365120199233 -49 22518545824882688;10658564190\
    5 -49 22518545824878656;1644017457565 -50 22518545824878600;630328619675 -48 2251854582487\
    8593;-254499055765 -51 22518545824878592;-9958082905069 -49 22518545824875520;16014977085\
    3 -48 22518545824875072;3206024573869 -50 22518545824875016;-4497952683287 -49 22518545824\
    875009;-68168246659851 -51 22518545824875008;128089767831 -46 22518545824874561;-492723436\
    3611 -49 22518545824874505;-8576414924427 -51 22518545822778368;6449430805807 -51 22518545\
    822777920;-183048723875 -48 22518545822777864;-12000266327677 -51 22518545822777857;-95535\
    7178753 -51 22518545822777856;11719862115187 -51 22518545822777353;-2861226503741 -49 2251\
    8545820681216;9753497522099 -51 22518545820680768;307571280977 -51 22518545820680712;-1097\
    02509805 -51 22518545820680705;-7458330512213 -49 22518545820680704;-607866629333 -49 2251\
    8545820680257;5965264616099 -50 22518545818591232;66786281387 -45 22518545818587200;-13197\
    20632367 -49 22518545818587144;31914471628261 -51 22518545818587137;-23635906640691 -51 22\
    518545818587136;17579928606869 -50 22518545818583105;-2256296139269 -51 22518545818583049;\
    -9968503486249 -51 22518545816494080;4188305075815 -49 22518545816489992;8698417836321 -5\
    1 22518545816489985;10899162768469 -51 22518545816489984;2004594817269 -50 225185458164858\
    97;5771212622547 -49 22518545814396928;2320467738967 -48 22518545814392896;-3525679440081 \
    -50 22518545814392840;2455407127975 -51 22518545814392833;-9608148402887 -51 2251854581439\
    2832;6872834127027 -50 22518545814388801;1925441770189 -51 22518545759863808;-22360188649\
    5 -48 22518545759863304;-23687058968445 -51 22518545759863297;15689900069821 -50 225185457\
    59863296;-170124635779 -51 22518545759862793;-3925404842135 -50 22518545751482368;47756701\
    65207 -50 22518545751478280;-11528814247825 -50 22518545751478273;17478710512601 -51 22518\
    545751478272;-14253805352385 -51 22518545751474185;-838298748277 -49 22518545747288064;-29\
    08840482441 -48 22518545747284032;-13267097289943 -51 22518545747283976;-1811165419689 -5\
    1 22518545747283969;-16909921980553 -51 22518545747283968;-13961673026999 -51 225185457472\
    79937;7666845773501 -51 22518545747279881;-9239176470259 -50 22518544082142208;-7498739593\
    71 -49 22518544082141704;-3724320759949 -51 22518544082141697;-10559760361671 -50 22518544\
    082141696;-14723114255779 -51 22518543813713920;-29745621011319 -51 22518543813710336;8547\
    85369609 -47 22518543813709832;-4828020962067 -49 22518543813709825;25064613955 -50 225185\
    43813709824;-17535982090437 -50 22518543813706752;-9854777626321 -51 22518543813706248;-13\
    077013886565 -51 22518543813706241;-52863040649645 -50 22518543813706240;-36574757529395 -\
    50 22518543813705737;10692222785851 -49 22518543811613184;7702508503859 -49 22518543811609\
    600;-991202065111 -47 22518543811609096;1163635286629 -46 22518543811609089;11548474832676\
    1 -51 22518543811609088;-18647701768487 -49 22518543811608585;2831907267731 -51 2251854380\
    5325312;243694621059697 -52 22518543805321728;169300306185 -48 22518543805321224;517767378\
    6293 -50 22518543805321217;48773428354117 -51 22518543805321216;-1431040770037 -47 2251854\
    3805317129;-5868850101005 -51 22518543679496192;-2903309210895 -50 22518543679492608;27966\
    23121027 -51 22518543679492160;-5794825039193 -51 22518543679492104;7274432715931 -50 2251\
    8543679492097;-5633442296365 -51 22518543679492096;2965668649377 -48 22518543679489024;108\
    48550917945 -51 22518543679488576;-3728533201869 -50 22518543679488520;-1380612882589 -47 \
    22518543679488513;1397853248323 -46 22518543679488512;-33163364601493 -50 2251854367948806\
    5;12683420250603 -51 22518543677399040;71298666412983 -50 22518543677395456;8098862235101 \
    -51 22518543677395008;-3495039599865 -51 22518543677394952;5745772537335 -51 2251854367739\
    4945;1417186756047 -47 22518543677394944;-12255659988337 -50 22518543677391872;11357040379\
    325 -51 22518543677391424;-3241181106457 -51 22518543677391368;-5665875284235 -49 22518543\
    677391361;-406103127609 -51 22518543677391360;-30972060634903 -49 22518543677390913;-44146\
    66472937 -49 22518543677390857;93399349339563 -50 22518543675298304;-13681840347509 -51 22\
    518543675294720;-4076020783101 -49 22518543675294272;-37093520651411 -51 22518543675294216\
    \x3b-30954537225 -49 22518543675294209;-11848550029579 -50 22518543675294208;-669373201251\
    5 -49 22518543675293705;-30139649452441 -50 22518543673201152;-27985837519959 -51 22518543\
    673197568;-4325316775217 -51 22518543673197120;-1032111115139 -51 22518543673197064;227605\
    9967451 -51 22518543673197057;9003117320633 -50 22518543673197056;-34014804831601 -50 2251\
    8543673196609;4489312304755 -51 22518543671107584;75089906039443 -50 22518543671104000;-27\
    869931173107 -51 22518543671103552;-1258920039455 -47 22518543671103496;11981869293593 -5\
    1 22518543671103489;3961148194647 -48 22518543671103488;-71904821341995 -51 22518543671099\
    457;-25022570747991 -51 22518543671099401;5433998352991 -49 22518543669010432;394843378881\
    725 -52 22518543669006848;33154038532975 -51 22518543669006344;33150250459 -51 22518543669\
    006337;-842693540837 -49 22518543669006336;-22604810480999 -51 22518543669002249;-14398413\
    97887 -48 22518543666913280;-57245881942177 -51 22518543666909696;-1514932807455 -51 22518\
    543666909248;1051293745749 -51 22518543666909192;-11173318564615 -50 22518543666909185;-17\
    8988164355 -50 22518543666909184;-25268133304811 -50 22518543666905153;-5226570226483 -51 \
    22518477443047424;-15872040551 -44 22518477443043392;670564573969 -50 22518477443043329;-7\
    1595103795441 -51 22518477443043328;-20594505642523 -49 22518477443039297;2082422903195 -4\
    9 22518477443039241;7502431984279 -50 22518477440950272;883944819011 -47 22518477440946688\
    \x3b-3886438342393 -50 22518477440946184;5118527518133 -51 22518477440946177;853839636438\
    1 -51 22518477440946176;-13183808102559 -51 22518477440942145;604390497833 -48 22518477306\
    732544;-1571479195513 -49 22518477306728960;-39190575795849 -51 22518477306728456;14297702\
    681 -47 22518477306728449;4147702512707 -48 22518477306728448;-32947746836635 -51 22518477\
    306724872;-49179160078951 -51 22518477306724417;-8591089492519 -50 22518477302530113;37851\
    17963497 -48 22518477174611968;-3803856797305 -51 22518477174608384;-3871902303857 -49 225\
    18477174607936;13145193265019 -51 22518477174607880;17431096167353 -51 22518477174607873;2\
    0721085651987 -49 22518477174607872;9920880557919 -50 22518477174604296;586810451591 -51 2\
    2518477174603785;12311931586887 -51 22518477172514816;3770645614817 -50 22518477172511232;\
    10366918927273 -51 22518477172510784;-26632037794683 -51 22518477172510728;-942850735295 -\
    51 22518477172510721;102151537128307 -51 22518477172510720;3906983446433 -49 2251847717250\
    7144;-4927234363611 -49 22518477172506689;-367337863265 -48 22518477172506633;-26912443873\
    795 -51 22518477168320512;2979784620959 -50 22518477168316928;-759745071495 -48 2251847716\
    8316480;-37634476734469 -51 22518477168316424;2125224876513 -50 22518477168316417;28001066\
    143729 -51 22518477168316416;1582877176127 -50 22518477168312840;11719862115187 -51 225184\
    77168312385;-25283868052005 -51 22518477166223360;1866378546473 -51 22518477166219328;-143\
    97688341795 -50 22518477166219265;-21226831299971 -51 22518477166219264;-2256296139269 -5\
    1 22518477166215233;3919047492219 -49 22518477166215177;-15126033920925 -49 22518477164126\
    208;610621087849 -49 22518477164122624;-6169304131239 -51 22518477164122176;-1686062105393\
    5 -50 22518477164122120;944578070979 -50 22518477164122113;-55053783990631 -51 22518477164\
    122112;401826095291 -46 22518477164118536;7533631745581 -50 22518477164118025;489046989523\
    9 -48 22518477040394240;-8176969215017 -51 22518477040390656;8418576368623 -50 22518477040\
    390208;-2502716781935 -51 22518477040390152;-1059514590677 -50 22518477040390145;142078780\
    02155 -50 22518477040390144;-325761242429 -50 22518477040386568;-8486100072741 -51 2251847\
    7040386113;-4054930762211 -51 22518477040386057;4578565975647 -51 22518477038297088;473534\
    9356801 -51 22518477038293504;-3017449865837 -51 22518477038293000;-4491476457059 -50 2251\
    8477038292993;37844610287309 -51 22518477038292992;389844987691 -48 22518477038289416;-609\
    7998315557 -51 22518477038288961;464877690807 -47 22518477034102784;-4637326993681 -51 225\
    18477034099200;-5621567495421 -51 22518477034098696;-6945598217213 -50 22518477034098689;-\
    2168020409567 -47 22518477034098688;-431118333401 -47 22518477034095112;-294691696405 -50 \
    22518477034094657;-1085416249151 -48 22518477032005632;5721393077863 -49 22518477032002048\
    \x3b13594395491715 -51 22518477032001600;-191500242045 -50 22518477032001544;595952253696\
    3 -49 22518477032001537;-48106620499725 -51 22518477032001536;2004594817269 -50 2251847703\
    1997960;-14253805352385 -51 22518477031997505;282333986239 -50 22518477031997449;-24295237\
    753931 -50 22518477029908480;-17558583553009 -51 22518477029904896;2760319774837 -51 22518\
    477029904448;-10887059481161 -51 22518477029904392;546343673277 -51 22518477029904385;6317\
    357389581 -49 22518477029904384;17579928606869 -50 22518477029900808;7666845773501 -51 225\
    18477029900353;3867338433641 -51 22518477029900297;7022387642307 -51 22518477027811328;180\
    92142814217 -51 22518477027807296;2990707252167 -50 22518477027807233;-3985393986341 -51 2\
    2518477027807232;-13961673026999 -51 22518477027803201;1306310179991 -51 22518477027803145\
    \x3b-3183894449005 -49 22518477025714176;-8398239807059 -51 22518477025710592;-62771625118\
    5 -47 22518477025710088;-4478189925359 -51 22518477025710081;-11569094353663 -50 225184770\
    25710080;6872834127027 -50 22518477025706504;1018676296219 -50 22518473215181320;-21171657\
    90501 -49 22518472946753536;-315866752151 -48 22518472946749952;48396965344171 -51 2251847\
    2946749504;4470812765461 -50 22518472946749448;-2808917692185 -50 22518472946749441;915629\
    80865023 -51 22518472946749440;-47563030029745 -51 22518472946746368;18753417485609 -51 22\
    518472946745920;-4414666472937 -49 22518472946745864;-277559733049 -46 22518472946745857;-\
    198786374756535 -51 22518472946745856;-12153150162785 -50 22518472946745409;-3531480157755\
    7 -51 22518472946745353;-3035202977099 -50 22518472944652800;-74051749831657 -51 225184729\
    44649216;-28105651708169 -51 22518472944648768;-39596422000861 -51 22518472944648705;-6012\
    5164147597 -50 22518472944648704;18987251952823 -51 22518472944648201;30460877579181 -51 2\
    2518472938364928;17426548871499 -51 22518472938361344;5649519009459 -50 22518472938360840;\
    29207128994623 -51 22518472938360833;10313469841995 -51 22518472938360832;120465788658273 \
    -51 22518472938357760;5257282871507 -50 22518472938357312;3423802355007 -51 22518472938357\
    249;190254287350097 -50 22518472938357248;-759272768537 -49 22518472938356745;302099770220\
    57 -50 22518472879644672;-16801741372131 -51 22518472879641088;119120429640957 -51 2251847\
    2879640640;1283134240809 -45 22518472879640584;-1352650588759 -49 22518472879640577;121449\
    874984045 -51 22518472879640576;15630653200955 -50 22518472879637000;-42898247556271 -51 2\
    2518472879636489;-154555781800927 -50 22518472877547520;-13639461736375 -49 22518472877543\
    936;-6693732012515 -49 22518472877543488;-119254069578149 -51 22518472877543432;-124441291\
    17709 -51 22518472877543425;-882752947508107 -51 22518472877543424;-1742858509641 -48 2251\
    8472877540352;269383791041 -48 22518472877539904;57368215501119 -50 22518472877539848;-251\
    37792377681 -51 22518472877539841;50113947797019 -51 22518472877539840;-12206516439177 -5\
    0 22518472877539337;-7504676652531 -50 22518472873349632;474463096865 -48 2251847287334604\
    8;15585798655961 -51 22518472873345600;9946542203381 -50 22518472873345544;-1546156995799\
    1 -51 22518472873345537;118909634965075 -51 22518472873345536;72803789630137 -50 225184728\
    71256064;-18600045911377 -51 22518472871252480;94791127515875 -51 22518472871252032;206258\
    2462893 -46 22518472871251976;2436828397723 -48 22518472871251969;85988555771093 -50 22518\
    472871251968;-42645976333723 -51 22518472871248896;-28284417753447 -51 22518472871248448;-\
    25022570747991 -51 22518472871248392;33734877560799 -51 22518472871248385;-73947830815327 \
    -51 22518472871248384;13141816067899 -51 22518472871247881;214906945318255 -51 22518472869\
    158912;171499899421 -45 22518472869155328;30885505094325 -49 22518472869154880;17138343245\
    8105 -51 22518472869154824;-407901911813 -51 22518472869154817;434283173850761 -51 2251847\
    2869154816;-1431040770037 -47 22518472869151240;6862899643813 -51 22518472869150729;105631\
    91432551 -50 22518472745423360;22571951276719 -50 22518472745419776;11773461434825 -51 225\
    18472745419328;48938323998573 -51 22518472745419272;-7019074026669 -50 22518472745419265;-\
    14591928461661 -51 22518472745419264;-2559395437609 -49 22518472745418761;21524162700811 -\
    51 22518472737038336;-53064231712891 -51 22518472737034752;138225633973257 -51 22518472737\
    034304;9220832300521 -50 22518472737034248;-2227211437847 -50 22518472737034241;8912433432\
    931 -49 22518472737034240;-134401228115095 -51 22518472737031168;-7192841723265 -49 225184\
    72737030720;-22604810480999 -51 22518472737030664;42635467658279 -51 22518472737030657;-66\
    911188986039 -49 22518472737030656;655089677735 -49 22518472737030153;10158902309049 -47 2\
    2518472734941184;36640924285607 -51 22518472734937600;571387101605 -46 22518472734937152;8\
    9535396647427 -51 22518472734937096;-5992225976361 -51 22518472734937089;193143443999839 -\
    51 22518472734937088;34357890030719 -51 22518472734934016;1839241278811 -51 22518472734933\
    568;-71904821341995 -51 22518472734933512;1534426611829 -51 22518472734933505;-10595694647\
    505 -49 22518472734933504;-7538997343551 -50 22518472734933001;2135427499301 -50 225184727\
    30743296;24726034513343 -51 22518472730739712;539912560605 -48 22518472730739264;-25268133\
    304811 -50 22518472730739208;-6347356675047 -51 22518472730739201;11447134935755 -50 22518\
    472730739200;1309931373739 -51 22518470725865984;27287352873393 -51 22518470725861896;4413\
    8911751133 -50 22518470723768384;-26015274808147 -50 22518470723764233;-50104561701475 -5\
    0 22518470721667081;-8721275012649 -51 22518443083309056;-3035285368151 -48 22518443083304\
    961;-68516479111433 -51 22518443083304960;2082422903195 -49 22518443083300873;-34003681388\
    01 -50 22518443081211904;107338945769 -47 22518443081207816;516700290131 -51 2251844308120\
    7809;-7927076059907 -50 22518443081207808;2460591482879 -48 22518442680655872;525467153020\
    3 -50 22518442680652288;3088690619001 -48 22518442680651784;1372252371151 -50 225184426806\
    51777;63763980649583 -51 22518442680651776;-367337863265 -48 22518442680648200;-4054930762\
    211 -51 22518442680647689;72766496857609 -51 22518442678558720;27852220093951 -51 22518442\
    678555136;-3662373368493 -51 22518442678554632;293628308541 -48 22518442678554625;19893632\
    671675 -48 22518442678554624;586810451591 -51 22518442678551048;-15343708483505 -50 225184\
    42672267264;709874024331 -49 22518442672263176;-2967640692081 -51 22518442672263169"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-40837\
    631224825 -51 22518442672263168;282333986239 -50 22518442672259081;-64133990514789 -51 225\
    18442668072960;-10775950661673 -49 22518442668068928;-14138121360995 -51 22518442668068865\
    \x3b-4764938312577 -47 22518442668068864;3919047492219 -49 22518442668065344;386733843364\
    1 -51 22518442668064833;1306310179991 -51 22518442668064777;-31965759881589 -51 2251844266\
    5975808;-6909907744981 -50 22518442665972224;-9330186202639 -51 22518442665971720;-5721524\
    386561 -50 22518442665971713;-24787027280783 -51 22518442665971712;7533631745581 -50 22518\
    442665968136;-6360676756837 -50 22518408585158656;-3783593174955 -51 22518408585155072;-12\
    15052720453 -48 22518408585154568;-29015910723441 -51 22518408585154561;-3901850111865 -4\
    9 22518408585154560;11641104137313 -50 22518408585150977;10394735261565 -50 22518408583061\
    504;101135442971 -50 22518408583057472;-5529754293095 -51 22518408583057409;4893918821863\
    3 -51 22518408583057408;-25556367197053 -50 22518408515952640;-10291126204217 -50 22518408\
    515948608;164199346165 -45 22518408515948552;-4068407244353 -49 22518408515948545;-2074175\
    8679791 -51 22518408515948544;3537590956501 -50 22518408515944513;22293058370165 -51 22518\
    408513855488;5702124642019 -51 22518408513851400;11925308845477 -51 22518408513851393;1132\
    8298277963 -49 22518408513851392;86603258578337 -52 22518408513847305;-1910754485955 -49 2\
    2518408320917504;-1185847451993 -49 22518408320913920;4403266650059 -49 22518408320913416;\
    206729217125 -45 22518408320913409;15745451743509 -50 22518408320913408;756781348783 -49 2\
    2518408320909321;12729976392501 -51 22518408314626048;-5897926959301 -51 22518408314622464\
    \x3b4407951399707 -50 22518408314622016;-31129428755633 -51 22518408314621960;-54525859132\
    93 -49 22518408314621953"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 13312).take 416) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows).drop 0).take 416 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 416
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 553
    (certificateNumeral% "438997181003825958313056770625483394145461663321035829783224117458016\
    1223528690506524290961332012630027102823752546140775425690522262240348910887880838334649\
    0298537782032320790686007895842622895670406865572348297987157283472384644635200117862894\
    772205801959343904761362955093580158097486350159397714395136")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 13312).take 416)
      (EN.Certificate.ReplayResidualRows.Merge02Part0235.rows.take 137) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice027



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-13636499573059 -49 22518408314621952\
    \x3b-589868381731 -51 22518408314618369;15107561446623 -50 22518408312528896;51861818965 -\
    49 22518408312525312;19522876517683 -51 22518408312524808;-8939852189 -51 2251840831252480\
    1;-15149787351941 -51 22518408312524800;19008307854651 -51 22518408312521217;-470827476906\
    7 -50 22518408312520713;-1016543005337 -47 22518408308334592;3002710920215 -49 22518408308\
    330560;106768492799 -48 22518408308330504;3715337606125 -51 22518408308330497;587843322720\
    97 -51 22518408308330496;3947833007833 -51 22518408308326465;34769893476083 -51 2251840830\
    8326409;-16476506162815 -51 22518408306237440;-15887176811051 -51 22518408306233856;-11993\
    209378095 -51 22518408306233352;-216260380769 -49 22518408306233345;-3274885805241 -47 225\
    18408306233344;80955521349995 -52 22518408306229761;6202716377351 -50 22518400066523144;-1\
    3183808102559 -51 22518400062328840;23663008751325 -51 22518399995224064;15855735905621 -5\
    0 22518399995220480;6735430853521 -51 22518399995220032;-6097998315557 -51 225183999952199\
    76;-9063613808409 -50 22518399995219969;92881173557909 -51 22518399995219968;319324699867\
    3 -51 22518399995216385;792330965619 -47 22518399993126912;-8601862324199 -51 225183999931\
    22880;-3429053460671 -48 22518399993122817;93965984112913 -51 22518399993122816;-718408544\
    0493 -48 22518399928115200;5560276434515 -50 22518399928111616;2203256116739 -50 225183999\
    28111168;-82201808408851 -51 22518399928111112;-29955106308031 -51 22518399928111105;-2887\
    3761894705 -50 22518399928111104;-11889523267691 -49 22518399928107521;-24567206035447 -5\
    0 22518399926018048;2428158331379 -48 22518399926014016;-4157987718481 -50 225183999260139\
    60;-61135072476953 -51 22518399926013953;-24034233694887 -50 22518399926013952;-1601150131\
    7131 -51 22518399926009921;-14751476822793 -51 22518399923920896;3227247107835 -50 2251839\
    9923916864;3176602730063 -50 22518399923916801;24525184168233 -51 22518399923916800;-17299\
    40852103 -47 22518399923912769;-5450938983417 -51 22518399730982912;-1930761645819 -51 225\
    18399730979328;-4339565695563 -51 22518399730978880;-396160175799 -49 22518399730978824;-5\
    477428023759 -50 22518399730978817;-33910234811501 -51 22518399730978816;-2010885836955 -4\
    9 22518399730974785;-1835239505669 -48 22518399726788608;-2697108361153 -50 22518399726785\
    024;1441822609105 -51 22518399726784576;-49179160078951 -51 22518399726784520;552056098705\
    7 -51 22518399726784513;539563324227 -47 22518399726784512;-28559729014321 -51 22518399726\
    780929;40689613639923 -51 22518399724691456;16292974896573 -51 22518399724687872;300882851\
    657 -51 22518399724687424;-294691696405 -50 22518399724687368;17493138627257 -51 225183997\
    24687361;33673051740283 -50 22518399724687360;-31508454619637 -51 22518399724683777;-66021\
    78932385 -49 22518399722594304;1645935348985 -50 22518399722590720;-3082370566001 -49 2251\
    8399722590272;-5250436965229 -48 22518399722590216;-5099070666863 -49 22518399722590209;-1\
    52418974898171 -51 22518399722590208;-18244494753657 -49 22518399722586625;-302599067607 -\
    45 22518399722586177;-5663303019079 -50 22518399718400000;22421979377321 -51 2251839971839\
    5968;-1116606704271 -49 22518399718395912;759844855833 -50 22518399718395905;613759465084\
    1 -50 22518399718395904;-3345556832843 -51 22518399718391873;-34031289738013 -51 225183997\
    16302848;12816897171123 -51 22518399716299264;1916360221603 -50 22518399716298816;-8591089\
    492519 -50 22518399716298760;-2107308145463 -50 22518399716298753;-14733203235255 -51 2251\
    8399716298752;-14876269048525 -50 22518399716295169;581314665721 -49 22518395905774080;160\
    07609504449 -51 22518395905770496;298883890377 -45 22518395905769992;52033592626585 -51 22\
    518395905769984;-308984235847 -47 22518395704447488;18987251952823 -51 22518395704447040;-\
    2571909202325 -50 22518395704443904;-5355668778213 -50 22518395704443456;-5040801481531 -4\
    9 22518395704443400;6838129532935 -49 22518395704443392;-5635984900271 -51 225183957002531\
    84;655089677735 -49 22518395700252680;-9685739915005 -50 22518395700249600;8457794569741 -\
    51 22518395700249096;106560762597949 -51 22518395700249089;-6528187823537 -49 225183957002\
    49088;611701373831 -49 22518395698156032;-759272768537 -49 22518395698155584;-108909201159\
    45 -51 22518395698152448;-6816054544879 -51 22518395698152000;-4631331243045 -50 225183956\
    98151944;10192270981891 -50 22518395698151936;865785686103 -48 22518395637338624;-12153150\
    162785 -50 22518395637338120;2042639509617 -50 22518395637335040;7736467275471 -50 2251839\
    5637334536;-38646277276565 -51 22518395637334528;7706351638101 -50 22518395631047168;-3531\
    4801577557 -51 22518395631046720;-2559395437609 -49 22518395631046664;-501279064131 -51 22\
    518395631043584;-6236046495411 -51 22518395631043136;-9705492819 -41 22518395631043080;-15\
    72292807827 -49 22518395631043073;7751737988953 -50 22518395631043072;868263841503 -44 225\
    18395628945921;410233122093 -51 22518395436012032;-12206516439177 -50 22518395436011528;65\
    396638291271 -51 22518395436008448;7388183447245 -51 22518395436007944;31097838822935 -48 \
    22518395436007936;-8056916717763 -48 22518395429720576;13141816067899 -51 2251839542972012\
    8;-7538997343551 -50 22518395429720072;-97904412326787 -51 22518395429716992;-27720963624\
    7 -47 22518395429716544;9503852469399 -50 22518395429716488;7893322716441 -49 225183954297\
    16481;-17039279295293 -48 22518395429716480;2743660262387 -50 22518395427623424;-428982475\
    56271 -51 22518395427622920;15102132633499 -50 22518395427619840;-1896427824249 -51 225183\
    95427619336;38805381529397 -50 22518395427619329;5631208497921 -50 22518395427619328;-4537\
    237871603 -47 22518395421331968;6862899643813 -51 22518395421331464;-45281464618625 -50 22\
    518395421328384;3672414707829 -51 22518395421327880;148352327946707 -52 22518395421327873;\
    -237494790798133 -51 22518395421327872;1426961642177 -49 22518270944870472;-2853450654282\
    3 -51 22518270944870409;191143226099027 -52 22518270944870408;-22774087478793 -51 22518270\
    942773313;28372700677667 -51 22518270942773312;6092672091319 -49 22518270942773249;-648988\
    19267821 -50 22518270938579016;-37465888456511 -50 22518270938578953;-86370410490375 -52 2\
    2518270938578952;-73782688785113 -51 22518270936481857;-3603484161769 -51 2251827093648185\
    6;-37139539246769 -52 22518270936481793;-9260755809499 -50 22518270869372993;-952959907478\
    9 -51 22518270869372992;-5844083907615 -50 22518270869372937;2278735845715 -51 22518270869\
    372929;200520275702991 -50 22518268797391360;205752991962255 -51 22518268797386824;3269724\
    5139103 -51 22518268797386761;150798004913869 -51 22518268797386760;10692222785851 -49 225\
    18268795294208;248759829715953 -51 22518268795289665;30422914598089 -51 22518268795289664;\
    82646088414785 -52 22518268795289601;855205832591983 -52 22518268791099904;59221514235663 \
    -51 22518268791095368;17722975550247 -50 22518268791095305;-20177126799133 -50 22518268791\
    095304;243694621059697 -52 22518268789002752;117324841465845 -50 22518268788998209;-226963\
    90137319 -51 22518268788998208;-15034414846193 -52 22518268788998145;-15261303348573 -50 2\
    2518133707251712;7609565336061 -51 22518133707248128;-598418817547 -48 22518133707247624;-\
    9622713031713 -49 22518133707247617;-3628552292319 -50 22518133707247616;11641104137313 -5\
    0 22518133707244033;11394282409399 -50 22518133705154560;7102339479307 -50 225181337051509\
    76;-1252166383323 -50 22518133705150528;774301455197 -49 22518133705150465;38958594443895 \
    -50 22518133705150464;-12651304368571 -49 22518133638045696;-1043786574933 -48 22518133638\
    042112;855938984721 -49 22518133638041664;4289708914285 -49 22518133638041608;-26343759930\
    303 -50 22518133638041601;-18514620970101 -50 22518133638041600;3537590956501 -50 22518133\
    638038017;-28534506542823 -51 22518133638037576;-1012660872863 -49 22518133638037569;41093\
    343660723 -52 22518133638037568;228540328693063 -52 22518133638037505;10017541641489 -49 2\
    2518133635948544;3515717080677 -49 22518133635944960;21357996714949 -51 22518133635944456;\
    9954887764639 -51 22518133635944449;7312434884847 -49 22518133635944448;86603258578337 -5\
    2 22518133635940865;-40987575370129 -50 22518133635940361;-3310284431101 -52 2251813363594\
    0360;-29849120661409 -52 22518133635940353;1681081929367 -48 22518133505925120;10562454650\
    93 -50 22518133505921536;-5056248138501 -50 22518133505921088;7466803664631 -50 2251813350\
    5921032;-1940809901563 -48 22518133505921025;39648520589131 -51 22518133505921024;75678134\
    8783 -49 22518133505917441;1426961642177 -49 22518133505917000;81197686563419 -51 22518133\
    505916992;3831383154807 -48 22518133505916937;28747852972189 -52 22518133505916936;1850387\
    799791 -50 22518133503827968;11666971077007 -51 22518133503824384;26103357925135 -51 22518\
    133503823936;3498598348207 -49 22518133503823873;-6744834078025 -50 22518133503823872;-227\
    74087478793 -51 22518133503819848;-2647155260221 -51 22518133503819841;206296084879373 -5\
    2 22518133503819840;6092672091319 -49 22518133503819784;7718571763365 -49 2251813350381977\
    7;-8355652152587 -51 22518133501730816;-2315942613665 -49 22518133501727232;1423896154932\
    5 -51 22518133501726784;1666742669437 -49 22518133501726728;6760383617525 -49 225181335017\
    26721;-32381375741399 -50 22518133501726720;-4708274769067 -50 22518133501723137;-37465888\
    456511 -50 22518133501722696;-74489013613785 -50 22518133501722689;2428062454191 -48 22518\
    133501722688;-51018860148647 -51 22518133501722633;-21463939527809 -52 22518133501722625;-\
    330280340907 -48 22518133499633664;-3913603667601 -50 22518133499630080;-5326053613893 -5\
    1 22518133499629576;56711171171 -45 22518133499629569;3136039956325 -51 22518133499629568;\
    34769893476083 -51 22518133499625985;-64898819267821 -50 22518133499625544;-6039190565883 \
    -50 22518133499625481;-86370410490375 -52 22518133499625480;1135888698321 -50 225181334975\
    36512;15481101229 -45 22518133497532928;7005519963835 -51 22518133497532480;-242466954278\
    5 -51 22518133497532417;-4934585548535 -49 22518133497532416;-73782688785113 -51 225181334\
    97528392;-48067616919267 -51 22518133497528385;2477777845265 -48 22518133497528384;-371395\
    39246769 -52 22518133497528328;-5947909873113 -52 22518133497528321;12907123489911 -51 225\
    18133436719104;-2887821870951 -48 22518133436715520;-1197981420209 -50 22518133436715072;-\
    14433011588867 -51 22518133436715016;15830859829903 -50 22518133436715009;486881822373 -4\
    7 22518133436715008;-589868381731 -51 22518133436711425;14924492167833 -51 225181334346219\
    52;-2108514312339 -51 22518133434618368;-3268426062803 -49 22518133434617864;833252921269\
    7 -51 22518133434617857;-6242419836895 -48 22518133434617856;19008307854651 -51 2251813343\
    4614273;-5844083907615 -50 22518133434613832;4396450261757 -50 22518133434613769;-95404421\
    283 -47 22518133434613768;-79392668836771 -52 22518133434613761;-3658704224933 -51 2251813\
    3430427648;22337939403675 -51 22518133430424064;13683788324041 -51 22518133430423616;73305\
    6580429 -49 22518133430423560;-5958800893613 -51 22518133430423553;-7601247321937 -50 2251\
    8133430423552;3947833007833 -51 22518133430419969;-9260755809499 -50 22518133430419528;-70\
    17781084619 -51 22518133430419521;-10527790774419 -51 22518133430419520;3843822941709 -51 \
    22518133430419465;2278735845715 -51 22518133430419464;-1621488251725 -50 22518133430419457\
    \x3b9941579456773 -51 22518133428330496;3555323233103 -51 22518133428326912;-309118849296\
    1 -49 22518133428326408;-6396903075207 -50 22518133428326401;-486946015295 -48 22518133428\
    326400;80955521349995 -52 22518133428322817;52926056737929 -50 22518131559764480;101867629\
    6219 -50 22518131557667328;236282911405199 -51 22518131490558464;32697245139103 -51 225181\
    31490553928;42685898227883 -50 22518131490553921;150686995684121 -52 22518131490553920;154\
    891585470817 -50 22518131490553857;-5725724720167 -49 22518131488456713;22681530410175 -5\
    0 22518131488456712;-279411340366239 -52 22518131488456705;192719650944947 -51 22518131358\
    437888;205752991962255 -51 22518131358433352;286843337868355 -52 22518131358433344;9905969\
    7934713 -51 22518131358433289;14752671959383 -52 22518131358433288;119120429640957 -51 225\
    18131356340736;248759829715953 -51 22518131356336200;272483728878957 -51 22518131356336193\
    \x3b563542421572953 -52 22518131356336192;82646088414785 -52 22518131356336136;12570640919\
    381 -48 22518131356336129;149671745346059 -50 22518131354243584;17722975550247 -50 2251813\
    1354239048;14906876314883 -49 22518131354239041;112450199769357 -52 22518131354239040;1007\
    3683812589 -51 22518131354238985;-192791247888037 -52 22518131354238977;43156998457281 -5\
    0 22518131352146432;59221514235663 -51 22518131352141896;-10638064309095 -50 2251813135214\
    1833;-20177126799133 -50 22518131352141832;30885505094325 -49 22518131350049280;1173248414\
    65845 -50 22518131350044744;30961711656897 -49 22518131350044737;-280181254859933 -52 2251\
    8131350044736;-15034414846193 -52 22518131350044680;-13684710174043 -50 22518131350044673;\
    9132470571195 -51 22518125050204672;16366423062087 -51 22518125050201088;-14884822609207 -\
    51 22518125050200640;1960227465417 -50 22518125050200584;-11889523267691 -49 2251812505020\
    0577;55014757085437 -51 22518125050200576;49188705637499 -51 22518125046013952;84814629061\
    73 -51 22518125046010368;-13631767157599 -51 22518125046009920;26079053347339 -51 22518125\
    046009857;35955264733593 -50 22518125046009856;-1729940852103 -47 22518125046006273;395451\
    6580283 -51 22518124915990528;-9019954039927 -50 22518124915986944;-7836056118991 -50 2251\
    8124915986496;-16011501317131 -51 22518124915986440;-11470383612149 -51 22518124915986433;\
    -28280811532349 -51 22518124915986432;-67218685629521 -51 22518124915983360;-991110018736\
    7 -51 22518124915982912;-462155629247 -48 22518124915982856;-2010885836955 -49 22518124915\
    982849;-4126451079283 -46 22518124915982848;1149445727623 -50 22518124913889792;-241003838\
    82101 -51 22518124913886208;-449956842125 -45 22518124913885760;20953698340759 -51 2251812\
    4913885704;-1955437170971 -46 22518124913885696;44536832037605 -51 22518124911796224;-9251\
    348035285 -51 22518124911792640;-1571364026833 -49 22518124911792192;3193246998673 -51 225\
    18124911792136;33579943321583 -51 22518124911792129;1231553396869 -51 22518124911792128;-2\
    3972203619933 -51 22518124911789056;-18384386645007 -51 22518124911788608;-19595313842541 \
    -51 22518124911788552;-302599067607 -45 22518124911788545;-2360139206753 -47 2251812491178\
    8544;11130313874023 -51 22518124907601920;-1156533265989 -49 22518124907598336;29099681199\
    05 -50 22518124907597888;-82515095915 -50 22518124907597825;-508067703453 -50 225181249075\
    97824;26778005853119 -51 22518124907594752;18098190131397 -51 22518124907594304;-246199024\
    7041 -48 22518124907594248;27874143969583 -50 22518124907594240;5889029227783 -49 22518124\
    844687360;10978409235941 -51 22518124844683776;32090668776651 -51 22518124844683328;-28559\
    729014321 -51 22518124844683272;-2703215367 -41 22518124844683265;-4070277817837 -50 22518\
    124844683264;2185777745679 -50 22518124844680192;2814819856497 -51 22518124844679744;10562\
    95880353 -48 22518124844679688;-18244494753657 -49 22518124844679681;24997754977591 -51 22\
    518124844679680;-467678154481 -47 22518124840493056;43658912715401 -51 22518124840489472;5\
    072373557085 -50 22518124840489024;-31508454619637 -51 22518124840488968;-919771350995 -4\
    8 22518124840488961;17117932291103 -51 22518124840488960;-3146275897051 -49 22518124840485\
    888;-9750174667207 -50 22518124840485440;19379277137921 -51 22518124840485384;-33455568328\
    43 -51 22518124840485377;-1007715812237 -49 22518124840485376;396601781467 -50 22518124838\
    392320;-3475971904635 -51 22518124838388736;-306944594397 -49 22518124838388288;-604902317\
    9923 -50 22518124838388232;-14876269048525 -50 22518124838388225;-4397108513165 -49 225181\
    24838388224;1309931373739 -51 22518122902721024;27287352873393 -51 22518122768503296;-2601\
    5274808147 -50 22518122766406144;44138911751133 -50 22518122764308992;-50104561701475 -50 \
    22518122760114688;11548485007393 -49 22518064985677824;414181422243 -47 22518064985673792;\
    3165475416849 -48 22518064985673729;50470935289601 -51 22518064985673728;5171541907827 -5\
    1 22518064985670208;59609145711155 -52 22518064985669760;24781384632841 -51 22518064985669\
    697;29934969392619 -51 22518064985669696;-21562883254655 -51 22518064985669641;23039440010\
    115 -50 22518064985669634;-8536496654719 -49 22518064985669633;220450463697575 -52 2251806\
    4985669632;-37287811858175 -51 22518064851460096;-3584756795295 -51 22518064851456064;-751\
    7810093383 -50 22518064851456008;6503704154649 -49 22518064851456001;-32244016767119 -49 2\
    2518064851456000;-9116935115783 -51 22518064851452480;-4008055164893 -50 22518064851452032\
    \x3b-9209970536939 -49 22518064851451976;15145009463379 -51 22518064851451969;-16933829700\
    925 -52 22518064851451968;-28163174666187 -50 22518064851451920;30849796652903 -51 2251806\
    4851451913;200985735043043 -52 22518064851451912;-25210264841007 -51 22518064851451906;300\
    14834045601 -50 22518064851451905;-33245731534217 -49 22518064851451904;-1013759126111 -5\
    1 22518064849362944;773467442609 -48 22518064849358912;-23062507750707 -51 225180648493588\
    49;-2781245419245 -51 22518064849358848;-4167723924627 -50 22518064849355328;-271690422646\
    55 -51 22518064849354880;-28507208764213 -50 22518064849354817;16305370067121 -50 22518064\
    849354816;29466509921183 -51 22518064849354761;-1007889172795 -49 22518064849354754"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "618128\
    819367 -48 22518064849354753;-221222178488989 -51 22518064849354752;32220341066651 -52 225\
    18064847265792;-1800780102941 -49 22518064847261760;-2211102291903 -49 22518064847261704;-\
    20354878788651 -51 22518064847261697;6365035638205 -50 22518064847261696;-19673641068659 -\
    51 22518064847258176;155656608733109 -52 22518064847257728;-6282097816151 -48 225180648472\
    57672;15464951232477 -51 22518064847257665;-172930453063437 -52 22518064847257664;11881610\
    7553067 -52 22518064847257616;562713022902493 -52 22518064847257609;119568667206307 -51 22\
    518064847257608;41960783081607 -51 22518064847257602;28424657246949 -51 22518064847257601;\
    773099436566045 -52 22518064847257600;-26233920347479 -51 22518064717242368;-822998698629\
    7 -50 22518064717238784;82018496611 -47 22518064717238336;-7460001773307 -50 2251806471723\
    8273;6323536881119 -51 22518064717238272;-3460542050243 -51 22518064717235200;44205077481\
    7 -49 22518064717234752;2594262569149 -50 22518064717234689;69023662278635 -52 22518064717\
    234688;156093013179 -51 22518064717234304;-176078740145 -51 22518064717234241;183498252549\
    57 -51 22518064717234240;-2631351148937 -51 22518064717234185;5341926755257 -50 2251806471\
    7234178;64367410694371 -51 22518064717234177;-57696872534767 -51 22518064717234176;1497840\
    9626085 -50 22518064713048064;-4024867437015 -51 22518064713044480;34080100888405 -51 2251\
    8064713044032;20418070818361 -51 22518064713043976;18408870330271 -51 22518064713043969;-1\
    01346848774255 -51 22518064713043968;-16073647857563 -50 22518064713040896;23714975777793 \
    -51 22518064713040448;-141362376450627 -51 22518064713040392;24725878975249 -51 2251806471\
    3040385;52083374742343 -51 22518064713040384;-10431601434705 -51 22518064713040000;-284569\
    67691647 -51 22518064713039944;-26812945191707 -51 22518064713039937;-54696912568765 -51 2\
    2518064713039936"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 13728).take 404) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows).drop 416).take 404 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 416 404 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 604
    (certificateNumeral% "118434446418052440472484835699269679339836167772851874590711767624358\
    5977332040173451413931548706450754944532007281144441578485134948475900925021683811177785\
    1606237093320430064954416470392863498566078935719002742115918392161469191668063106542110\
    4337067047156702750985203073241607733609716978261255680025509892")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 13728).take 404)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0235.rows.drop 137).take 200) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0117Slice028



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-8096667909753 -51 22518064713039888;2269\
    79270300199 -51 22518064713039881;30241349874807 -52 22518064713039880;-8233609980363 -50 2251\
    8064713039874;-11017677083097 -50 22518064713039873;-138194525006541 -51 22518064713039872;653\
    1677883605 -51 22518064710950912;172735659467 -49 22518064710946880;1880387313 -43 22518064710\
    946817;30136431578497 -51 22518064710946816;-13685242616031 -51 22518064710943296;-46208835816\
    19 -49 22518064710942848;51855248804161 -51 22518064710942785;47113823715039 -50 2251806471094\
    2784;86709202964661 -51 22518064710942729;-64381763107457 -51 22518064710942722;-794949031613\
    1 -48 22518064710942721;-471848534921 -46 22518064710942720;73025320685639 -52 225180647088537\
    60;31470956121491 -51 22518064708850176;1571401961591 -51 22518064708849728;3620392807963 -49 \
    22518064708849665;2133279737143 -51 22518064708849664;19926120261467 -50 22518064708846592;429\
    4677387987 -50 22518064708846144;-95264084313015 -51 22518064708846081;2154503950227 -49 22518\
    064708846080;66645242809965 -52 22518064708845696;-1784551135443 -47 22518064708845633;-567555\
    8579035 -48 22518064708845632;-3344351577003 -50 22518064708845577;182056560382509 -52 2251806\
    4708845570;50165185725485 -52 22518064708845569;210509732573259 -52 22518064708845568;86826384\
    1503 -44 22518060690706496;-1572292807827 -49 22518060556488768;42685898227883 -50 22518060556\
    485128;99059697934713 -51 22518060556485121;150686995684121 -52 22518060556485120;154891585470\
    817 -50 22518060556484616;106560762597949 -51 22518060554391616;10073683812589 -51 22518060554\
    387969;-5725724720167 -49 22518060552290824;22681530410175 -50 22518060552290816;-279411340366\
    239 -52 22518060552290312;38805381529397 -50 22518060422271040;272483728878957 -51 22518060422\
    267393;502696592376775 -52 22518060422267392;12570640919381 -48 22518060422266881;789332271644\
    1 -49 22518060418076736;14906876314883 -49 22518060418073096;-10638064309095 -50 2251806041807\
    3089;112450199769357 -52 22518060418073088;-192791247888037 -52 22518060418072584;148352327946\
    707 -52 22518060413882432;30961711656897 -49 22518060413878785;-234788474585295 -52 2251806041\
    3878784;-13684710174043 -50 22518060413878273;17432595263061 -49 22518030351204928;22736737696\
    9373 -51 22518030351204417;129719002601139 -52 22518030351204416;70936967932183 -51 2251803035\
    1204361;-12438938033281 -51 22518030351204353;550813149099945 -52 22518030349107713;2426916606\
    92433 -52 22518030349107712;17784076489615 -50 22518030349107201;-7925769663969 -50 1801453381\
    1437633;-147043431456969 -52 18014533811437570;-10650122109997 -51 18014533811437569;417472860\
    7577 -51 18014533803049984;6347018692409 -50 18014533803049480;1976895634421 -47 1801453380304\
    9473;38865109321243 -52 18014533803049472;43073727456261 -52 18014533803048976;177810475055 -4\
    6 18014533803048968;2100388629245 -49 18014533803048962;21298345574913 -52 18014533803048961;1\
    3335912510375 -51 18014533800952384;8810901786821 -51 18014533800951936;13353280267367 -51 180\
    14533800951872;1581405749817 -51 18014533800951810;-7925769663969 -50 18014465156973120;-31832\
    0176446523 -52 18014465156972672;8580374610827 -51 18014465156972617;-33949259178823 -52 18014\
    465156972616;-31135339724835 -50 18014465156972609;-7341155782785 -49 18014465156972608;-12975\
    19847611 -49 18014465156972554;42247056614195 -51 18014465156972553;-4380729429017 -47 1801446\
    5156972546;-13551581470247 -51 18014465156972545;-1018880442417 -47 18014465154875520;22856394\
    837237 -51 18014465154875465;-2649376300953 -51 18014465154875464;6271330698367 -52 1801446515\
    4875457;9392994403871 -51 18014465154875456;7514368253563 -51 18014465154875409;-4881947411930\
    9 -52 18014465154875408;-14324106662747 -51 18014465154875402;9367414805977 -51 18014465154875\
    401;78615243760215 -52 18014465154875400;-194021099781013 -52 18014465154875393;7703596985262\
    3 -52 18014465152779264;1976895634421 -47 18014465152778816;2078646008629 -48 1801446515277876\
    1;22591599635881 -52 18014465152778753;41720074330789 -52 18014465152778752;32114562119371 -5\
    2 18014465152778368;21298345574913 -52 18014465152778304;19217558300809 -49 18014465152778250;\
    33091431735499 -51 18014465152778249;8091380450251 -49 18014465152778242;-6054437655101 -52 18\
    014465152778241;5390558241703 -49 18014465150682112;65144486374971 -51 18014465150681609;39831\
    44040757 -52 18014465150681608;9848774986915 -51 18014465150681601;6406186503367 -51 180144651\
    50681600;13758380639665 -52 18014465150681216;53879406492225 -51 18014465150681105;17297162891\
    161 -50 18014465150681104;54175078410289 -51 18014465150681098;85224824325665 -50 180144651506\
    81097;-11732947591123 -51 18014465150681096;127004702478591 -52 18014465150681089;320430366255\
    11 -51 18014465083573248;6347018692409 -50 18014465083572800;12616674993327 -51 18014465083572\
    745;12775893416231 -52 18014465083572744;-1388550674225 -49 18014465083572737;-4033148604117 -\
    51 18014465083572736;46739243671011 -51 18014465083572352;177810475055 -46 18014465083572288;1\
    3862184402897 -51 18014465083572241;-41880830611357 -52 18014465083572240;18979395221613 -51 1\
    8014465083572234;12643922089579 -51 18014465083572233;-28647449500073 -52 18014465083572232;39\
    643883470057 -52 18014465083572226;21936210403559 -51 18014465083572225;13335912510375 -51 180\
    14465081475648;54008147939383 -52 18014465081475200;13353280267367 -51 18014465081475136;93286\
    35391971 -52 18014465081475074;-110667327160419 -51 18014463009488969;3282905665511 -50 180144\
    63009488968;-57916670561927 -50 18014463009488961;-199919426315335 -50 18014463009488906;-6600\
    4506439461 -50 18014463009488905;95398122483111 -52 18014463009488897;-27333433766463 -48 1801\
    4463005295680;-98285726377389 -50 18014463005295232;-98805356693053 -51 18014463005295169;-460\
    0533951459 -50 18014463005295168;-27107583837101 -49 18014463005295113;10246634957311 -50 1801\
    4463005295105;44419010440999 -51 18014463005295104;-43479914215895 -52 18014463005294657;-4070\
    91832156491 -52 18014463005294656;-280745573375897 -51 18014463005294602;-31415264319187 -48 1\
    8014463005294601;12139647199547 -52 18014463005294593;-41504902876513 -51 18014463003197961;17\
    6030582633217 -52 18014463003197960;13842980907749 -52 18014463003197512;-134334095404905 -51 \
    18014463003197457;-34458830892565 -50 18014463003197450;28974975753663 -49 18014463003197449;-\
    4629509900757 -48 18014463003197448;44156597438515 -51 18014463003197441;14807673016829 -49 18\
    014430929356288;4147564260295 -50 18014430929355784;25611673727537 -51 18014430929355777;20879\
    0655458125 -51 18014430929355776;2252015672313 -49 18014430929355336;97108742669153 -52 180144\
    30929355280;-20034945729273 -51 18014430929355273;85720966842501 -51 18014430929355272;3672866\
    8617573 -51 18014430929355266;-7665751054233 -51 18014430929355265;794550576127245 -52 1801443\
    0929355264;11842073767443 -52 18014430929354768;-68267092958587 -51 18014430862247424;-6771716\
    356673 -48 18014430862246920;-14228898858217 -50 18014430862246913;-576455330296637 -51 180144\
    30862246912;-11996867140305 -51 18014430862246472;-22804864607007 -51 18014430862246416;-77624\
    91859101 -49 18014430862246409;-40826796237661 -51 18014430862246408;22019860777397 -51 180144\
    30862246402;-939493446211053 -52 18014430862246401;-609843188480751 -51 18014430862246400;1386\
    5404863691 -51 18014430862245905;-17417943065871 -49 18014430862245904;4090860051781 -49 18014\
    430862245898;-9988691930603 -49 18014430862245897;-100456973270839 -51 18014430862245896;15310\
    4043995673 -52 18014430862245889;79687590753521 -51 18014430860150272;1512260092145 -48 180144\
    30860149768;49522223988953 -50 18014430860149761;197817368181437 -51 18014430860149760;-375559\
    982573 -50 18014430860149320;12898387598663 -50 18014430860149264;8364409425545 -49 1801443086\
    0149257;-41483703872997 -52 18014430860149256;116021087085875 -52 18014430860149250;5462886549\
    33843 -52 18014430860149249;349001732653731 -51 18014430860149248;19106663313427 -50 180144308\
    60148753;60182185458339 -51 18014430860148746;116954394958035 -51 18014430860148745;-264093417\
    16161 -52 18014430860148744;-4969010121065 -52 18014430860148737;-13506373459959 -48 180144307\
    28029696;-11521985896847 -49 18014430728029248;3250914292447 -50 18014430728029192;-9224728122\
    081 -49 18014430728029185;-150592078138745 -50 18014430728029184;-5855492127969 -49 1801443072\
    8028800;4125879330137 -50 18014430728028744;7686589102889 -50 18014430728028737;-3114964476393\
    59 -52 18014430728028736;411997993397 -51 18014430728028688;-3750852702873 -51 180144307280286\
    81;38325524772643 -51 18014430728028680;1812046927023 -50 18014430728028674;-89281425464577 -5\
    1 18014430728028673;-115384488677661 -50 18014430728028672;20019486041559 -50 1801443072802828\
    9;-1540008116075 -50 18014430728028288;8635444176813 -51 18014430728028226;-319116006661 -46 1\
    8014430728028225;108667139954013 -52 18014430728028224;-15330809525689 -51 18014430728028176;-\
    332036325816773 -52 18014430728028161;94629234639823 -51 18014430725932544;39874174222087 -51 \
    18014430725932096;-280638749853 -50 18014430725932040;122358753740287 -51 18014430725932033;93\
    876724688173 -49 18014430725932032;917235327993 -47 18014430725931648;-7488243266755 -51 18014\
    430725931592;24973707114515 -49 18014430725931585;11850719985261 -51 18014430725931584;-157264\
    50765035 -51 18014430725931536;-7089294622909 -51 18014430725931529;-160748989752259 -52 18014\
    430725931528;23425320226187 -51 18014430725931522;13807150261783 -47 18014430725931521;2802811\
    6541445 -49 18014430725931520;45387156417163 -50 18014430725931137;81456895271083 -52 18014430\
    725931136;774712876633 -45 18014430725931074;14055604525141 -48 18014430725931073;57901420672\
    7 -48 18014430725931072;5343507779319 -51 18014430725931025;6845813872345 -50 1801443072593102\
    4;-6733863221393 -51 18014430725931018;12639277757807 -51 18014430725931017;1628473954623 -48 \
    18014430725931016;-44729236656787 -51 18014430725931009;14545799281017 -51 18014430723835392;8\
    745872274829 -51 18014430723834888;427232989557 -46 18014430723834881;35414433751541 -51 18014\
    430723834880;-29364280809091 -51 18014430723834440;-1626941258189 -51 18014430723834384;-20916\
    9180541 -49 18014430723834377;102939037689739 -52 18014430723834376;6773920426285 -51 18014430\
    723834370;113264750338887 -52 18014430723834369;-23123999570315 -50 18014430723834368;23184734\
    464409 -51 18014430723833873;-14922670607935 -52 18014430723833872;2112902569197 -48 180144307\
    23833866;-27573642042057 -51 18014430723833865;-35070238771431 -51 18014430723833864;519760564\
    47191 -51 18014430723833857;124825968621177 -52 18014430721738240;16580988287337 -50 180144307\
    21737792;-8050152833385 -50 18014430721737736;8336013095599 -50 18014430721737729;124351480199\
    1 -46 18014430721737728;35245828588457 -51 18014430721737344;11445298289477 -51 18014430721737\
    288;1376897142965 -48 18014430721737281;2958791677373 -52 18014430721737280;60804539059285 -5\
    2 18014430721737232;1008577918319 -50 18014430721737225;3398045334729 -51 18014430721737224;11\
    377909120961 -50 18014430721737218;34544164934073 -51 18014430721737217;230672229798403 -52 18\
    014430721737216;980902971233 -46 18014430721736833;-6139615147905 -50 18014430721736832;284639\
    12248371 -51 18014430721736770;-10942669050275 -50 18014430721736769;-13848151465167 -52 18014\
    430721736768;17539091330547 -52 18014430721736720;27468544705569 -52 18014430721736705;-684710\
    93901593 -50 18014426567279169;-32015888466183 -51 18014426567279168;-65546148640309 -51 18014\
    426567278721;-7162626719657 -46 18014426567278664;-78894688675445 -50 18014426567278658;-96436\
    127815645 -49 18014426567278657;-751722387765585 -52 18014426567278656;340148697858911 -52 180\
    14426567278593;-40552102578049 -51 18014426565182017;-31566469309401 -52 18014426565182016;403\
    74363361319 -51 18014426565181953;-132743873610201 -51 18014426565181569;28103548418713 -51 18\
    014426565181506;-146636139148619 -51 18014426565181505;-155887521262221 -51 18014426565181504;\
    -27067331775807 -50 18014426565181441;-14860522925153 -50 18014426430964744;-9763699909087 -5\
    1 18014426430964296;-33738893989269 -50 18014426430964289;-290365954895715 -52 180144264309642\
    88;-53462030201809 -50 18014426430964240;81885032889023 -51 18014426430964232;25751310688297 -\
    49 18014426430964225;36437958357397 -49 18014426430964224;-67359675637659 -50 1801442643096384\
    1;-46794696938501 -51 18014426430963784;-1594658509951 -45 18014426430963778;-11742249723397 -\
    49 18014426430963777;437134218905075 -52 18014426430963776;-882501030105671 -52 18014426430963\
    720;352562497406695 -52 18014426430963713;16990043956413 -51 18014426426769985;15438872007774\
    5 -51 18014426426769984;-4648507009831 -47 18014426426769537;-13197212516725 -52 1801442642676\
    9480;9622492173215 -50 18014426426769474;202894983350509 -51 18014426426769473;-8569599106765\
    5 -51 18014426426769472;64950445375833 -51 18014426426769409;-112074142210523 -50 180144135439\
    65256;-110833968364821 -51 18014413543965193;63854361867789 -52 18014413543965192;569925565960\
    69 -52 18014413543965185;-4984770016415 -51 18014413543965184;-41134550861219 -48 180144135439\
    64752;-730454366032085 -51 18014413543964744;-28615789824335 -51 18014413543964689;-8940108427\
    939 -50 18014413543964688;-31628633084653 -51 18014413543964682;-336039925765025 -51 180144135\
    43964681;-869212156108717 -52 18014413543964680;11681703032499 -50 18014413543964673;-32875904\
    099301 -51 18014413541868097;-53492291479151 -51 18014413541868096;-2074695165921 -50 18014413\
    541868033;30753677859019 -52 18014413541868032;-140206002306937 -51 18014413541867649;-2851420\
    0622161 -49 18014413541867648;-74250842827311 -51 18014413541867586;289600971340061 -52 180144\
    13541867585;283911327104381 -52 18014413541867584;-16768848515705 -51 18014413541867522;-14333\
    0953771401 -51 18014413541867521;-31236240604101 -51 13510813916594368;-40739354983527 -50 135\
    10813916594305;-48537298490281 -50 13510813916594304;-476666158171 -50 13510813916594242;10504\
    051795515 -51 13510813916594241;-6149570575705 -49 13510813916594240;-32988363469881 -52 13510\
    813916594186;28543383632879 -51 13510813916594179;-127673271497769 -51 13510813916594178;91444\
    192695 -46 13510813916594177;-3152426430271 -52 13510813914497104;-845480598627 -50 1351081391\
    4497096;-1098622695363 -50 13510813914497048;1825525779009 -49 13510813914497041;1067277818983\
    29 -50 13510813914497040;5887496933709 -51 13510813914497034;3896570941513 -49 135108139144970\
    32;6880730063603 -51 13510813914497027;41429750215753 -51 13510813914497026;5337190448107 -51 \
    13510805326659721;-10945303313873 -49 13510805326659713;18919494089725 -51 13510805326659712;4\
    3431792420295 -50 13510805326659658;-362438952383877 -52 13510805326659657;-30145905443717 -5\
    1 13510805326659650;145005176100645 -51 13510805326659649;-15038457922191 -50 1351080532665964\
    8;20987750213257 -49 13510805326659602;3236089708567 -46 13510805326659595;-25497736345179 -5\
    1 13510805326659594;-306487807842609 -51 13510805326659593;358993324684531 -52 135108053266595\
    86;-227972084589743 -51 13510805326659585;155078349530243 -52 13510805324562569;16383418066059\
    5 -52 13510805324562568;59441117098967 -52 13510805324562561;-1677541596127 -51 13510805324562\
    560;10738253911135 -48 13510805324562513;102573383073665 -52 13510805324562512;71305793501547 \
    -51 13510805324562506;347829399230439 -51 13510805324562505;-91481679976237 -50 13510805324562\
    504;-5555108602533 -51 13510805324562498;162988084769419 -52 13510805324562497;2715101902715 -\
    50 13510805324562496;126296025410129 -51 13510805324562457;35664949041163 -51 1351080532456245\
    0;137798388793245 -51 13510805324562449;-182671660415973 -52 13510805324562448;19373361935598\
    9 -52 13510805324562443;107222351608345 -51 13510805324562442;44357210466999 -47 1351080532456\
    2441;112312595319999 -52 13510805324562440;-62552639162631 -52 13510805324562434;7763015496162\
    47 -52 13510805324562433;37055407704853 -51 9007201402224658;46128416341497 -51 90072014022246\
    51;7067766579791 -50 9007201402224650;-8044416343889 -51 9007201402224649;15055896933539 -52 9\
    007201402224643;-21795661671609 -51 9007201402224642;43673529064359 -52 9007201402224641"
theorem prefixPageLength : rows.length = 427 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 14132).take 305) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.rows).drop 308).take 305 := by
  have h := PrefixCheckMain.two 308 305 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0234Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0234Slice028.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 592
    (certificateNumeral% "117552751320021443377842043578771337114839057958865477592041388897710\
    3418473578308910571973991663314573822249082997353013336465432644801655517753994171521680\
    3612867112534826846424797279656428307358931342034637583161045224868114426797404642171252\
    68005847592")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0234.rows.drop 14132).take 305)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0235.rows.drop 337).take 287) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0117Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 1024).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002
end
end
