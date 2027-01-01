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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0231
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0233
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge03Part0116Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0001Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0001Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0001Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0001Slice001.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice002.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 1024).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice003.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 1536).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice004.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 2048).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice005.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 2560).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice006.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 3072).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice007.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 3584).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice008.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 4096).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice009.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 4608).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice010.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice010.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 5120).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice011.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 5632).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice012.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 6144).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice013.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 6656).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice014.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 7168).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice014
end
end

/- ENReplay.Coefficients.Merge03Part0116Slice015 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 7680).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 8192).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 8704).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice018.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 9216).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice019.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 9728).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice020.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 10240).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice021.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 10752).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge07Part0000Slice022.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 11264).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice023



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-2199623793395 -48 2614283;3053384375\
    4401 -51 2614280;-8424276684745 -47 2614278;4270184811803 -49 2614276;3556431826043 -50 26\
    14275;8231642298699 -51 2614272;127060600143301 -52 2613512;-28092031640401 -50 2613448;15\
    8362654869125 -52 2613447;-28126292583835 -50 2613384;-43604488809525 -50 2613382;-1995303\
    885375 -51 2613381;190865228927689 -52 2613380;-8386824415799 -48 2613352;-303593944333 -4\
    4 2613350;6887112248083 -47 2613348;78940617226015 -51 2613347;90028306425563 -51 2612488;\
    -7198542239239 -51 2612424;32062985263809 -52 2612423;11834352831971 -51 2612360;-32829286\
    88531 -49 2612358;11366497094467 -50 2612357;82753958093179 -51 2612356;-1829589463291 -4\
    9 2612264;6776916709615 -51 2612263;816889595271 -49 2612260;43375855002285 -52 2612258;29\
    683649009051 -51 2612232;-799011506565 -51 2612230;23395673058511 -51 2612228;-12000794784\
    759 -51 2612225;40185593110679 -52 2612224;-26076998859935 -51 2611467;2021879097123 -49 2\
    611403;-1571278120021 -49 2611400;-52218528185743 -51 2611399;-9568505059141 -51 2611398;1\
    0357153211781 -50 2611339;-58748649907617 -51 2611336;34067010788259 -49 2611334;407151499\
    7205 -48 2611333;-15512272321317 -51 2611332;1844056708519 -49 2611243;-15720970520671 -5\
    1 2611240;91985101523005 -51 2611239;1926955400071 -49 2611238;37319177988783 -51 2611236;\
    856368531849 -50 2611234;10259543838119 -50 2611233;3907297302868343188297 -77 2608395;179\
    7974062191636281587 -77 2608392;-13016872972160618013683 -77 2608363;-5244283923689525241\
    7 -74 2608360;-5012353156999893135 -70 2608359;-1094790893227826930437 -77 2608328;9164183\
    9138923003305 -75 2608327;-14887919838250794467335 -77 2608267;2243600738007825308239 -77 \
    2608264;-13470093857505147840155 -77 2608263;-1091842874413776307633 -76 2608262;-74949697\
    2236575183423 -75 2608261;-17576781603635618367 -70 2608260;235139229850546157371 -76 2608\
    168;-952813464658416798313 -76 2608167;-2144769690991134959559 -76 2608164;-54362289668670\
    82074295 -77 2608139;-234165958057227657305 -72 2608136;-112368819503023148603 -75 2608135\
    \x3b972780055895280812159 -77 2608134;-8855851946447278424553 -76 2608132;3132356322502684\
    517697 -77 2608129;-99126214923336297885 -73 2608128;-59611649042493 -50 2607371;-41270219\
    22331 -50 2607336;65072122160377 -50 2607307;-106778253406137 -51 2607304;6733039378735 -4\
    9 2607303;7558420930971 -47 2607302;32411069963223 -51 2607243;-11653772212731 -48 2607240\
    \x3b-9817775453339 -51 2607239;-14799951141221 -51 2607238;2451614024327 -46 2607237;-4507\
    26672303 -49 2607236;245107069373 -51 2607147;-10201596126255 -50 2607144;-3659594102039 -\
    49 2607143;-12654455652679 -49 2607142;82487155531395 -51 2607140;10311624795589 -49 26071\
    37;699257940791322955251 -75 2606347;395560695064066631159142760333 -103 2606344;-85397256\
    8499552960911 -77 2606283;275393474127250089271296953371 -101 2606280;74309542788470646449\
    8017804237 -104 2606279;-343419520189040357035 -74 2606278;-3597911237173429430257 -77 260\
    6219;5036390866128239759789093739 -97 2606216;91111243681341941243283851281 -101 2606214;1\
    14988597997374860046192574343 -102 2606213;62526111267780606090721002459 -102 2606212;1351\
    182293875646395847 -77 2606091;1768371133960218349756048675 -100 2606088;27868147057849224\
    4074792669093 -102 2606086;-363705131116515144022260886091 -103 2606084;116163756190632822\
    8549593466919 -104 2606080;-1041898474838975481306799512907 -103 2487659;56738308201068253\
    24575 -77 2487563;391236705259112649033181344721 -103 2487499;176461884910449233183 -76 24\
    87496;1000204804176031638951 -76 2487494;1338818579238217891052009159389 -103 2487435;1415\
    147732451629925627 -76 2487432;158175213327057160801896400173 -102 2487430;205887831522890\
    4102172328262775 -103 2487429;-155030550651777087960797865327 -100 2487428;-60789252469958\
    042113108050401 -103 2487403;2535118683971950325699 -77 2487400;-6373145827856563393915321\
    89493 -103 2487398;363743453320831723476023179229 -103 2487396;6530460757469015795 -70 248\
    7395;149674604684930754702106700263 -101 2487371;786579074017336717503 -77 2487368;1034472\
    82780993686405272405897 -101 2487366;-571419787012233585921538836427 -103 2487364;86702718\
    102046195449730226421 -101 2487363;-66890099055055942537498409403 -101 2487362;17002753199\
    3961118543033787301 -102 2487307;-271440468365917590651 -77 2487304;-174908137022774103566\
    7 -77 2487302;827518844390640223922840816057 -103 2487300;59708999114801930538940449439 -1\
    02 2487299;-310624617978836821721571980441 -102 2487298;-911391553171891260119 -76 2487296\
    \x3b4671971345599373065053 -76 2486539;82719822773798599625 -76 2486536;267225588052252271\
    2003 -76 2486472;-14222573552996773941353 -76 2486408;1102859942951468059363 -73 2486406;3\
    01694006740999017387 -74 2486405;2672168282271484038865 -76 2486404;1307609023346084702653\
    5 -76 2486347;-433236606701454062509 -74 2486344;-841476826670291688145 -74 2486342;-37011\
    832870399625561241 -77 2486340;907149693510941070619 -75 2486339;12810661727017554330525 -\
    77 2486338;-918303127669014595301 -77 2481419;-405012984648530496799 -75 2481416;259951485\
    0494812268419 -77 2481352;3582024930354455459969 -77 2481291;-901704678102855935163 -75 24\
    81288;2859630190640246397485 -77 2481286;-6115206108027605024737 -77 2481285;5815304396283\
    438275001 -77 2481284;-858478174032323658331 -75 2481227;-6633691586410354817693 -77 24812\
    24;1188752051317076506935 -77 2481222;-205921849425937477025 -73 2481220;-4810726415497187\
    11341 -77 2481218;3182180011239179417963 -77 2481192;1614393364500873776493 -76 2481188;32\
    4966308847290579 -65 2481186;1525303980156430748715 -77 2481163;5853690962665183441233 -7\
    7 2481160;301575059238728214939 -75 2481158;-1725840962347140696425 -76 2481156;-126745514\
    1734576955529 -77 2481154;-39749793249006988995 -76 2481153;137383562507332580479 -74 2481\
    152;-367077074577 -46 2480395;-9995296437299 -51 2480331;40752313981393 -51 2480328;-62103\
    799147877 -50 2480326;42083153165539 -51 2480267;58793778147151 -51 2480264;3242811096424\
    7 -51 2480262;19788848051013 -51 2480261;-28651245485837 -51 2480260;30601419727713 -51 24\
    80200;1796682646967 -50 2480198;-10004255406103 -51 2480196;30629975191835 -51 2480171;184\
    602126597 -45 2480168;17780979376791 -50 2480166;9875253197457 -50 2480164;-3146626508543 \
    -51 2480162;1284494865641 -47 2480161;-1879782303291041509381127739029 -103 2479371;-16634\
    88543171244768207824334937 -103 2479368;-2693970684257644299331686113417 -103 2479307;2455\
    1939577360088024628013555 -103 2479304;-78931475827791149931507078663 -100 2479302;-191912\
    0460080052315931413422543 -102 2479243;-409926904133055137373666679599 -102 2479240;886357\
    448671716145429908230587 -103 2479238;-1224694247854891956042931361489 -103 2479237;791749\
    042931416908591538782377 -103 2479236;-5452254492396284850105 -77 2479179;-258804511440889\
    2564199256673173 -103 2479176;-481945252410097126440969211211 -102 2479174;-20667948018841\
    39116826295570071 -103 2479172;-7382622057128065466521 -77 2479170;-5377707683416218623141\
    47404841 -101 2479115;-10989518099871912908650323231 -98 2479112;-138292583712280907959104\
    2512971 -103 2479110;-15864025570755267186773220943 -101 2479108;-107088687464200042741585\
    8813997 -103 2479106;-410208668402372488356609484951 -102 2479104;92335645777675 -51 24753\
    71;-1332827389037601394895 -77 2475275;2306183101813013243863 -75 2475272;-179068292798025\
    7104973 -75 2475211;-2031411496917819455835 -75 2475208;1880638598687797088491 -76 2475206\
    \x3b-23331583614739307153117 -77 2475147;494149926986272151453 -75 2475144;-35792791253394\
    43130825 -75 2475142;8829699485245080764969 -76 2475141;-8263709360086142108173 -77 247514\
    0;-6324049227298225007527 -76 2475019;-675823927340669783715 -74 2475016;-8932407805831102\
    21031 -74 2475014;-1876590252375279550661 -74 2475012;6090258015735611821305 -77 2475008;1\
    099922323518694420379 -77 2415883;153231251555952740777838636771 -101 2415880;-11465446617\
    2448064281 -74 2415755;-257314182871945200394646186699 -103 2415752;-670063812219525769088\
    4791529 -100 2415749;593934903069397475637107966503 -103 2415748;1090479280677048141199 -7\
    7 2415659;-106123300807422622720005460525 -103 2415656;-456036495610365925404080066545 -10\
    3 2415652;361204284552439751787287378889 -103 2415650;2031026975724521507227 -76 2415649;1\
    417530699703017567897 -77 2415627;-106948375601971534775302446899 -103 2415624;-6110595319\
    59673598993933575297 -103 2415620;194933183183999486991717808823 -102 2415617;509906991793\
    918021917417132373 -104 2415616;3832689639437293144427 -77 2411787;-332329830090044630127 \
    -75 2411784;-3459577070199821437301 -74 2411656;3546196417713000432023 -77 2411653;-123656\
    9602228677473057 -74 2411652;11676954782662671633935 -77 2411531;1620580305792322755497 -7\
    7 2411528;13313102405219410294173 -77 2411524;1661288538460299796533 -77 2411521;-58342254\
    28814566834839 -77 2411520;16933037174265274487 -70 2354411;236990120833510535229 -75 2354\
    407;-172442806134091865735 -77 2354375;98654472706410698441 -73 2354279;616672394716155034\
    7 -71 2354278;-547832569552210170053 -76 2354276;1046016969713911080049 -77 2354275;758484\
    910414316631189 -77 2354187;-21322191732165816353 -73 2354183;554375781483402855557 -77 23\
    54182;-484916175714131041097 -77 2354179;-532173630469861526985 -75 2354177;-3784810850409\
    67868937 -77 2354176;269514930054862666603 -76 2352331;160018351069264904201 -77 2352327;-\
    2983287788754240212307 -77 2352326;4891838012451747619955 -77 2352235;59260652111604994789\
    57 -76 2352230;-801276051085471241701 -76 2352228;-1263703069859270082667 -76 2352227;-252\
    442009810468328267 -77 2352139;-1000832069128447931965 -77 2352134;2435172721470870864775 \
    -77 2352131;25064941019775393693 -76 2352128;3789619791212587703251914228487 -104 522439;9\
    82000167435440179826535436645 -104 522438;-345326024231410365248920206075 -103 522374;-383\
    173071502132116399666589721 -103 522373;2939026403234859729105362531781 -104 522372;-22190\
    44045567812517868094341909 -103 522279;28758228340712408019699466539 -102 522278;-19108383\
    5721978425632657838971 -101 522276;978718452349877179436897899871 -103 522274;279051274021\
    68381748128463595 -100 522273;90028306425563 -51 515336;-7198542239239 -51 515272;32062985\
    263809 -52 515271;11834352831971 -51 515208;-3282928688531 -49 515206;11366497094467 -50 5\
    15205;82753958093179 -51 515204;-1829589463291 -49 515112;6776916709615 -51 515111;8168895\
    95271 -49 515108;43375855002285 -52 515106;29683649009051 -51 515080;-799011506565 -51 515\
    078;23395673058511 -51 515076;-12000794784759 -51 515073;40185593110679 -52 515072;-256292\
    3570352469291033 -77 514248;-5558488425691358698187 -77 514247;-33787941336830383319 -73 5\
    14246;5921803320691284690963 -76 514184;2062120526946830352621 -75 514182;-895051821356489\
    0051417 -77 514181;5381918825478472787049 -77 514180;-505885618129528662151 -75 514088;886\
    571687562774468129 -73 514087;982624651681791861955 -77 514086;-1105037965485597945171 -7\
    7 514084;618145890262518168549 -75 514082;-1006662257244392325805 -76 514081;-127367550911\
    64254651923 -77 511111;-261426227294281011479 -73 511109;762181695449814913093 -77 511108;\
    -2578928493659399866669 -77 511015;-1305172305106294354385 -76 511012;-1233520831950738024\
    4219 -77 510980;951341734315226838413 -76 510977;264145264523053090145 -76 510976;-4360448\
    8809525 -50 510087;154372047098375 -52 510085;190865228927689 -52 510084;-47556305021147 -\
    50 509991;-8386824415799 -48 509990;27004866344263 -50 509988;284941834595331 -52 509985;4\
    01913302524792989478178042833 -103 260295;-481694857658565740298139966795 -103 260294;1587\
    20184140371188733345807393 -103 260198;162360376409259128016360176917 -101 260196;-9854288\
    4917435676679322396015 -100 260195;428378076905312010048899183287 -102 260135;204302096424\
    63398099300133351 -101 260134;2449690926794113536781978987 -95 260131;-2265417702183372388\
    95536174233 -102 260130;-4372866066791244962342713787 -101 260129;144058986035206185313 -7\
    5 257255;491000996379927074759 -76 257223;-204958258472678157079 -74 257127;14928527369687\
    50384121 -77 257126;-4096948021915790230959 -76 257124;2782455999143279195457 -77 257123;1\
    198445803501376350487 -76 257063;611028912002765858791 -75 257059;578591271806520712897 -7\
    5 257031;28256114271846730091 -72 257030;-140252103527161874209 -77 257027;348909887390582\
    676875 -77 257025;144272585838425113371 -75 257024;2069920075234936955653 -76 256199;-1249\
    686418594660469315 -77 256198;331638377405083832553 -77 256103;1699939301166802090849 -77 \
    256102;6877287308922685736045 -77 256100;-8206873650703958753811 -77 256099;55583375994870\
    41839 -75 256039;2610923056217644957 -74 256038;114155214607189725927 -75 256035;425443615\
    970717180925 -76 256033;-42252689973080739012371518849 -101 255175;56780298376448200429831\
    9484765 -103 255174;562634946680148418461691457007 -103 255078;436128668313529053598245740\
    683 -104 255076;107509805354793867239564501857 -103 255075;-38734097235197734507480412865 \
    -103 254982;111159935217864858429599945039 -100 254979;581754824341037413666830551261 -10\
    4 254976;64142166831472526842774548195 -101 128198;17851447608447899159800633441 -100 1280\
    70;-12037275895049555733723444151 -99 128067;631461000844966181956814717479 -103 128066;-1\
    09148110786354729998725373747 -103 128006;-146136417173714340226681220883 -103 128002;2993\
    33675552967557371084656981 -104 128000;4287683581965 -50 27036989542891584;18849494371317 \
    -51 27036989540794880;752521176507 -46 27036989540794432;-181636518953 -51 270369894065771\
    52;-7285925639 -46 27036989406576704;30915320769349 -52 27036989402382400;566240244735 -5\
    1 27036989006021120;-11378551715253 -51 27036989006020672;-176268468177 -49 27036989003923\
    968;-186997604491 -46 27036989003923520;2421136339119 -49 27036988999729664;706249280705 -\
    50 27036988999729216;1774966118715 -49 27036988997632064;46019541284881 -52 27036988995535\
    360;39573945842555 -52 27036988995534912;14220969597341 -51 27036988871803392;-47569236742\
    9 -47 27036988871802944;7696489297505 -51 27036988869706240;-131319295145 -45 270369888697\
    05792;-912125692945 -50 27036988865511936;-1813391775521 -51 27036988865511488;-2195218174\
    087 -50 27036988863414784;-10262933904025 -50 27036988863414336;-3793659768533 -50 2703698\
    8861317632;-1038409995141 -49 27036988861317184;-5798704025559 -51 27036988859220032;34125\
    122197073 -52 27036988857123328;33861273067579 -52 27036988857122880;4287683581965 -50 270\
    36987395407936;18849494371317 -51 27036987393311232;752521176507 -46 27036987393310784;-18\
    1636518953 -51 27036987259093504;-7285925639 -46 27036987259093056;30915320769349 -52 2703\
    6987254898752;566240244735 -51 27036986858537472;-11378551715253 -51 27036986858537024;-17\
    6268468177 -49 27036986856440320;-186997604491 -46 27036986856439872;2421136339119 -49 270\
    36986852246016;706249280705 -50 27036986852245568;1774966118715 -49 27036986850148416;4601\
    9541284881 -52 27036986848051712;39573945842555 -52 27036986848051264;14220969597341 -51 2\
    7036986724319744;-475692367429 -47 27036986724319296;7696489297505 -51 27036986722222592;-\
    131319295145 -45 27036986722222144;-912125692945 -50 27036986718028288;-1813391775521 -51 \
    27036986718027840;-2195218174087 -50 27036986715931136;-10262933904025 -50 270369867159306\
    88;-3793659768533 -50 27036986713833984;-1038409995141 -49 27036986713833536;-579870402555\
    9 -51 27036986711736384;34125122197073 -52 27036986709639680;33861273067579 -52 2703698670\
    9639232;-461892060157 -48 27036852171047424;58898033271 -51 27036852171046920;531689242437\
    9 -51 27036851902615552;-755781211131 -49 27036851902611968;86701286049 -46 27036851902611\
    520;-22741725103571 -51 27036851902611464;1150861569343 -47 27036851900514816;757772402667\
    3 -50 27036851900514312;2040237718147 -50 27036851894226944;1627524625807 -47 270368518942\
    22856;-198245747131 -50 27036851835506688;7876722960911 -51 27036851835503104;48776896126\
    1 -46 27036851835502656;-857891314629 -51 27036851835502600;-6390873131189 -50 27036851833\
    409536;-11809534611117 -51 27036851833405952;-10633771712331 -51 27036851833405504;-119179\
    2953707 -50 27036851833405448;13123015161091 -51 27036851829211648;-20079711617633 -51 270\
    36851829211144;-2740102815313 -50 27036851827118080;-11645640630209 -50 27036851827113992;\
    9321461565879 -50 27036851825020928;1088372841309 -51 27036851825016840;7503055494245 -50 \
    27036851701285376;1384256510973 -49 27036851701284872;-575438518699 -51 27036851692900352;\
    486382239945 -48 27036851692896264;9813784079121 -51 27036851690803200;-17644107049 -46 27\
    036851690799112;3029621639021 -51 27036851634176512;-3111925372599 -49 27036851634176008;-\
    1015058363459 -50 27036851625791488;586034161069 -51 27036851625787904;2596225963217 -49 2\
    7036851625787456;-9998057368775 -51 27036851625787400;7386781221937 -51 27036851623694336;\
    8033440172125 -50 27036851623690752;-4139799352759 -50 27036851623690304;1028949156385 -5\
    1 27036851623690248;1807453575333 -50 27036851619496448;-4452443830521 -51 270368516194959\
    44;4925948801113 -51 27036851499962368;3680335953803 -51 27036851499958784;819919927297 -4\
    9 27036851499958336;154266824161 -49 27036851499958280;-5111118053455 -51 2703685149786521\
    6;-3957494067831 -51 27036851497861632;-5180720919351 -51 27036851497861184;-1842328820917\
    9 -51 27036851497861128;-8259309127031 -51 27036851493670912;-507783982163 -50 27036851493\
    667328;-12403184489779 -51 27036851493666880;-570665752453 -50 27036851493666824"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "328457417\
    9941 -50 27036851491573760;7322804938633 -50 27036851491570176;2496023080885 -50 270368514\
    91569728;-2046045193509 -51 27036851491569672;434370855677 -46 27036851489476608;443098818\
    7235 -50 27036851489473024;1062781349515 -47 27036851489472576;-10533745370981 -51 2703685\
    1489472520;1413846262269 -48 27036851485282304;-3540045049867 -50 27036851485278720;-46873\
    37116145 -51 27036851485278272;-21853169617 -49 27036851485278216;-3945094901721 -51 27036\
    851365744640;1844766199919 -49 27036851365740552;1279630330201 -48 27036851363647488;-1554\
    4725983383 -51 27036851363643400;-7103361178057 -51 27036851359453184;2990475101335 -50 27\
    036851359449096;77681331845 -51 27036851357356032;-1186210170649 -51 27036851357351944;-38\
    69543396041 -49 27036851355258880;-1315501187347 -50 27036851355254792;1818002071345 -51 2\
    7036851351064576;547425069663 -48 27036851351060488"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 11776).take 378) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows).drop 0).take 378 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 378 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "126344245792700922456785440141805220968171062590877002859623375490401\
    2819568991606714582038434770896769602645424097553064918278030692394524287343160027002880\
    21195880210030102990744245249967321356222574804176144917878649646306645")
    (EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.take 134)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 11776).take 378) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice024



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-755781211131 -49 27036847808974848;3\
    029679882949 -51 27036847808970816;86701286049 -46 27036847808970753;-461892060157 -48 270\
    36847806906368;-6504534031651 -51 27036847806874112;-2855162738583 -50 27036847806873664;5\
    8898033271 -51 27036847806873601;7876722960911 -51 27036847672688640;-1926492255145 -49 27\
    036847672656384;305916292591 -45 27036847672655936;487768961261 -46 27036847672655873;-101\
    7148682685 -50 27036847668461632;-6390873131189 -50 27036847339241472;3029621639021 -51 27\
    036847339212800;-9413261326509 -51 27036847339209216;-8794187153229 -51 27036847339208768;\
    -3111925372599 -49 27036847339208712;-1191792953707 -50 27036847339208705;-198245747131 -5\
    0 27036847337144320;586034161069 -51 27036847337115648;-2282649472605 -48 2703684733711206\
    4;14344161579727 -50 27036847337111616;2596225963217 -49 27036847337111560;-857891314629 -\
    51 27036847337111553;13123015161091 -51 27036847332950016;8033440172125 -50 27036847332921\
    344;-2459054524481 -47 27036847332917760;127006511357 -45 27036847332917312;-413979935275\
    9 -50 27036847332917256;-20079711617633 -51 27036847332917249;7386781221937 -51 2703684732\
    8727040;-24650130670717 -51 27036847328723008;1028949156385 -51 27036847328722945;93214615\
    65879 -50 27036847322464256;1088372841309 -51 27036847322431489;1150861569343 -47 27036847\
    272132608;3680335953803 -51 27036847272103936;194641120971 -49 27036847272100352;102672825\
    06147 -50 27036847272099904;819919927297 -49 27036847272099848;7577724026673 -50 270368472\
    72099841;5316892424379 -51 27036847270035456;7322804938633 -50 27036847270006784;197280882\
    331 -51 27036847270003200;-13602842607489 -50 27036847270002752;2496023080885 -50 27036847\
    270002696;-22741725103571 -51 27036847270002689;-11809534611117 -51 27036847265841152;4430\
    988187235 -50 27036847265812480;-3868791075525 -51 27036847265808896;-20067608892585 -51 2\
    7036847265808448;1062781349515 -47 27036847265808392;-10633771712331 -51 27036847265808385\
    \x3b-3957494067831 -51 27036847263715328;-6173141425393 -50 27036847263711296;-51807209193\
    51 -51 27036847263711233;-1015058363459 -50 27036847261646848;-507783982163 -50 2703684726\
    1618176;-1958462669357 -48 27036847261614592;37767270835131 -51 27036847261614144;-1240318\
    4489779 -51 27036847261614088;-9998057368775 -51 27036847261614081;-2740102815313 -50 2703\
    6847255355392;-11645640630209 -50 27036847255322625;2040237718147 -50 27036847253258240;16\
    27524625807 -47 27036847253225473;4925948801113 -51 27036847204995072;2041189728969 -51 27\
    036847204991488;-12309341457447 -51 27036847204991040;154266824161 -49 27036847204990984;7\
    503055494245 -50 27036847202926592;-5111118053455 -51 27036847202897920;-295069325283 -46 \
    27036847202894336;14500430890757 -51 27036847202893888;-18423288209179 -51 270368472028938\
    32;1384256510973 -49 27036847202893825;-8259309127031 -51 27036847198703616;-1266175362658\
    9 -51 27036847198700032;1917425148061 -48 27036847198699584;-570665752453 -50 270368471986\
    99528;-3540045049867 -50 27036847196635136;3284574179941 -50 27036847196606464;82790514028\
    23 -51 27036847196602880;-2006556902639 -51 27036847196602432;-2046045193509 -51 270368471\
    96602376;-4687337116145 -51 27036847196602369;1807453575333 -50 27036847194537984;43437085\
    5677 -46 27036847194509312;1681378487939 -51 27036847194505728;-19882464920121 -51 2703684\
    7194505280;-10533745370981 -51 27036847194505224;-4452443830521 -51 27036847194505217;1413\
    846262269 -48 27036847190315008;2592477380683 -50 27036847190310976;-21853169617 -49 27036\
    847190310913;9813784079121 -51 27036847188246528;-17644107049 -46 27036847188213761;-57543\
    8518699 -51 27036847186149376;486382239945 -48 27036847186116609;-3945094901721 -51 270368\
    47068708864;1279630330201 -48 27036847068680192;-15544725983383 -51 27036847068676104;1844\
    766199919 -49 27036847068676097;-7103361178057 -51 27036847064485888;2990475101335 -50 270\
    36847064481793;-3869543396041 -49 27036847054028800;-1315501187347 -50 27036847053996033;7\
    7681331845 -51 27036847051931648;-1186210170649 -51 27036847051898881;1818002071345 -51 27\
    036847049834496;547425069663 -48 27036847049801729;-24650130670717 -51 27036845181239360;-\
    1951028479053 -47 27036845181239297;-1017148682685 -50 27036845174947841;-6173141425393 -5\
    0 27036845055410184;5058212481701 -51 27036845055410177;-3868791075525 -51 270368450470256\
    64;-14338326036675 -50 27036845047021632;-20067608892585 -51 27036845047021576;-3865941419\
    285 -50 27036845047021569;-452319005077 -49 27036845042831360;8214634644315 -51 2703684504\
    2827328;-18926633812155 -51 27036845042827265;1908358040977 -49 27036845040762880;-1958462\
    669357 -48 27036845040734208;14344161579727 -50 27036845040730624;-2282649472605 -48 27036\
    845040730176;37767270835131 -51 27036845040730120;6916889099235 -51 27036845040730113;-123\
    09341457447 -51 27036845038665728;194641120971 -49 27036845038633472;10267282506147 -50 27\
    036845038632968;2041189728969 -51 27036845038632961;-6504534031651 -51 27036845036535872;-\
    2855162738583 -50 27036845036535809;-15554687107319 -51 27036783109734912;-32168393228153 \
    -50 27036783109734408;-19734774046805 -51 27036783109734401;-12257603049725 -51 2703678310\
    7641344;7633727188117 -51 27036783107637312;-5958176847691 -51 27036783107637249;489952220\
    005 -49 27036783105540104;8363460586415 -51 27036783105540097;-18762397588215 -50 27036782\
    644170752;185044316611 -50 27036782644167168;-14884589702785 -51 27036782644166720;1301478\
    7862083 -52 27036782644166664;-1502911511135 -51 27036782644166657;-10418598597105 -51 270\
    36782639976448;-9774181047 -44 27036782639972416;18057206622149 -51 27036782639972353;-131\
    27131354649 -51 27036782635782144;-6418487424385 -51 27036782635778560;1337529688967 -48 2\
    7036782635778112;-2845415094009 -51 27036782635778056;64678936154409 -52 27036782635778049\
    \x3b10838389125629 -52 27034515574624256;9013333382821 -52 27034515574620224;867913366016\
    9 -52 27034515570429952;9374905147265 -52 27034515570426368;-21168827208233 -52 2703451550\
    3321088;10751070667503 -52 27034515503317504;-1386154835491 -50 27034515436212224;12222513\
    46497 -48 27034515436208640;-469949450855 -52 27034515436208192;-7809927113105 -51 2703451\
    5434115072;1085494760675 -50 27034515434111040;7399883278107 -51 27034515432017920;6786344\
    458531 -51 27034515432013888;-12013660481803 -52 27034515239079936;-6425392459379 -51 2703\
    4515239076352;6084931409729 -52 27034515239075904;2548607957285 -51 27034515234885632;-815\
    4859301109 -52 27034515234882048;-3360997452803 -52 27034515232788480;-1014719649541 -50 2\
    7034515232784896;-23232725467837 -52 27034515230691328;7107589993553 -51 27034515230687744\
    \x3b57691221107 -51 27034515230687296;2323372957153 -52 27034515226497024;4946496195707 -5\
    2 27034515226492992;-982373025075 -52 27034515224399872;8220793595919 -52 2703451522439628\
    8;-207705091273 -45 27034515167776768;10127668611063 -52 27034515167773184;-5989728028663 \
    -52 27034515167772736;10453680388575 -51 27034515165679616;15264006565987 -52 270345151656\
    75584;-6387443621751 -52 27034515163582464;5983176161079 -51 27034515163578432;-1543650492\
    9507 -51 27034515157291008;5749879369339 -52 27034515157287424;-11459904350097 -52 2703451\
    5157286976;-946644383499 -51 27034515100667904;7585813998445 -52 27034515100664320;-380704\
    3111327 -52 27034515100663872;-5411660918861 -52 27034515098570752;-3519856763379 -50 2703\
    4515098566720;779615586373 -50 27034515096473600;-73398522017 -46 27034515096469568;-14211\
    297575401 -52 27034515090182144;-4827765110399 -52 27034515090178560;-1289287850143 -49 27\
    034515090178112;6579010549205 -51 27034514970644480;-611574050329 -49 27034514970640896;-1\
    329094178069 -52 27034514966450176;11593275312637 -52 27034514966446592;4937667995589 -52 \
    27034514964353024;1104381133481 -52 27034514964349440;-7798788534835 -52 27034514962255872\
    \x3b1361462453083 -52 27034514962252288;6554779726439 -52 27034514958061568;-612635451957\
    5 -52 27034514958057984;7816700360361 -51 27034514955964416;-4365539230769 -52 27034514955\
    960832;-534246227799 -51 27034514899341312;1087431852275 -51 27034514899337728;-9035983661\
    97 -51 27034514899337280;-2483968222797 -50 27034514897244160;-13512007088757 -52 27034514\
    897240128;-11892508301889 -52 27034514895147008;-7199047072085 -52 27034514895142976;-1431\
    8184191331 -52 27034514888855552;3026282352337 -52 27034514888851968;516073249517 -48 2703\
    4514888851520;5319808510511 -48 27034513427169280;2614675498103 -52 27034513427140608;4326\
    219421397 -52 27034513427136576;35812093700507 -52 27034513427136513;-1955640792637 -52 27\
    034513422946304;6880434527277 -52 27034513422942720;-1171796613903 -52 27034513355837440;-\
    835020792173 -52 27034513355833856;4459296090379 -51 27034513288757248;-8399973898149 -51 \
    27034513288728576;10460983852433 -52 27034513288724992;1185055122137 -52 27034513288724544\
    \x3b-1040775442925 -49 27034513288724481;3221160453831 -51 27034513286631424;357370128979\
    9 -52 27034513286627392;18756018114819 -52 27034513284562944;-6612488651479 -52 2703451328\
    4534272;3631303737761 -51 27034513284530240;21288352618303 -52 27034513284530177;-38911411\
    643477 -51 27034513091624960;5927752446687 -52 27034513091596288;-2804238711009 -51 270345\
    13091592704;9882908770047 -52 27034513091592256;-2745954778835 -50 27034513091592193;26485\
    981752399 -52 27034513087401984;503807922441 -47 27034513087398400;14439214642819 -52 2703\
    4513085304832;1032842804173 -51 27034513085301248;-8682917320103 -51 27034513083236352;191\
    9211986599 -49 27034513083207680;-1385668517739 -52 27034513083204096;-1603211525599 -51 2\
    7034513083203648;11529399583723 -51 27034513083203585;64640677767563 -52 27034513079042048\
    \x3b12262310030677 -51 27034513079013376;-827684626725 -52 27034513079009344;2972579447417\
    5 -50 27034513079009281;11120115658709 -51 27034513076916224;12945345425161 -52 2703451307\
    6912640;-17414312351683 -50 27034513020321792;-72759375995487 -52 27034513020293120;738625\
    088933 -48 27034513020289536;-15615065058361 -52 27034513020289088;-319003295591 -51 27034\
    513020289025;7663071416595 -52 27034513018195968;-14457425978843 -52 27034513018191936;-20\
    80701611743 -50 27034513016127488;-5595642950521 -51 27034513016098816;-1938418523239 -51 \
    27034513016094784;-6972081760713 -51 27034513016094721;4409038764903 -48 27034513009836032\
    \x3b-113692624371 -48 27034513009807360;15637363040753 -52 27034513009803776;559052183283 \
    -49 27034513009803328;-3524244872301 -50 27034513009803265;12641153318919 -50 270345130077\
    38880;30597900258279 -51 27034513007706113;3093492530833 -51 27034512953212928;56720581189\
    29 -52 27034512953184256;2426795862207 -49 27034512953180672;231931423301 -48 270345129531\
    80224;1017847958361 -49 27034512953180161;-16470031453695 -52 27034512951087104;-829114781\
    1385 -52 27034512951083072;-1717955382131 -50 27034512949018624;15169894042701 -52 2703451\
    2948989952;10931763190843 -52 27034512948985920;-348504301577 -47 27034512948985857;396210\
    6632409 -50 27034512942727168;3611342025 -50 27034512942698496;-1396743504823 -49 27034512\
    942694912;185545082681 -50 27034512942694464;-7532717307039 -49 27034512942694401;82692076\
    54759 -50 27034512940630016;-9647654542861 -50 27034512940597249;37134254047853 -52 270345\
    12938532864;63470487129115 -52 27034512938500097;-21584434853005 -51 27034512823189504;105\
    4682958259 -50 27034512823160832;-19482376172321 -52 27034512823157248;-1219580021687 -49 \
    27034512823156737;4408401818355 -51 27034512818966528;748232584941 -52 27034512818962944;2\
    095731065795 -50 27034512816869376;-1134019080697 -52 27034512816865792;472181220115 -51 2\
    7034512814800896;5698118459549 -51 27034512814772224;15332975402987 -52 27034512814768640;\
    1046500588391 -51 27034512814768129;28745605820065 -51 27034512810606592;1944317813565 -5\
    1 27034512810577920;20113134405 -48 27034512810574336;3205366403681 -50 27034512810573825;\
    -139965107995 -52 27034512808480768;11091377910715 -51 27034512808477184;9785212739141 -5\
    1 27034512806412288;4045432116617 -50 27034512806379521;7069317396471 -51 2703451280431513\
    6;854908384681 -51 27034512804282369;44781552699489 -52 27034512802217984;18269193276769 -\
    52 27034512802185217;812316318285 -51 27034507118907392;-2991456526241 -52 270345071189033\
    04;7107127390517 -51 27034506917609472;49162521605 -48 27034506917580800;9013333382821 -5\
    2 27034506917577216;-9733088410691 -52 27034506917576768;-6495960412797 -52 27034506917576\
    712;-21168827208233 -52 27034506913386496;10751070667503 -52 27034506913382912;86791336601\
    69 -52 27034506911318016;9374905147265 -52 27034506911285760;-9405041268995 -52 2703450658\
    2065152;-144908587771 -46 27034506582036480;-3229838739759 -51 27034506582032896;-71349322\
    81067 -52 27034506582032448;-8640138211399 -52 27034506582032392;-9373785809093 -51 270345\
    06577870848;-15325208001765 -52 27034506577842176;14469647653763 -52 27034506577838592;284\
    2240399425 -51 27034506577838144;-4253335500083 -52 27034506577838088;1707727430869 -52 27\
    034506575773696;12203570411769 -51 27034506575745024;34820028109939 -52 27034506575741440;\
    6863340272041 -51 27034506575740992;-4010398213647 -50 27034506575740936;-5597626975377 -5\
    1 27034506573647872;5983176161079 -51 27034506573644288;5203951817941 -51 2703450657364378\
    4;18248138406567 -52 27034506565287936;6786344458531 -51 27034506565255680;2359718930111 -\
    52 27034506565255176;-23307407917335 -52 27034506514956288;-14302397396593 -52 27034506514\
    927616;-3807043111327 -52 27034506514924032;9238649622061 -51 27034506514923584;-594135325\
    1905 -51 27034506514923528;56764315265 -48 27034506510761984;4474097369597 -52 27034506510\
    733312;7585813998445 -52 27034506510729728;-114876305297 -45 27034506510729280;36592393447\
    7 -47 27034506510729224;-3235714098241 -51 27034506508664832;533978454261 -50 270345065086\
    36160;-7994495643787 -52 27034506508632576;-11111600367251 -52 27034506508632128;646594645\
    1943 -52 27034506508632072;-25154831725875 -52 27034506506567680;-4770221154231 -52 270345\
    06506539008;-16157409759185 -52 27034506506535424;-3900298821839 -52 27034506506534976;-35\
    23635446235 -52 27034506506534920;788399889511 -49 27034506502344704;-1289287850143 -49 27\
    034506502341120;-20753778223359 -52 27034506502340616;-8047888093 -41 27034506498179072;57\
    691221107 -51 27034506498146816;3442266485899 -52 27034506498146312;3573471466095 -51 2703\
    4506496081920;6943951904773 -51 27034506496049160;-550502538637 -49 27034506380738560;6579\
    010549205 -51 27034506380709888;-8871688660695 -51 27034506380706304;19512289021 -48 27034\
    506380705800;-3360997452803 -52 27034506376544256;-1329094178069 -52 27034506376515584;753\
    4396714473 -52 27034506376512000;2548607957285 -51 27034506374447104;4937667995589 -52 270\
    34506374418432;-1762619541907 -50 27034506374414848;-4014404379221 -50 27034506372349952;-\
    7798788534835 -52 27034506372321280;3555670911211 -51 27034506372317696;-2535793019345 -5\
    2 27034506372317192;-20128434301707 -52 27034506368155648;6554779726439 -52 27034506368126\
    976;-5477059814987 -51 27034506368123392;-1210247960571 -51 27034506368122888;781670036036\
    1 -51 27034506366029824;-4365539230769 -52 27034506366026240;-10553386871421 -51 270345063\
    63961344;7107589993553 -51 27034506363929088;-3841937226559 -52 27034506363928584;71222072\
    9827 -50 27034506361864192;4946496195707 -52 27034506361831936;1258627463725 -49 270345063\
    61831432;-982373025075 -52 27034506357669888;8220793595919 -52 27034506357637632;124720254\
    74159 -52 27034506313601024;-903598366197 -51 27034506313597440;-2058586381127 -52 2703450\
    6313596936;1769212404881 -52 27034506307338240;-8930926714793 -51 27034506307309568;-11337\
    143384207 -52 27034506307305984;-5659049991631 -52 27034506307305536;-365085509061 -49 270\
    34506307305480;-3356412161581 -50 27034506296852480;-7199047072085 -52 27034506296820224;9\
    16212172585 -50 27034506296819720;-8075193205777 -52 27034506294755328;516073249517 -48 27\
    034506294723072;5410185492495 -52 27034506294722568;-9706197738857 -52 27034506290561024;3\
    026282352337 -52 27034506290528768;951618728649 -50 27034506290528264;-2675377174127 -52 2\
    7034504971419656;2614675498103 -52 27034504770125824;-1979566700383 -48 27034504770097152;\
    4326219421397 -52 27034504770093568;-17278921923409 -52 27034504770093120;-305991679067 -4\
    8 27034504770093064;3536157961867 -52 27034504770093057;-1171796613903 -52 270345047659028\
    48;-835020792173 -52 27034504765899264;-1955640792637 -52 27034504763834368;6880434527277 \
    -52 27034504763802112;-14990233317577 -52 27034504434581504;-138418829463253 -52 270345044\
    34552832;-450937810507 -47 27034504434549248;-772117153981 -49 27034504434548800;-23015656\
    343371 -50 27034504434548744;-6973897899711 -51 27034504434548737;-9812035328197 -51 27034\
    504430387200;-50983832239073 -52 27034504430358528;15391702712727 -52 27034504430354944;84\
    5299170407 -50 27034504430354496;-42481234721173 -51 27034504430354440;-1226087184347 -50 \
    27034504430354433;-10398460660809 -52 27034504428290048;28733634009637 -52 270345044282613\
    76;-1998221063205 -51 27034504428257792;-10418598597105 -51 27034504428257344;48889485030\
    9 -48 27034504428257288;251618538421 -47 27034504428257281;3025718490103 -50 2703450442616\
    4224;-1938418523239 -51 27034504426160640;-692226067355 -48 27034504426160129;361184114490\
    1 -50 27034504417804288;-4868496519917 -51 27034504417775616;3631303737761 -51 27034504417\
    772032;1463105634053 -50 27034504417771521;-6908450714997 -50 27034504367472640"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "1133031280\
    599 -52 27034504367443968;231931423301 -48 27034504367440384;4126097991349 -49 27034504367\
    439936;-12257603049725 -51 27034504367439880;7712166852953 -50 27034504367439873;571639159\
    091 -48 27034504363278336;2269513419165 -51 27034504363249664;2426795862207 -49 2703450436\
    3246080;-22018044923759 -52 27034504363245632;-8975340785889 -52 27034504363245576;-128038\
    07431489 -52 27034504363245569;-727247455917 -50 27034504361181184;-49012027272505 -52 270\
    34504361152512;795880479331 -51 27034504361148928;2765256976481 -52 27034504361148480;-264\
    7657630801 -52 27034504361148424;-30083660918801 -51 27034504361148417;31177803295625 -52 \
    27034504359084032;28735192034201 -52 27034504359055360;15404180657107 -52 2703450435905177\
    6;-47203294096977 -51 27034504359051328;-12466218491395 -51 27034504359051272;-38579077055\
    031 -52 27034504359051265;3802737524437 -50 27034504354861056;185545082681 -50 27034504354\
    857472;-4784195584823 -49 27034504354856968;35458355407273 -51 27034504354856961;-10879837\
    752163 -52 27034504350695424;2615262692031 -52 27034504350666752;-1603211525599 -51 270345\
    04350663168;7633727188117 -51 27034504350662720;-24643066347119 -51 27034504350662664;6360\
    6734841 -44 27034504350662657;-22501778499517 -52 27034504348598272;8363460586415 -51 2703\
    4504348565568;6594994934167 -52 27034504348565512;32760937018233 -52 27034504348565505;-50\
    894177741571 -52 27034504233254912;26957524753093 -51 27034504233226240;-25090853594339 -5\
    2 27034504233222656;185044316611 -50 27034504233222208;-358165391469 -52 27034504233222152\
    \x3b-1663677086727 -47 27034504233222145;14439214642819 -52 27034504229060608"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 134).take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice025



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "4408401818355 -51 27034504229031936;2\
    813918193287 -52 27034504229028352;26485981752399 -52 27034504226963456;2095731065795 -50 \
    27034504226934784;14987834437415 -52 27034504226931200;9105235039113 -51 27034504224866304\
    \x3b17101022096305 -51 27034504224837632;7742584610935 -50 27034504224834048;-148845897027\
    85 -51 27034504224833600;9633591180455 -52 27034504224833544;1380051681443 -52 27034504224\
    833537;-467534235171 -52 27034504220672000;-33165421578887 -52 27034504220643328;-13565172\
    36013 -49 27034504220639744;-9774181047 -44 27034504220639296;8248730233349 -50 2703450422\
    0639240;28077825289773 -52 27034504220639233;-139965107995 -52 27034504218546176;110913779\
    10715 -51 27034504218542592;596384509625 -47 27034504216477696;716104363141 -46 2703450421\
    6449024;-1385668517739 -52 27034504216445440;-6418487424385 -51 27034504216444992;46562176\
    280037 -51 27034504216444936;65744615533807 -52 27034504216444929;-14081872960353 -52 2703\
    4504214380544;9373782269095 -51 27034504214351872;-827684626725 -52 27034504214348288;1337\
    529688967 -48 27034504214347840;-397481661473 -51 27034504214347784;33511271345417 -50 270\
    34504214347777;11120115658709 -51 27034504210186240;12945345425161 -52 27034504210153984;-\
    1339691979551 -49 27034378068561920;7790904769545 -52 27034378068558336;6277121946093 -52 \
    27034378064367616;5234967962289 -52 27034378064364032;6925695335349 -51 27034378062270464;\
    -5369835799711 -52 27034378062266880;-1546829472447 -51 27034378001453056;288061246935 -5\
    1 27034378001449472;-343833427051 -48 27034377995161600;13722137007805 -52 270343779951580\
    16;1794787547971 -50 27034377993064448;1260299276215 -48 27034377993060864;230161719913 -5\
    0 27034377800126464;-6304204734155 -51 27034377800122880;4942857484757 -49 270343777938350\
    08;39470958350641 -52 27034377793831424;4856153048099 -51 27034377791737856;-529194023735\
    1 -52 27034377791734272;2799966199423 -51 27034377785446400;-6251982621883 -51 27034377785\
    442816;-305670051991 -50 27034377733017600;-813472073319 -49 27034377733014016;16082717668\
    199 -52 27034377726726144;4115720387723 -52 27034377726722560;-221772928771 -46 2703437772\
    4628992;3303552598921 -50 27034377724625408;-18142047541719 -52 27034377718337536;-3697281\
    600453 -52 27034377718333952;-7583631830509 -51 27034377598799872;-3806343197891 -51 27034\
    377598796288;8974312321335 -52 27034377594605568;6483434834725 -52 27034377594601984;-3526\
    22162021 -49 27034377592508416;-1338021718155 -52 27034377592504832;1826168887585 -52 2703\
    4377590411264;46346841893 -51 27034377590407680;6772228903721 -52 27034377584119808;-44511\
    22297133 -52 27034377584116224;1377997500791 -48 27034377531691008;921555722811 -51 270343\
    77531687424;-22408920989363 -52 27034377525399552;-7109112065045 -52 27034377525395968;279\
    5177028189 -52 27034377523302400;7341808973285 -51 27034377523298816;-55531691275 -51 2703\
    4377517010944;-3372141961051 -52 27034377517007360;1442333766481 -51 27034377464582144;-31\
    91749513173 -52 27034377464578560;-314737978475 -52 27034377458290688;3145092448199 -51 27\
    034377458287104;949347927115 -48 27034377456193536;-1347357789029 -51 27034377456189952;11\
    383542400655 -52 27034377449902080;-3266184037867 -52 27034377449898496;-2391186465957 -5\
    1 27034375853965824;2650737363645 -49 27034375853965313;-732492124683 -51 2703437584557721\
    6;9273327019069 -52 27034375845576705;-6548574910319 -51 27034375585562624;473293166175 -4\
    6 27034375585533952;-12605040744807 -52 27034375585530368;-8951931282189 -51 2703437558552\
    9857;-10461990712679 -52 27034375577174016;29599399118419 -52 27034375577145344;9406481118\
    31 -49 27034375577141760;-12165401853987 -52 27034375577141249;-4217161370339 -52 27034375\
    570850304;6918866206269 -52 27034375570849793;-1027703383731 -49 27034375568785408;-130937\
    22830219 -52 27034375568752641;-6128056118905 -52 27034375451344896;-6221783982075 -52 270\
    34375451316224;-4424973539073 -52 27034375451312640;-11641939113573 -51 27034375451312129;\
    9242191605373 -52 27034375447118336;4495150128435 -51 27034375447117825;7912260627143 -50 \
    27034375445021184;-5450446130061 -52 27034375445020673;12432276504329 -51 2703437544295628\
    8;13401418303587 -52 27034375442927616;8669410470943 -52 27034375442924032;-1068328008411\
    9 -50 27034375442923521;-12127556492089 -52 27034375436664832;7999585505977 -52 2703437543\
    6636160;11332299865467 -51 27034375436632576;-5803481845661 -49 27034375436632065;14117372\
    677329 -52 27034375434567680;8490521488157 -51 27034375434534913;-823958730277 -52 2703437\
    5432470528;1254448051201 -49 27034375432437761;-536059202085 -51 27034375430373376;1033887\
    3397209 -51 27034375430340609;-23868988369113 -52 27034375384203776;-1595874033431 -52 270\
    34375384203265;6775293389151 -51 27034375375815168;-2099583120969 -50 27034375375814657;-5\
    809575104635 -52 27034375367458816;2209024752691 -51 27034375367426049;-391984201599 -49 2\
    7034375363264512;-5300341456371 -52 27034375363231745;49162521605 -48 27034373773623296;20\
    82472892199 -52 27034373773594624;-7709151887909 -52 27034373773591040;-9733088410691 -52 \
    27034373773590592;3375865655405 -52 27034373769428992;4232716069795 -52 27034373769400320;\
    301411574945 -47 27034373769396736;-6495960412797 -52 27034373769396232;812316318285 -51 2\
    7034373767331840;3907331494345 -52 27034373767303168;345621211103 -47 27034373767299584;-2\
    991456526241 -52 27034373767299136;874945011597 -50 27034373706514432;-5430048909119 -52 2\
    7034373706485760;-14064847998997 -52 27034373706482176;6863340272041 -51 27034373706481672\
    \x3b1986894063835 -52 27034373700222976;9420895324741 -51 27034373700194304;8512673696955 \
    -51 27034373700190720;-7134932281067 -52 27034373700190272;2842240399425 -51 2703437370019\
    0216;-2631603668453 -52 27034373698097152;667665891 -43 27034373698093568;7547574735905 -5\
    2 27034373505187840;-15988817652409 -52 27034373505159168;7464538158869 -52 27034373505155\
    584;-11111600367251 -52 27034373505155080;-3967505629999 -51 27034373498896384;59236855272\
    11 -50 27034373498867712;-22066629690531 -52 27034373498864128;9238649622061 -51 270343734\
    98863680;-114876305297 -45 27034373498863624;-11897397057871 -52 27034373496770560;-283519\
    22007159 -52 27034373496766976;-366540165957 -48 27034373490479104;6326213890499 -52 27034\
    373490475520;-390964673997 -49 27034373438078976;20505252024833 -51 27034373438050304;9453\
    681005521 -52 27034373438046720;-4253335500083 -52 27034373438046216;-1076347248081 -51 27\
    034373431787520;-27133751157003 -51 27034373431758848;-6162778501215 -51 27034373431755264\
    \x3b-8640138211399 -52 27034373431754816;-4010398213647 -50 27034373431754760;-48078103290\
    03 -52 27034373429690368;5620620478513 -50 27034373429661696;15501293571759 -52 2703437342\
    9658112;5203951817941 -51 27034373429657608;-7888683499723 -52 27034373423398912;347612685\
    7877 -51 27034373423370240;-6018313365665 -52 27034373423366656;-3900298821839 -52 2703437\
    3423366152;3448371850353 -52 27034373421301760;2359718930111 -52 27034373421269000;5676431\
    5265 -48 27034373303861248;-11057698135911 -51 27034373303832576;19865582260603 -52 270343\
    73303828992;365923934477 -47 27034373303828544;1138211976225 -52 27034373299666944;1193951\
    1966331 -52 27034373299638272;-2943636553553 -49 27034373299634688;6465946451943 -52 27034\
    373299634240;19512289021 -48 27034373299634184;-23307407917335 -52 27034373297569792;13677\
    579408553 -51 27034373297541120;14563106704331 -52 27034373297537536;-5941353251905 -51 27\
    034373297537088;-10339439383745 -52 27034373295472640;-12287100976459 -51 2703437329544396\
    8;3493471374781 -51 27034373295440384;-3523635446235 -52 27034373295439936;-2535793019345 \
    -52 27034373295439880;195031194891 -51 27034373289181184;-7722649028999 -51 27034373289152\
    512;28891966093875 -52 27034373289148928;-20753778223359 -52 27034373289148480;-1210247960\
    571 -51 27034373289148424;-14356123089469 -52 27034373287084032;3442266485899 -52 27034373\
    287051328;-3841937226559 -52 27034373287051272;525509962155 -52 27034373284986880;12586274\
    63725 -49 27034373284954120;3573471466095 -51 27034373282889728;6943951904773 -51 27034373\
    282857024;-3962990269199 -51 27034373169643520;-34037335352151 -52 27034373169614848;17340\
    01473561 -52 27034373169611264;-5659049991631 -52 27034373169610760;7654865167319 -51 2703\
    4373163352064;11195432847849 -50 27034373163323392;1540260019613 -49 27034373163319808;-20\
    58586381127 -52 27034373163319360;-365085509061 -49 27034373163319304;-10495295324009 -51 \
    27034373161226240;-4434418150827 -52 27034373161222656;501241174135 -49 27034373154934784;\
    301394862963 -52 27034373154931200;-1533140344435 -52 27034373152866304;916212172585 -50 2\
    7034373152833544;-3463206753303 -52 27034373148672000;5410185492495 -52 27034373148639296;\
    951618728649 -50 27034373148639240;6824030334155 -49 27034371558998528;-2631292862279 -51 \
    27034371290566656;-7147622113005 -52 27034371290562568;-4125870944359 -52 2703437128220672\
    0;-3665580593777 -49 27034371282178048;-6867130012543 -49 27034371275882504;-4962469919028\
    5 -52 27034371275882497;52015595747041 -52 27034371156345344;-22216530150713 -52 270343711\
    52151040;124724462999035 -52 27034371152150529;-4956986959363 -50 27034371150053888;-82053\
    4327561 -48 27034371147988992;-69891119875755 -51 27034371147956736;59859022497473 -51 270\
    34371147956225;25727083688727 -52 27034371141665280;-6494598201 -44 27034371141664832;2351\
    412647021 -51 27034371141664776;-2422721614911 -51 27034371141664769;-136281095877 -47 270\
    34371139567680;3213685740953 -51 27034371139567624;95741479120271 -52 27034371139567617;19\
    8919181372551 -51 27034371137470465;288061246935 -51 27034360821580288;-1546829472447 -51 \
    27034360821579840;1794787547971 -50 27034360813195264;1260299276215 -48 27034360813191680;\
    7838946781449 -51 27034360553177088;-305670051991 -50 27034360553148416;-813472073319 -49 \
    27034360553144832;3371482583265 -52 27034360553144384;5977825686717 -52 27034360548950528;\
    1818344151687 -51 27034360548950080;-221772928771 -46 27034360544759808;3303552598921 -50 \
    27034360544756224;-5291940237351 -52 27034360418959360;-7583631830509 -51 2703436041893068\
    8;-3806343197891 -51 27034360418927104;4856153048099 -51 27034360418926656;-3697281600453 \
    -52 27034360414765056;8974312321335 -52 27034360414736384;6483434834725 -52 27034360414732\
    800;-18142047541719 -52 27034360414732352;-6304204734155 -51 27034360410570752;18261688875\
    85 -52 27034360410542080;46346841893 -51 27034360410538496;230161719913 -50 27034360410538\
    048;-4451122297133 -52 27034360404247040;6772228903721 -52 27034360404246592;395343011761\
    5 -50 27034360402182144;3217241924217 -51 27034360402149440;-6251982621883 -51 27034360397\
    987840;2799966199423 -51 27034360397955136;921555722811 -51 27034360343461888;279517702818\
    9 -52 27034360343433216;7341808973285 -51 27034360343429632;1377997500791 -48 270343603434\
    29184;-2271460008033 -52 27034360335073280;-1346832961223 -48 27034360335040576;-337214196\
    1051 -52 27034360330878976;-55531691275 -51 27034360330846272;-1955756555093 -52 270343602\
    84741632;1442333766481 -51 27034360284712960;-3191749513173 -52 27034360284709376;-8872817\
    416081 -52 27034360284708928;-931052649497 -51 27034360280547328;449399360969 -50 27034360\
    280518656;-2999495775289 -51 27034360280515072;12446029364825 -52 27034360280514624;600057\
    4437 -41 27034360278417920;-2112335422351 -52 27034360278417472;7790904769545 -52 27034360\
    276353024;949347927115 -48 27034360276324352;-1347357789029 -51 27034360276320768;-1339691\
    979551 -49 27034360276320320;-1338021718155 -52 27034360270061568;11383542400655 -52 27034\
    360270032896;-3266184037867 -52 27034360270029312;-352622162021 -49 27034360270028864;5234\
    967962289 -52 27034360267964416;6277121946093 -52 27034360267931712;23657237880181 -52 270\
    34360263770112;16554188014811 -51 27034360263737408;-1209413014253 -50 27034360261672960;-\
    859593609795 -52 27034360261640256;-5369835799711 -52 27034360259575808;6925695335349 -51 \
    27034360259543104;50464185055187 -52 27034356258177536;36473672180011 -52 2703435625817708\
    8;-8340847232795 -52 27034356253983232;-21366443190317 -51 27034356253982784;562062047851\
    3 -50 27034356249792512;15501293571759 -52 27034356249788480;-2631603668453 -52 2703435624\
    1432576;667665891 -43 27034356241399872;14416791874623 -52 27034356115603456;-240616471906\
    71 -51 27034356115574784;18926454715893 -52 27034356115571200;-11003565509037 -51 27034356\
    115570752;13446668035877 -52 27034356109279296;-5936693742055 -50 27034356107214848;198655\
    82260603 -52 27034356107186176;-11057698135911 -51 27034356107182592;-9753301732297 -51 27\
    034356107182144;461571235187 -52 27034356102987840;-43452094030905 -52 27034355985580032;1\
    9030287922297 -52 27034355985551360;13344647962049 -52 27034355985547776;-2983182807351 -4\
    9 27034355985547328;24122341527335 -52 27034355983450176;-5672710124889 -51 27034355972997\
    120;-7709151887909 -52 27034355972968448;2082472892199 -52 27034355972964864;-25212760129 \
    -49 27034355972964416;-3103661193551 -51 27034355968802816;14563106704331 -52 270343559687\
    74144;13677579408553 -51 27034355968770560;7575409214621 -51 27034355968770112;34562121110\
    3 -47 27034355964579840;3907331494345 -52 27034355964575808;-58066620669671 -51 2703039185\
    8659336;14575595857193 -50 27030391858659329;38716262125915 -52 27030391856562240;93668470\
    315391 -52 27030391856562177;767165906625 -51 27030391850270728;5928504433895 -50 27030391\
    850270721;56694909561469 -52 27030391848173632;136996125516497 -52 27030391848173569;-6078\
    679902343 -51 27030391728635968;-2013532999989 -49 27030391728635905;170832280967 -48 2703\
    0391713955904;-11101311704003 -50 27030391713955841;17138264840185 -51 27030391711858689;-\
    27024247053137 -50 27030323413909512;2157772688985 -50 27030323413909505;68264870121451 -5\
    2 27030323411812416;130466912159075 -52 27030323411812353;-22056337542715 -50 270303234076\
    18056;-6188024612461 -51 27030323407618049;320846408519 -47 27030323405520960;283198598638\
    49 -51 27030323405520897;-300893784849 -43 27030323139182656;-9381716687221 -50 2703032313\
    9182600;1157187433087 -46 27030323139182593;-5479887519503 -51 27030323137085504;155365105\
    26793 -49 27030323137085441;767165906625 -51 27030323130793992;5928504433895 -50 270303231\
    30793985;56694909561469 -52 27030323128696896;136996125516497 -52 27030323128696833;-13033\
    01509333 -48 27030323009159232;-3364991657621 -51 27030323009159169;8375568269485 -51 2703\
    0323002867776;-13719712824515 -51 27030323002867713;170832280967 -48 27030322994479168;-11\
    101311704003 -50 27030322994479105;17138264840185 -51 27030322992381953;-15326350841931 -5\
    0 27030319320268808;13240341253789 -51 27030319320268801;31086553088641 -51 27030319318171\
    712;129332748016749 -52 27030319318171649;-121990072991185 -51 27030318850506816;-18051081\
    702459 -51 27030318850506760;27954236678987 -51 27030318850506753;36738821668357 -50 27030\
    318848409664;56578438753953 -50 27030318848409601;-31490755390579 -51 27030318844215304;31\
    973337650585 -51 27030318844215297;101986032639645 -52 27030318842118208;6188243557511 -4\
    7 27030318842118145;-22056337542715 -50 27030318835826696;-6188024612461 -51 2703031883582\
    6689;320846408519 -47 27030318833729600;28319859863849 -51 27030318833729537;-434773217232\
    1 -51 27030318714191936;4689140342335 -51 27030318714191873;8375568269485 -51 270303186995\
    11872;-13719712824515 -51 27030318699511809;-39878897175917 -50 27030316696731656;11933305\
    701801 -49 27030316696731649;230352486356543 -52 27030316688375808;32905877849767 -49 2703\
    0316688343552;-15326350841931 -50 27030316688343048;13240341253789 -51 27030316688343041;3\
    1086553088641 -51 27030316686245952;129332748016749 -52 27030316686245889;-13901496608747 \
    -51 27025993950560320;344950296557 -47 27025993950560264;4049436537481 -50 270259939505602\
    57;12264268366725 -50 27025993948463112;-1290828742491 -51 27025993948463105;1836555303565\
    9 -50 27025993940074504;10048046220449 -50 27025993940074497;4421290802205 -50 27025993818\
    439744;-2484522057779 -49 27025993818439688;-19425174614101 -51 27025993818439681;-3126578\
    01935 -47 27025993816342592;33100493494349 -51 27025993816342536;2399359694213 -51 2702599\
    3816342529;-816079982631 -48 27025993814245440;-1331884765847 -49 27025993814245384;-14052\
    568840661 -51 27025993814245377;-1496635277485 -51 27025993812148232;-7042028776935 -51 27\
    025993812148225;-138449758523 -45 27025993810051136;-9027974598071 -50 27025993810051080;-\
    2353318469517 -51 27025993810051073;-4942051450557 -51 27025993805856832;22607799295585 -5\
    1 27025993805856776;-11524593044511 -50 27025993805856769;8485766562343 -49 27025993803759\
    624;887035632551 -47 27025993803759617;19817437880027 -51 27025993801662528;3277002059748\
    5 -51 27025993801662472;-3892629037805 -51 27025993801662465;-3198971388761 -51 2702599374\
    7136520;-2690032218357 -49 27025993747136513;-51343972753 -47 27025993742942272;9449461773\
    13 -51 27025993742942216;-10335386718363 -50 27025993742942209;-8357944769375 -50 27025993\
    738747912;6645418240953 -50 27025993738747905;-3005718703673 -50 27025993734553664;-114190\
    62258389 -51 27025993734553608;10419612834935 -51 27025993734553601;-397175397907 -50 2702\
    5993682124864;2289268519611 -51 27025993682124808;2676830913049 -51 27025993682124801;-182\
    1965723737 -51 27025993671639048;3383394364011 -51 27025993671639041;5742808548507 -50 270\
    25993667444800;-5049144980383 -49 27025993667444744;-1575517121657 -48 27025993667444737"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "4\
    554261269711 -51 27025993665347592;7750731489233 -51 27025993665347585;-8354616730369 -51 \
    27025991803076672;-22114758380409 -49 27025991803076616;20159006071383 -50 270259918030766\
    09;1430058027763 -49 27025991800979464;-2087120163249 -50 27025991800979457;-918646508749 \
    -47 27025991792590856;391760357515 -50 27025991792590849;55626125800045 -51 27025991670956\
    096;-871563351563 -46 27025991670956040;-40312756029043 -51 27025991670956033;160542874008\
    55 -50 27025991668858944;-40779218276733 -51 27025991668858888;-410738356741 -50 270259916\
    68858881;5215078374877 -48 27025991666761792;303814408719 -46 27025991666761736;-191018572\
    3485 -49 27025991666761729;2313099134057 -51 27025991664664584;2152022522567 -49 270259916\
    64664577;-17749341012591 -50 27025991662567488;-3933044590851 -50 27025991662567432;117089\
    24094415 -51 27025991662567425;24516123893393 -50 27025991658373184;7889451173727 -51 2702\
    5991658373128;7314463303755 -50 27025991658373121;11056367102285 -51 27025991656275976;730\
    383027989 -49 27025991656275969;-6856763325319 -50 27025991654178880;557508016177 -51 2702\
    5991654178824;-12420773491 -42 27025991654178817;-7061225252905 -50 27025991599652872;1428\
    970486181 -50 27025991599652865;1773612402743 -47 27025991595458624;-4713780243669 -49 270\
    25991595458568;-16254200732655 -51 27025991595458561;-24781980627455 -51 27025991591264264\
    \x3b360040483181 -51 27025991591264257;11364410649361 -50 27025991587070016;3221815866327 \
    -51 27025991587069960;-8196442802343 -50 27025991587069953;10597219055793 -51 270259255687\
    29088;10421067190747 -52 27025925568725000;7594386806739 -50 27025925566631936"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 646).take 358) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0232Slice001.rows).drop 134).take 358 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 134 358
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice005.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 12154).take 154) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows).drop 378).take 154 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 378 154 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "936298507740789535275679786869283715426029676532451339965781672696524\
    3531536508496495233193857437903889387483005252491911164461280672372561199370238718478495\
    5341386958777081519927588270707321552000795367253390673332140192913758912239567000901763\
    3196774400896737044547150304009905066368259082717624312791040")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 646).take 358)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 12154).take 154) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice026



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "13863817932669 -51 27025925566627904;\
    10506428619321 -52 27025925499523072;-136440120034695 -51 27025925499519040;-8225808766746\
    3 -51 27025925499518984;13351608205335 -51 27025925499518977;12858137300397 -52 2702592549\
    7425920;-12737959191435 -51 27025925497421832;-21124265514169 -51 27025925497421825;121896\
    93274127 -52 27025925367402496;-7681275253361 -50 27025925367398464;-111302098115911 -52 2\
    7025925367398408;-26894134361949 -50 27025925367398401;6858301546143 -50 27025925365305344\
    \x3b-9356414131007 -52 27025925365301312;4185307275903 -51 27025925365301256;1841599643410\
    5 -51 27025925365301249;-12266026701993 -52 27025925363208192;-66578368004141 -51 27025925\
    363204160;-256402320236895 -52 27025925363204104;-3790736589149 -48 27025925363204097;2168\
    12308507 -49 27025925361111040;-8597086507129 -50 27025925361106952;44677549539 -45 270259\
    25361106945;12830492363603 -51 27025925359013888;83632006345247 -52 27025925359009856;-523\
    4920671835 -49 27025925359009800;2943068130329 -51 27025925359009793;8167328928917 -51 270\
    25925231087616;-14840543644213 -49 27025925231083584;-49976612202473 -51 27025925231083528\
    \x3b11279452698645 -51 27025925231083521;-1927444451497 -52 27025925228990464;-79192610158\
    87 -51 27025925228986376;-539029866881 -51 27025925228986369;-6875556854065 -50 2702592522\
    4796160;-37047473062283 -51 27025925224792128;-112276526594573 -52 27025925224792072;-7905\
    312304593 -50 27025925224792065;18365553035659 -50 27025925220597768;10048046220449 -50 27\
    025925220597761;3019036019297 -52 27025925098967040;219750915914841 -52 27025925098963008;\
    -45253069881151 -51 27025925098962952;981403910411 -49 27025925098962945;-18104179208999 -\
    52 27025925096869888;69925259170603 -51 27025925096865856;-2633591452475 -50 2702592509686\
    5800;-15914134207149 -50 27025925096865793;-2073263762925 -49 27025925094772736;6678855169\
    1143 -51 27025925094768704;351532591853 -48 27025925094768648;24366633367 -50 270259250947\
    68641;5433994314431 -52 27025925092675584;42166679798275 -52 27025925092671552;16427599503\
    53 -50 27025925092671496;-17930176912151 -51 27025925092671489;-78253243563 -46 2702592509\
    0578432;-16018221672261 -52 27025925090574400;-4451019721803 -50 27025925090574344;2186950\
    8372489 -51 27025925090574337;-4942051450557 -51 27025925086380096;22607799295585 -51 2702\
    5925086380040;-11524593044511 -50 27025925086380033;8485766562343 -49 27025925084282888;88\
    7035632551 -47 27025925084282881;19817437880027 -51 27025925082185792;32770020597485 -51 2\
    7025925082185736;-3892629037805 -51 27025925082185729;-19193269095751 -52 2702592502976102\
    4;-10737422922059 -52 27025925029756992;-8615533776339 -52 27025925029756936;551257079894\
    5 -50 27025925027663872;6523518916807 -51 27025925027659784;-2690032218357 -49 27025925027\
    659777;-9370331302457 -51 27025925023469568;-13778365458209 -52 27025925023465536;-4044888\
    06269 -47 27025925023465480;-10335386718363 -50 27025925023465473;-8357944769375 -50 27025\
    925019271176;6645418240953 -50 27025925019271169;-3005718703673 -50 27025925015076928;-114\
    19062258389 -51 27025925015076872;10419612834935 -51 27025925015076865;348828278225 -49 27\
    025924962652160;-23384289576127 -52 27025924962648128;-10408233725877 -50 2702592496264807\
    2;613669735723 -51 27025924962648065;9083301616539 -52 27025924960555008;-55119072100495 -\
    52 27025924960550920;-13298949206789 -51 27025924960550913;8012508541045 -52 2702592495636\
    0704;16335188901 -41 27025924956356672;-31837952375155 -52 27025924956356616;183169639591 \
    -48 27025924956356609;-1821965723737 -51 27025924952162312;3383394364011 -51 2702592495216\
    2305;5742808548507 -50 27025924947968064;-5049144980383 -49 27025924947968008;-15755171216\
    57 -48 27025924947968001;4554261269711 -51 27025924945870856;7750731489233 -51 27025924945\
    870849;5319808510511 -48 27025923421274112;27737746641157 -52 27025923421245440;-100459902\
    73263 -50 27025923421241352;35812093700507 -52 27025923421241345;13214225297743 -50 270259\
    23419148288;-38477414571667 -52 27025923419144256;4459296090379 -51 27025923352068096;8794\
    097747605 -52 27025923352039424;-49208609561921 -50 27025923352035392;-330953419811003 -5\
    2 27025923352035336;-3847631054013 -51 27025923352035329;18756018114819 -52 27025923349970\
    944;-12632524654445 -52 27025923349942272;455056769511 -52 27025923349938184;6041511179288\
    3 -52 27025923349938177;-38911411643477 -51 27025923219947520;14343422448875 -50 270259232\
    19918848;167498374477433 -52 27025923219914816;-226756703456341 -52 27025923219914760;-780\
    0464788141 -50 27025923219914753;20642754282089 -52 27025923217821696;106406868078613 -52 \
    27025923217817664;-69360670109139 -50 27025923217817608;25197542645221 -51 270259232178176\
    01;-8682917320103 -51 27025923215753216;-31926582328559 -52 27025923215724544;-18388428962\
    4629 -52 27025923215720512;-213261148605297 -52 27025923215720456;46500266354067 -51 27025\
    923215720449;64640677767563 -52 27025923213656064;3239692519977 -50 27025923213627392;-103\
    329933201285 -52 27025923213623304;9393624123675 -51 27025923213623297;2909408338843 -50 2\
    7025923211530240;-14479743520067 -51 27025923211526208;-46571404503943 -51 270259232115261\
    52;-19654966588125 -50 27025923211526145;-17414312351683 -50 27025923083632640;-1170923113\
    81595 -52 27025923083603968;-51684783953375 -50 27025923083599936;-182267857498781 -51 270\
    25923083599880;-27941168068057 -51 27025923083599873;-2080701611743 -50 27025923081535488;\
    -78409353910423 -52 27025923081506816;44598095284647 -50 27025923081502728;9308143647051 -\
    51 27025923081502721;4409038764903 -48 27025923077341184;-74530693423647 -51 2702592307731\
    2512;-15257830764069 -51 27025923077308480;-63708882114957 -51 27025923077308424;457681324\
    6353 -47 27025923077308417;12641153318919 -50 27025923073146880;-918646508749 -47 27025923\
    073114120;31381420973309 -51 27025923073114113;-21584434853005 -51 27025922951512064;-3736\
    596596205 -52 27025922951483392;83530466204679 -51 27025922951479360;-103909004950909 -51 \
    27025922951479304;-36439747898951 -51 27025922951479297;-9811553975563 -52 270259229493862\
    40;153264016223383 -51 27025922949382208;-147553673533497 -51 27025922949382152;3420376361\
    8377 -51 27025922949382145;472181220115 -51 27025922947317760;1555676661513 -52 2702592294\
    7289088;-21854856360489 -50 27025922947285056;-117564279714095 -51 27025922947285000;-6411\
    254583433 -51 27025922947284993;28745605820065 -51 27025922945220608;-1337962128379 -51 27\
    025922945191936;30002288044037 -52 27025922945187904;-53775088025907 -51 27025922945187848\
    \x3b-11983981091795 -51 27025922945187841;-17812808909401 -52 27025922943094784;-852894399\
    3857 -50 27025922943090752;-17697919556955 -49 27025922943090696;-5928621135063 -50 270259\
    22943090689;9785212739141 -51 27025922938929152;24516123893393 -50 27025922938896448;78894\
    51173727 -51 27025922938896392;2839973855093 -48 27025922938896385;44781552699489 -52 2702\
    5922936832000;11056367102285 -51 27025922936799240;24112257500681 -52 27025922936799233;-6\
    856763325319 -50 27025922934702144;557508016177 -51 27025922934702088;-12420773491 -42 270\
    25922934702081;3093492530833 -51 27025922882306048;-170992578437 -52 27025922882277376;492\
    62684183475 -51 27025922882273344;13214015252127 -50 27025922882273288;1017847958361 -49 2\
    7025922882273281;-1717955382131 -50 27025922880208896;4575496753555 -51 27025922880180224;\
    -68683849136057 -51 27025922880176136;-1359063926435 -50 27025922880176129;3962106632409 -\
    50 27025922876014592;8987649867223 -50 27025922875985920;28211685347373 -51 27025922875981\
    888;-5591655647121 -50 27025922875981832;-46385069960811 -51 27025922875981825;82692076547\
    59 -50 27025922871820288;-24781980627455 -51 27025922871787528;-18935268602541 -51 2702592\
    2871787521;7069317396471 -51 27025922867625984;11364410649361 -50 27025922867593280;322181\
    5866327 -51 27025922867593224;-15537977220005 -51 27025922867593217;37134254047853 -52 270\
    25922865528832;63470487129115 -52 27025922865496065;-135058123926669 -51 27025920936116288\
    \x3b-28304690011149 -49 27025920936116232;8266093914509 -50 27025920936116225;-40148933815\
    575 -51 27025920934019080;375899437805 -50 27025920934019073;-18951870342079 -51 270259209\
    25630472;-21124265514169 -51 27025920925630465;90112554873045 -51 27025920803995712;-91620\
    786682619 -51 27025920803995656;-30437478468153 -51 27025920803995649;85082652231127 -51 2\
    7025920801898560;-8545592280849 -49 27025920801898504;-7905815837203 -50 27025920801898497\
    \x3b52428761743961 -51 27025920799801408;-47213751718877 -51 27025920799801352;-1709322501\
    791 -51 27025920799801345;23505092929561 -51 27025920797704200;-680509258451 -47 270259207\
    97704193;854654944773 -51 27025920795607104;1144238719067 -48 27025920795607048;1211141342\
    1003 -50 27025920795607041;-36604848701707 -50 27025920791412800;-14827546786719 -48 27025\
    920791412744;-3790736589149 -48 27025920791412737;-20550328681759 -51 27025920789315592;44\
    677549539 -45 27025920789315585;27657165098637 -51 27025920787218496;-5234920671835 -49 27\
    025920787218440;2943068130329 -51 27025920787218433;-30109071996551 -51 27025920667680832;\
    -16177628299133 -50 27025920667680776;-1031580588663 -50 27025920667680769;-1142749218531\
    9 -51 27025920657195016;-13298949206789 -51 27025920657195009;459469640509 -47 27025920653\
    000768;-3126808813643 -48 27025920653000712;183169639591 -48 27025920653000705;-1733006256\
    55303 -51 27025918788632640;-57314657363363 -49 27025918788632584;-67624706197545 -51 2702\
    5918788632577;46765066031699 -51 27025918786535432;10227232867131 -50 27025918786535425;85\
    5610180891 -51 27025918778146824;9781689793645 -50 27025918778146817;170655168939985 -51 2\
    7025918652350464;-85878759435375 -50 27025918652321792;-339422950443 -49 27025918652318208\
    \x3b-61439974398123 -50 27025918652317760;-44326606588905 -49 27025918652317704;4023024470\
    4183 -50 27025918652317697;-32590155203721 -51 27025918650220552;-27002803989425 -51 27025\
    918650220545;63299266387479 -49 27025918643961856;-122747897737521 -50 27025918643933184;7\
    527847872135 -48 27025918643929600;-124441113052241 -51 27025918643929152;-10874614645013\
    7 -51 27025918643929096;4371358346293 -48 27025918643929089;3700375099743 -48 270259186418\
    64704;-31462794523059 -50 27025918641836032;-23566166364541 -51 27025918641832448;-4228441\
    9559595 -51 27025918641831944;-50057964824675 -51 27025918641831937;-15960746139419 -51 27\
    025918639734848;-46571404503943 -51 27025918639734792;-19654966588125 -50 2702591863973478\
    5;5012511283135 -52 27025719343186432;-644219195563 -48 27025719343185984;21123838804137 -\
    51 27025719343185921;5739982940887 -50 27025719338995712;1354993106859 -51 270257193389921\
    28;-1034489799975 -52 27025719208972288;-17635114057745 -52 27025719208968704;-21288525450\
    13 -51 27025719208968256;228425140947 -47 27025719208968200;-13410627932659 -51 2702571920\
    8968193;-309663933167 -49 27025719206871104;28429825602633 -51 27025719206871041;-62735248\
    31807 -51 27025719204777984;-19248282921977 -52 27025719204774400;-15469796645053 -52 2702\
    5719137669120;-371632943241 -47 27025719137665536;34143238929 -49 27025719133474816;194434\
    11904039 -52 27025719133471232;-10980226228311 -52 27025719131374080;15174001777381 -52 27\
    025719007645696;-1625199725543 -50 27025719007642112;35848993787857 -51 27025719007641664;\
    -164132164715 -45 27025719007641608;15803774250381 -51 27025719007641601;4028670103751 -5\
    1 27025719005548544;3940897754441 -52 27025719005544960;9772186524681 -51 2702571900554451\
    2;-1768869669627 -48 27025719005544456;-3108295202201 -48 27025719005544449;-908597282681\
    1 -52 27025719003451392;-4517818191903 -52 27025719003447808;-9723929033773 -51 2702571900\
    3447360;1365929917605 -50 27025719003447304;5410276823647 -49 27025719003447297;1000972983\
    849 -49 27025718999257088;1976290457547 -52 27025718999253504;6260156669395 -50 2702571899\
    9253056;-2854126967057 -48 27025718999253000;-15231606889593 -51 27025718999252993;6379358\
    467923 -52 27025718997159936;6802050900933 -51 27025718997156352;1618010241895 -51 2702571\
    8995058752;-39155674324071 -51 27025718995058689;13440390517179 -51 27025718992961600;3630\
    718699913 -50 27025718992961544;4496721696801 -51 27025718992961537;3131324162141 -49 2702\
    5718936338496;14036474417611 -51 27025718936338440;2251563978103 -51 27025718936338433;102\
    68500062513 -51 27025718932144192;-6790963954123 -51 27025718932144136;-7852831468201 -50 \
    27025718932144129;-9457462004455 -49 27025718925852736;-6711367555225 -51 2702571892585268\
    0;16433981578653 -51 27025718925852673;-1268274756617 -49 27025718923755584;1232758018147\
    1 -50 27025718923755521;-10270956071883 -52 27025718806319104;-4581910787353 -52 270257188\
    06315520;10426795700653 -51 27025718806315072;-4554402975063 -50 27025718806315016;1288756\
    3715395 -51 27025718806315009;-15844714620067 -52 27025718804221952;-2739963734519 -52 270\
    25718804218368;2396138469189 -50 27025718804217920;909807544457 -49 27025718804217864;-683\
    0619094051 -51 27025718804217857;9037481132979 -51 27025718802124800;-2607502184855 -50 27\
    025718802121216;-11730315556631 -52 27025718797930496;-6557780983835 -52 27025718797926912\
    \x3b-3527948961935 -51 27025718795833344;1662732299877 -52 27025718795829760;-86193655720\
    5 -51 27025718793732160;2163812010151 -50 27025718793732104;1045345033499 -50 270257187937\
    32097;-5604205738061 -51 27025718791635008;7127729048599 -51 27025718791634952;-7215705305\
    101 -51 27025718791634945;-12452797986391 -51 27025718789537856;410251007685 -51 270257187\
    89537800;646596245959 -50 27025718789537793;-418294427143 -51 27025718787440704;-103460566\
    2159 -50 27025718787440641;-305371684845 -51 27025715182469120;-1101595716167 -51 27025715\
    182440448;582725527081 -50 27025715182436864;20048349363807 -51 27025715182436360;25995448\
    165761 -52 27025715115360256;379546429431 -50 27025715115331584;-4618603209839 -52 2702571\
    5115328000;10421067190747 -52 27025715115327552;7721139213647 -51 27025715115327496;759438\
    6806739 -50 27025715113263104;13863817932669 -51 27025715113230400;-57196688786059 -52 270\
    25715048251392;1226035884187 -51 27025715048222720;-24149151065027 -52 27025715048219136;5\
    534393687395 -49 27025715048218688;207560169203427 -52 27025715048218632;11772441399047 -4\
    9 27025715048218625;-8519970070327 -52 27025715046154240;8884663691847 -51 270257150461255\
    68;8741735307693 -52 27025715046121984;4526406447431 -51 27025715046121536;22240935165006\
    7 -52 27025715046121480;-19121601965981 -51 27025715046121473;-4458062686261 -52 270257150\
    44028416;3659597029571 -51 27025715044024832;3019036019297 -52 27025714914033664;-56685236\
    51045 -52 27025714914004992;-2162430897569 -51 27025714914001408;158537382000259 -52 27025\
    714914000960;20088121296167 -50 27025714914000904;-652995280981 -49 27025714914000897;-181\
    04179208999 -52 27025714911936512;49489073135425 -51 27025714911903808;55488330730403 -51 \
    27025714911903752;-22990260225211 -51 27025714911903745;-3809308702291 -52 270257149098106\
    88;12286043007823 -52 27025714909807104;17774016460193 -51 27025714846924800;163895150749\
    3 -51 27025714846896128;-3098021181715 -52 27025714846892544;-8615533776339 -52 2702571484\
    6892096;14758481883753 -49 27025714846892040;27291541383157 -52 27025714844827648;14461861\
    647899 -51 27025714844798976;1038342174727 -51 27025714844795392;-10737422922059 -52 27025\
    714844794944;23053416587599 -50 27025714844794888;-734401132309 -47 27025714842701824;8949\
    544520899 -51 27025714842698240;3782136394697 -50 27025714838507520;9449442023077 -52 2702\
    5714838503936;644665210973 -52 27025714836410368;3508694692959 -52 27025714836406784;43362\
    71307539 -50 27025714779815936;-5093766874055 -52 27025714779787264;-7128956430979 -52 270\
    25714779783680;-46883626589001 -51 27025714779783232;-10796596165169 -48 27025714779783176\
    \x3b37240713282403 -51 27025714779783169;727227842085 -47 27025714777718784;-850415495796\
    1 -50 27025714777690112;-3451960128457 -52 27025714777686528;-62606400229823 -51 270257147\
    77686080;-90359580352859 -52 27025714777686024;-12621336207161 -50 27025714777686017;-1351\
    5929520851 -52 27025714775621632;4133219845011 -50 27025714775592960;1477389949435 -50 270\
    25714775589376;-6119397289937 -49 27025714775588928;26176414272787 -50 27025714775588872;6\
    5471235695177 -51 27025714775588865;-2073263762925 -49 27025714771427328;-26434385062039 -\
    52 27025714771398656;-6692521573823 -52 27025714771395072;-10711644528763 -50 270257147713\
    94624;2065827874471 -47 27025714771394568;228962859501 -48 27025714771394561;883780398995 \
    -46 27025714769330176;-5115178697323 -52 27025714769301504;-9597410556419 -52 270257147692\
    97920;303827822049 -46 27025714769297472;-109735611302947 -52 27025714769297416;2076835860\
    0311 -51 27025714767233024;-48293687185255 -51 27025714767200320;20195436169611 -52 270257\
    14767200264;-916420569941 -48 27025714767200257;31946016443749 -52 27025714712707072;16596\
    37543463 -50 27025714712678400;30088965077997 -52 27025714712674816;-5444307308339 -50 270\
    25714712674368;-5457451096121 -52 27025714712674312;-23256978237497 -51 27025714712674305;\
    14738197224573 -51 27025714710609920;8560670521121 -52 27025714710581248;2538124271765 -5\
    2 27025714710577664;-41358013611863 -52 27025714710577216;-47671070843461 -52 270257147105\
    77160;-20810679322945 -50 27025714710577153;-19970730269237 -50 27025714708512768;-4448975\
    451219 -51 27025714708484096;-15968079333481 -52 27025714708480512"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-30601813184205 -52 270\
    25714708480064;48855226002003 -52 27025714708480008;-13582227692689 -51 27025714708480001;\
    5433994314431 -52 27025714704318464;14318539781609 -52 27025714704289792;-43809494096257 -\
    52 27025714704286208;-47487676985871 -52 27025714704285760;-2832891388931 -48 270257147042\
    85704;26335897505487 -51 27025714704285697;-44287818139 -45 27025714702221312;-9231453351\
    3 -47 27025714702192640;-4295405410481 -52 27025714702189056;-7416767077617 -51 2702571470\
    2188608;-4277871806889 -48 27025714702188552;34563217957019 -52 27025714700124160;-1125750\
    10836499 -52 27025714700091456;-30646490726897 -51 27025714700091400;-4681062604943 -47 27\
    025714700091393;17303296598681 -52 27025714698027008;13826839168039 -50 27025714697994304;\
    60917715407121 -52 27025714697994248;11639046910065 -50 27025714697994241;-49893635119 -4\
    7 27025714645598208;-63477046041303 -51 27025714645565504;-6739106724073 -52 2702571464556\
    5448;1188176408133 -50 27025714645565441;6858301546143 -50 27025714643501056;-167692468107\
    939 -52 27025714643468352;-1320428186509 -51 27025714643468296;-2185175107389 -50 27025714\
    643468289;-46229077467569 -52 27025714641403904;-6618043444739 -50 27025714641371200;72395\
    70198317 -49 27025714641371144;26033973264877 -51 27025714641371137;-78253243563 -46 27025\
    714637209600;-61424363320939 -52 27025714637176896;9521707070347 -51 27025714637176840;330\
    76563461555 -51 27025714637176833;23533055036949 -52 27025714635112448;-12135358330113 -5\
    2 27025714635079744;-1568748776861 -52 27025714635079688;-125512493799 -49 270257146330152\
    96;-11601187485039 -49 27025714632982592;-39300017384027 -51 27025714632982536;-3729707374\
    443 -49 27025714632982529;12824556371425 -51 27025714630918144;-2637790710579 -47 27025714\
    630885440;-667855626137 -51 27025714630885384;7640992182387 -49 27025714630885377;12830492\
    363603 -51 27025714628820992"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 1004).take 295) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0232Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0232Slice002.rows).drop 492).take 295 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 492 295
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0232Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice005.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 12308).take 320) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows).drop 20).take 320 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 20 320 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 615
    (certificateNumeral% "183291442142109351627359454237426494266143645391959808427546508171135\
    1459563504086765002364337816003840937100795527862155406579810724031683037176692988105588\
    7881020908443301856386937893323797295594265167509950502713461541989202421859636015181602\
    887456385219708025467003911009197679939773932939718140814188960")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 1004).take 295)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 12308).take 320) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice027



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-6559353982525 -52 27025714628788288;\
    243023604643 -50 27025714628788232;15413814818535 -51 27025714628788225;55445865879559 -5\
    2 27025714511380480;16350606565119 -52 27025714511351808;12104658306715 -52 27025714511348\
    224;15220906350235 -50 27025714511347776;2383516860131 -50 27025714511347720;-134503716953\
    5 -49 27025714511347713;37348294069983 -52 27025714509283328;961819711813 -52 270257145092\
    54656;-3895805208741 -51 27025714509251072;93821740741257 -52 27025714509250624;1382049412\
    9683 -52 27025714509250568;-7127430709333 -51 27025714509250561;-107314262609 -47 27025714\
    507157504;11032619932583 -52 27025714507153920;6205416080467 -52 27025714502963200;-972514\
    8346733 -52 27025714502959616;-4960286837343 -52 27025714500866048;-296403538459 -50 27025\
    714500862464;29711501988567 -51 27025714498797568;-68961100799325 -52 27025714498764864;-1\
    1616192711401 -50 27025714498764808;21923807820521 -51 27025714498764801;24962403393585 -5\
    2 27025714496700416;7221829527655 -52 27025714496667712;6539332648641 -50 2702571449666765\
    6;297188779273 -50 27025714496667649;36291711599929 -52 27025714494603264;4082034106123 -5\
    1 27025714494570560;1332966688175 -49 27025714494570504;22435769819323 -51 270257144945704\
    97;-76776723550157 -52 27025712900767744;-1073593272761 -49 27025712900735488;165802020139\
    903 -50 27025712900735040;50573897218053 -49 27025712900734977;21059853231083 -52 27025712\
    896544768;397709847525 -50 27025712896540673;-79785095525869 -52 27025712766550016;-298654\
    60005963 -51 27025712766521344;-3258298945507 -49 27025712766517760;493728340697825 -51 27\
    025712766517312;-8043968576919 -49 27025712766517256;345046349769813 -52 27025712766517249\
    \x3b-9811553975563 -52 27025712764452864;204015168431713 -51 27025712764420160;16381207980\
    43 -47 27025712764420097;27737746641157 -52 27025712762355712;4163048061167 -51 2702571276\
    2327040;-1979566700383 -48 27025712762323456;-10045990273263 -50 27025712762323008;3536157\
    961867 -52 27025712762322952;1196272240681 -50 27025712762322945;13214225297743 -50 270257\
    12758161408;-38477414571667 -52 27025712758128704;261403170493 -50 27025712695246848;-1547\
    5325459289 -52 27025712695218176;-6908450714997 -50 27025712695214592;13214015252127 -50 2\
    7025712695214144;7712166852953 -50 27025712695214088;-14904183289277 -51 27025712695214081\
    \x3b-1216605260409 -52 27025712691052544;-38606493021707 -52 27025712691023872;57163915909\
    1 -48 27025712691020288;49262684183475 -51 27025712691019840;-12803807431489 -52 270257126\
    91019784;-2096226940375 -52 27025712691019777;-22501778499517 -52 27025712688923136;327609\
    37018233 -52 27025712688922625;-217557209549741 -52 27025712565223424;3547624671827 -51 27\
    025712565191168;68324398262177 -49 27025712565190720;39687716511563 -48 27025712565190664;\
    62928762762201 -49 27025712565190657;43604854587101 -52 27025712563126272;-16270997909405 \
    -51 27025712563097600;38945167540065 -51 27025712563094016;358073548664575 -52 27025712563\
    093568;718781834816903 -52 27025712563093512;-13355838626439 -50 27025712563093505;-203010\
    689878599 -52 27025712561029120;3391324497875 -50 27025712561000448;-5152131002757 -52 270\
    25712560996864;185699399252427 -52 27025712560996416;71957730915969 -51 27025712560996360;\
    -29055148881245 -51 27025712560996353;5581796715389 -51 27025712556834816;-410695112033 -5\
    0 27025712556806144;-1524190269185 -48 27025712556802560;183160805279729 -52 2702571255680\
    2112;-21943956607179 -49 27025712556802056;-10313529264359 -51 27025712556802049;104079142\
    85491 -51 27025712554737664;16371750942609 -52 27025712554708992;87404010642385 -52 270257\
    12554705408;-46889588949813 -51 27025712554704960;-174245086349311 -52 27025712554704904;2\
    596883246341 -46 27025712554704897;-11914282291453 -51 27025712552640512;2615262692031 -5\
    2 27025712552608256;-162421221325881 -52 27025712552607808;55240961304247 -51 270257125526\
    07745;-12632524654445 -52 27025712550543360;-4868496519917 -51 27025712550511104;-18631903\
    1643375 -52 27025712550510656;19775684771409 -49 27025712550510600;-115872349858109 -51 27\
    025712550510593;-25442340639977 -50 27025712493920256;2850725909189 -49 27025712493891584;\
    24848158836575 -51 27025712493888000;-123854285682081 -52 27025712493887552;9057539808925\
    9 -52 27025712493887496;128716506459705 -51 27025712493887489;176871585793 -48 27025712489\
    725952;-129431161483287 -52 27025712489693248;-33986329048093 -51 27025712489693192;133194\
    89207759 -48 27025712489693185;6071441101255 -50 27025712487628800;-37054057206017 -52 270\
    25712487596544;-166113096515 -51 27025712487596096;-61610943885497 -51 27025712487596033;4\
    860752334255 -52 27025712483434496;9373782269095 -51 27025712483405824;716104363141 -46 27\
    025712483402240;-132367411593911 -51 27025712483401792;516474014818791 -52 270257124834017\
    36;32296162260583 -51 27025712483401729;2909408338843 -50 27025712481337344;-902619240745\
    5 -51 27025712481304640;98364982446065 -51 27025712481304577;15174001777381 -52 2702571041\
    7711104;-1625199725543 -50 27025710417707520;-1711777037913 -49 27025710413545472;-5060231\
    313393 -51 27025710413516800;3539522015599 -52 27025710413513216;13020295153927 -52 270257\
    10409322496;1976290457547 -52 27025710409318912;-6273524831807 -51 27025710405156864;-1924\
    8282921977 -52 27025710405124608;5739982940887 -50 27025710403059712;1354993106859 -51 270\
    25710403031040;-486449700495 -49 27025710214316032;-2240612818201 -52 27025710214287360;-4\
    57617157617 -48 27025710214283776;9174054088695 -51 27025710203830272;19443411904039 -52 2\
    7025710203801600;-2607502184855 -50 27025710203798016;-6800028050421 -50 27025710201733120\
    \x3b-371632943241 -47 27025710201704448;-6557780983835 -52 27025710201700864;-352794896193\
    5 -51 27025710197538816;1662732299877 -52 27025710197506560;-10980226228311 -52 2702571019\
    5412992;21082462693489 -50 27025650623709696;-4435477007099 -52 27025650623709248;21123838\
    804137 -51 27025650623709185;1320600056495 -48 27025650619518976;-2640822086507 -51 270256\
    50619514944;-33420496840835 -52 27025650489495552;17069740962325 -50 27025650489491968;213\
    38025984651 -51 27025650489491520;228425140947 -47 27025650489491464;-13410627932659 -51 2\
    7025650489491457;-3654325230913 -49 27025650487394816;-20148256152355 -52 2702565048739436\
    8;28429825602633 -51 27025650487394305;-782476550915 -48 27025650485301248;-6688014672151\
    7 -52 27025650485297664;-16204860394685 -51 27025650485297216;-9692497246513 -52 270256504\
    81106944;-1734725517241 -52 27025650481103360;1015043726109 -50 27025650481102912;65999937\
    60931 -51 27025650288165376;8960196672039 -49 27025650288164928;-164132164715 -45 27025650\
    288164872;15803774250381 -51 27025650288164865;-13533253653863 -52 27025650286068224;55083\
    38454713 -50 27025650286067776;-1768869669627 -48 27025650286067720;-3108295202201 -48 270\
    25650286067713;-15763828233951 -51 27025650283971072;-13180859136499 -52 27025650283970624\
    \x3b1365929917605 -50 27025650283970568;5410276823647 -49 27025650283970561;1136208974454\
    7 -52 27025650279776768;10912802785829 -51 27025650279776320;-2854126967057 -48 2702565027\
    9776264;-15231606889593 -51 27025650279776257;1618010241895 -51 27025650275582016;-3915567\
    4324071 -51 27025650275581953;13440390517179 -51 27025650273484864;3630718699913 -50 27025\
    650273484808;4496721696801 -51 27025650273484801;-25395538397601 -52 27025650216865792;231\
    13346940875 -52 27025650216862208;-20911505082321 -52 27025650216861760;14036474417611 -5\
    1 27025650216861704;2251563978103 -51 27025650216861697;29565586434809 -52 270256502126714\
    88;-8024848700449 -51 27025650212667904;-2829488388247 -51 27025650212667456;-679096395412\
    3 -51 27025650212667400;-7852831468201 -50 27025650212667393;-9457462004455 -49 2702565020\
    6376000;-6711367555225 -51 27025650206375944;16433981578653 -51 27025650206375937;-1268274\
    756617 -49 27025650204278848;12327580181471 -50 27025650204278785;25725282974387 -51 27025\
    650086842368;-9220757722981 -52 27025650086838784;37819059253169 -52 27025650086838336;-45\
    54402975063 -50 27025650086838280;12887563715395 -51 27025650086838273;-7756403887983 -52 \
    27025650084745216;-9348714799199 -52 27025650084741632;12821897232243 -52 2702565008474118\
    4;909807544457 -49 27025650084741128;-6830619094051 -51 27025650084741121;42516207224267 -\
    52 27025650082648064;497832645579 -49 27025650082644480;7634188459269 -51 2702565008264403\
    2;189636312553 -49 27025650078453760;6591883660613 -51 27025650078450176;2210469355679 -5\
    1 27025650078449728;-861936557205 -51 27025650074255424;2163812010151 -50 2702565007425536\
    8;1045345033499 -50 27025650074255361;-5604205738061 -51 27025650072158272;7127729048599 -\
    51 27025650072158216;-7215705305101 -51 27025650072158209;-12452797986391 -51 270256500700\
    61120;410251007685 -51 27025650070061064;646596245959 -50 27025650070061057;-418294427143 \
    -51 27025650067963968;-1034605662159 -50 27025650067963905;-732492124683 -51 2702564646299\
    2384;14115290382287 -52 27025646462960128;1041203612003 -52 27025646462959680;927332701906\
    9 -52 27025646462959624;940648111831 -49 27025646395883520;-47158188123415 -52 27025646395\
    851264;640427661027 -50 27025646395850816;29599399118419 -52 27025646395850760;21128626028\
    143 -52 27025646393754112;3957356783451 -50 27025646393753664;-2391186465957 -51 270256463\
    28774656;101382731279045 -52 27025646328742400;52455435713511 -52 27025646328741952;593918\
    29795379 -50 27025646328741896;11772441399047 -49 27025646328741889;-12605040744807 -52 27\
    025646326677504;-34539434151745 -51 27025646326645248;6185381644435 -49 27025646326644800;\
    64015053409569 -50 27025646326644744;-19121601965981 -51 27025646326644737;8669410470943 -\
    52 27025646194556928;38707615184335 -52 27025646194524672;126896112397635 -52 270256461945\
    24224;93753903488255 -52 27025646194524168;-652995280981 -49 27025646194524161;-2515301124\
    1465 -51 27025646192427520;135017152982687 -52 27025646192427072;55488330730403 -51 270256\
    46192427016;-22990260225211 -51 27025646192427009;-4424973539073 -52 27025646190362624;-18\
    2058534732699 -52 27025646190330368;1243602179045 -49 27025646190329920;-6221783982075 -5\
    2 27025646190329864;2303325546525 -51 27025646186136064;1160279616899 -48 2702564618613561\
    6;7240928211103 -52 27025646060339200;-6894053711311 -49 27025646060306496;-6063151364435 \
    -51 27025646060306440;37240713282403 -51 27025646060306433;3687547878017 -51 2702564605824\
    2048;-13404250928739 -51 27025646058209344;-33432292702293 -52 27025646058209288;-12621336\
    207161 -50 27025646058209281;-16089362612993 -50 27025646056112192;56805238272855 -51 2702\
    5646056112136;65471235695177 -51 27025646056112129;9242191605373 -52 27025646051950592;-57\
    87805670689 -51 27025646051917888;37548396119971 -51 27025646051917832;228962859501 -48 27\
    025646051917825;-54507598335899 -51 27025646047723584;-33317327233169 -51 2702564604772352\
    8;-916420569941 -48 27025646047723521;-10461990712679 -52 27025645993230336;1560203378593\
    7 -51 27025645993198080;-6601907304827 -52 27025645993197632;-15023391617043 -52 270256459\
    93197576;-23256978237497 -51 27025645993197569;-4217161370339 -52 27025645991133184;563814\
    45434009 -52 27025645991100928;-4565358911981 -50 27025645991100480;-41962770811985 -52 27\
    025645991100424;-20810679322945 -50 27025645991100417;-6548574910319 -51 27025645989036032\
    \x3b118098828309109 -51 27025645989003776;23113147576081 -52 27025645989003328;89649709503\
    35 -50 27025645989003272;-13582227692689 -51 27025645989003265;11332299865467 -51 27025645\
    984841728;22324317906047 -52 27025645984809472;10899769291023 -51 27025645984809024;-37326\
    676716919 -52 27025645984808968;26335897505487 -51 27025645984808961;9766673735261 -52 270\
    25645980647424;-23353359796777 -50 27025645980614720;-60426818299195 -52 27025645980614664\
    \x3b-4681062604943 -47 27025645980614657;-1027703383731 -49 27025645978550272;138268391680\
    39 -50 27025645978517568;48180705983661 -52 27025645978517512;11639046910065 -50 270256459\
    78517505;6775293389151 -51 27025645926121472;-648227023349 -48 27025645926089216;-28645024\
    330915 -50 27025645926088768;-101083272255 -44 27025645926088712;1188176408133 -50 2702564\
    5926088705;5080227950641 -51 27025645923992064;-60429208600993 -51 27025645923991616;-1320\
    428186509 -51 27025645923991560;-2185175107389 -50 27025645923991553;-23868988369113 -52 2\
    7025645921927168;-1521018831213 -52 27025645921894912;4430063072559 -52 27025645921894464;\
    54431453966421 -52 27025645921894408;26033973264877 -51 27025645921894401;482463153707 -4\
    9 27025645917700608;-18927620737523 -52 27025645917700160;9521707070347 -51 27025645917700\
    104;33076563461555 -51 27025645917700097;6012316492931 -52 27025645913538560;-530360793394\
    29 -51 27025645913505856;-1199491792391 -47 27025645913505800;-3729707374443 -49 270256459\
    13505793;-5809575104635 -52 27025645911441408;-45560807036765 -51 27025645911408704;-15954\
    37488899 -50 27025645911408648;7640992182387 -49 27025645911408641;-17438515065249 -51 270\
    25645909311552;243023604643 -50 27025645909311496;15413814818535 -51 27025645909311489;176\
    23624797555 -52 27025645791903744;4718848026073 -50 27025645791871488;47060263757503 -52 2\
    7025645791871040;-18203254996603 -51 27025645791870984;-1345037169535 -49 2702564579187097\
    7;-19502652248123 -52 27025645789806592;-853355019055 -48 27025645789774336;-1032980066851\
    3 -52 27025645789773888;-18085152085539 -52 27025645789773832;-7127430709333 -51 270256457\
    89773825;-6128056118905 -52 27025645787709440;4398613861841 -51 27025645787677184;-4069449\
    0904613 -51 27025645787676736;-11641939113573 -51 27025645787676680;7912260627143 -50 2702\
    5645783515136;-8906396448197 -52 27025645783482880;-12034703663351 -50 27025645783482432;-\
    5450446130061 -52 27025645783482376;-823958730277 -52 27025645779320832;-9174253267367 -5\
    0 27025645779288128;-14843013295389 -51 27025645779288072;21923807820521 -51 2702564577928\
    8065;1087674735517 -50 27025645777223680;-5484579557739 -51 27025645777190976;374488960226\
    77 -52 27025645777190920;297188779273 -50 27025645777190913;-9148190105723 -52 27025645775\
    126528;-5293685080357 -51 27025645775093824;4603267822573 -52 27025645775093768;2243576981\
    9323 -51 27025645775093761;-536059202085 -51 27025645770932224;10338873397209 -51 27025645\
    770899464;22666804893865 -47 27025644181258304;200292844182669 -51 27025644181258241;23658\
    6700622165 -51 27025643845713984;20189971289459 -47 27025643845713928;62928762762201 -49 2\
    7025643845713921;159980679773677 -51 27025643843616832;180187949542147 -50 270256438436167\
    76;3371983665923 -51 27025643843616769;561584192768771 -51 27025643841552384;-148618499694\
    91 -50 27025643841523712;87837049475415 -50 27025643841520128;52750281292907 -50 270256438\
    41519680;80934373505223 -51 27025643841519624;-7394993813127 -49 27025643841519617;3973830\
    1517567 -50 27025643837325376;-22950430760863 -49 27025643837325320;-23943033967087 -51 27\
    025643837325313;7670276050945 -46 27025643833163776;1638120798043 -47 27025643833131520;-8\
    3326182810429 -51 27025643833131072;66735812776005 -51 27025643833131009;-5783214626597 -4\
    7 27025643831033920;19242986878145 -49 27025643831033864;-115872349858109 -51 270256438310\
    33857;-971562164171 -47 27025643774410816;34377804183169 -50 27025643774410760;12704149894\
    3141 -51 27025643774410753;-8074424545379 -50 27025643763957760;-33986329048093 -51 270256\
    43763929088;13319489207759 -48 27025643763925504;-77742916396395 -50 27025643763925056;113\
    878622061927 -50 27025643763925000;-556495408081 -45 27025643763924993;-10507195026807 -5\
    1 27025643761827904;98364982446065 -51 27025643761827841;-8504154957961 -50 27025642033807\
    360;-8400656937739 -50 27025642033775104;2661799229141 -48 27025642033774656;322015925134\
    1 -49 27025642029584384;834859453293 -51 27025642029580352;1733451823533 -51 2702564189958\
    9632;-8093853660095 -48 27025641899560960;5607864182905 -52 27025641899557376;958750468914\
    93 -52 27025641899556928;1659637543463 -50 27025641897492480;750389127629 -47 270256418974\
    60224;-16881380372079 -52 27025641897459776;379546429431 -50 27025641895395328;-4827442962\
    5979 -52 27025641895366656;5507082391815 -52 27025641895363072;-53800850046925 -52 2702564\
    1895362624;-1101595716167 -51 27025641891201024;-1138044643205 -48 27025641891172352;-5841\
    20848301 -50 27025641891168768;6160078173775 -52 27025641891168320;4133219845011 -50 27025\
    641698263040;1477389949435 -50 27025641698234368;35380344829957 -52 27025641698230784;-127\
    8934657409 -48 27025641698230336;-14566474553483 -52 27025641696165888;-15968079333481 -5\
    2 27025641696137216;2604228971589 -49 27025641696133632;-3896849256825 -51 270256416961331\
    84;-8665057678345 -52 27025641694068736;8741735307693 -52 27025641694040064;11909235880664\
    5 -51 27025641694036480;-8982545176049 -51 27025641694036032;16770611549983 -52 2702564168\
    9874432;-24149151065027 -52 27025641689845760;-39681167115199 -52 27025641689842176;-22823\
    639157001 -52 27025641689841728;-3809308702291 -52 27025641685680128;12286043007823 -52 27\
    025641685647872;-4458062686261 -52 27025641683582976;3659597029571 -51 27025641683554304;-\
    2076679492755 -51 27025641496936448;-153522968188777 -52 27025641496907776;-422404554147 -\
    52 27025641496904192;17884299106539 -52 27025641496903744;13396541492703 -52 2702564149483\
    9296;-3828281559761 -51 27025641494810624;5201821918261 -52 27025641494807040;-13074790399\
    693 -52 27025641494806592;14461861647899 -51 27025641492742144"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "732893761913 -47 2702564149\
    2713472;-178430554139883 -52 27025641492709888;-70293189596849 -52 27025641492709440;16389\
    51507493 -51 27025641488547840;-15641578645681 -52 27025641488519168;-4409916767405 -52 27\
    025641488515584;-7244525577903 -51 27025641488515136;2923622293825 -50 27025641484353536;9\
    449442023077 -52 27025641484324864;11032619932583 -52 27025641484321280;-17295420153421 -5\
    2 27025641482256384;8949544520899 -51 27025641482227712;-9725148346733 -52 270256414822241\
    28;-4960286837343 -52 27025641478062080;-296403538459 -50 27025641478029824;644665210973 -\
    52 27025641475964928;3508694692959 -52 27025641475936256;-3665580593777 -49 27025637805916\
    168;32576619552691 -52 27025637470404608;-2631292862279 -51 27025637470371904;456731788661\
    9 -51 27025637468278784;-8811814896349 -51 27025637468274696;-20324781462159 -52 270256374\
    03295744;-15640403778155 -51 27025637403263488;-7072771261857 -50 27025637401169920;-44832\
    407877131 -52 27025637401166336;-49624699190285 -52 27025637401165832;-22216530150713 -52 \
    27025637399072768;-174369622201555 -52 27025637399069184;25727083688727 -52 27025637394878\
    464;11398669692855 -49 27025637394874880;52015595747041 -52 27025637390684160;683818215650\
    61 -52 27025637199843328;14026574946561 -50 27025637199839296;17804327162371 -50 270256371\
    99839240;111182308660895 -52 27025637189353480;-4956986959363 -50 27025637187260416;272114\
    01203085 -51 27025637187256328;11439168302843 -51 27025444331061256;-11510188626189 -50 27\
    025444331061249;106617652129801 -52 27025444328964160;47372440881161 -51 27025444328964104\
    \x3b53788467155665 -51 27025444328964097;-10010221918993 -51 27025444188454976;-2689724028\
    161 -50 27025444188454920;-3554445125651 -49 27025444188454913;125599647506893 -52 2702544\
    4184260616;32690342789135 -52 27025444184260609;-7201732449559 -51 27025444056334400;-2786\
    564236779 -51 27025444056334344"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 1299).take 365) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0232Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0232Slice003.rows).drop 275).take 365 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 275 365
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0232Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice005.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 12628).take 233) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows).drop 340).take 233 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 340 233 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 598
    (certificateNumeral% "149160957908723756272897445426283022799161840421201839112492260513572\
    5595507053424864246547483539135225709983918425733026948356046471700089243088801049035685\
    3676330557596074602413534485467218641936644017185097995431989452566787828723310228109745\
    3590")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 1299).take 365)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 12628).take 233) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "10817250311021 -51 27025444056334337;\
    -2786563729001 -51 27025444054237248;-3101668769559 -50 27025444054237192;4197393752333 -5\
    1 27025444054237185;-166407982771 -50 27025444050042944;5889971535215 -50 2702544405004288\
    8;-25677523796999 -51 27025444050042881;2858085093975 -49 27025444047945736;575602088709 -\
    48 27025444047945729;76583688063919 -52 27025444045848640;66147763936925 -52 2702544404584\
    8584;72602480895093 -52 27025444045848577;1521134069731 -51 27025443926310976;96828028475\
    5 -48 27025443926310920;-5069136547127 -51 27025443926310913;-586346419119 -50 27025443915\
    825160;-2072351926059 -51 27025443915825153;13594803971 -48 27025443911630912;-25948858294\
    99 -49 27025443911630856;2922972824107 -50 27025443911630849;45673508840307 -52 2702544390\
    9533704;23984461190497 -52 27025443909533697;168888960099413 -51 27025440036094016;2332086\
    7867555 -49 27025440036093960;-20737458420071 -51 27025440036093953;20690746808203 -48 270\
    25440033996864;115587158311677 -51 27025440033996808;13237852633145 -49 27025440033996801;\
    -83031798542771 -51 27025439899779136;-94975137296095 -51 27025439899779080;-134824330740\
    7 -48 27025439899779073;7265556588501 -47 27025439893487680;8238703533811 -48 270254398934\
    87624;146372325775 -45 27025439893487617;-150682005237515 -51 27025439889293320;5019965136\
    91 -50 27025439889293313;2181854450885 -51 27025439767658560;23270732095083 -51 2702543976\
    7658504;35428217777 -46 27025439767658497;8139733546265 -50 27025439765561408;568763479570\
    7 -50 27025439765561352;7132556140879 -50 27025439765561345;50586007957053 -51 27025439761\
    367104;83993337165993 -51 27025439761367048;24986502966105 -51 27025439761367041;183180257\
    7967 -46 27025439759269952;61421866459793 -51 27025439759269896;-1295768677541 -51 2702543\
    9759269889;-43013009249577 -51 27025439755075648;-82592467082301 -51 27025439755075592;-14\
    444519204911 -51 27025439755075585;1985373644355 -48 27025439752978440;-1623791517575 -51 \
    27025439752978433;10739061453763 -49 27025439750881344;11475439768283 -50 2702543975088128\
    8;6317709088913 -51 27025439750881281;16107057587283 -49 27025439631343680;73749950832847 \
    -51 27025439631343624;-4746968649227 -50 27025439631343617;8552998824317 -50 2702543962085\
    7864;-6054939680529 -51 27025439620857857;30753835067673 -51 27025439616663616;64273211570\
    59 -48 27025439616663560;10565291782447 -51 27025439616663553;914113483365951 -51 27025437\
    888610312;-15772769317501 -50 27025437888610305;235350941586739 -50 27025437886513216;1092\
    102686572195 -52 27025437886513160;184517729816927 -52 27025437886513153;532397192841481 -\
    51 27025437746004032;40151413026037 -47 27025437746003976;23847472422547 -51 2702543774600\
    3969;217994343839421 -50 27025437741809672;159561480113809 -52 27025437741809665;343017311\
    21119 -48 27025437613883456;429698188070193 -51 27025437613883400;6163563262019 -49 270254\
    37613883393;36844543707767 -48 27025437611786304;465670755864453 -51 27025437611786248;-94\
    084980660527 -51 27025437611786241;124283091116627 -50 27025437607592000;10878540335301 -4\
    6 27025437607591944;-2422447387561 -49 27025437607591937;246489454238377 -51 2702543760549\
    4792;-14074197329 -45 27025437605494785;287374292655715 -52 27025437603397696;198285391589\
    389 -51 27025437603397640;123337577742475 -52 27025437603397633;1320600056495 -48 27025423\
    124660736;-2640822086507 -51 27025423124660288;-782476550915 -48 27025423057551872;-153851\
    0153339 -49 27025423057551424;-9692497246513 -52 27025423055454720;14125158607263 -52 2702\
    5423055454272;6599993760931 -51 27025422923334144;-8207099701 -51 27025422923333696;-13533\
    253653863 -52 27025422921236992;1244490384745 -51 27025422921236544;-25395538397601 -52 27\
    025422856225280;-15497224358465 -52 27025422856224832;29565586434809 -52 27025422854128128\
    \x3b-7220213764979 -51 27025422854127680;42516207224267 -52 27025422789116416;125254629126\
    7 -49 27025422789115968;189636312553 -49 27025422787019264;-1655806761815 -51 270254227870\
    18816;21082462693489 -50 27025422722007552;5872030121909 -52 27025422722007104;-3342049684\
    0835 -52 27025422719910400;8719682707989 -51 27025422719909952;-15763828233951 -51 2702542\
    2715716096;6266998931047 -52 27025422715715648;23113346940875 -52 27025422713618944;-38081\
    09252623 -49 27025422713618496;25725282974387 -51 27025422711521792;-505873329029 -51 2702\
    5422711521344;17069740962325 -50 27025422587789824;14747195821675 -51 27025422587789376;-3\
    654325230913 -49 27025422585692672;-17670944687019 -52 27025422585692224;11362089744547 -5\
    2 27025422581498368;-1607510552961 -51 27025422581497920;-8024848700449 -51 27025422579401\
    216;-5877774685781 -51 27025422579400768;-7756403887983 -52 27025422577304064;19390948769\
    1 -47 27025422577303616;-66880146721517 -52 27025422575206912;-10050819781329 -51 27025422\
    575206464;-1734725517241 -52 27025422571012608;-10064983702827 -52 27025422571012160;-9220\
    757722981 -52 27025422453572096;17977214509921 -52 27025422453571648;-9348714799199 -52 27\
    025422451474944;-2967760250625 -52 27025422451474496;497832645579 -49 27025422440989184;26\
    24003294201 -51 27025422440988736;6591883660613 -51 27025422436794880;1933138058747 -50 27\
    025422436794432;11439168302843 -51 27025375611584520;-11510188626189 -50 27025375611584513\
    \x3b106617652129801 -52 27025375605297152;47372440881161 -51 27025375605293568;53788467155\
    665 -51 27025375605293057;-10010221918993 -51 27025375468978240;-2689724028161 -50 2702537\
    5468978184;-3554445125651 -49 27025375468978177;125599647506893 -52 27025375464783880;3269\
    0342789135 -52 27025375464783873;-7201732449559 -51 27025375206838272;-2786564236779 -51 2\
    7025375206834688;1521134069731 -51 27025375206834240;968280284755 -48 27025375206834184;28\
    74056881947 -50 27025375206834177;-2786563729001 -51 27025375200546816;-3101668769559 -50 \
    27025375200543232;4197393752333 -51 27025375200542721;-166407982771 -50 27025375196352512;\
    5889971535215 -50 27025375196348928;-586346419119 -50 27025375196348424;-13874937861529 -5\
    0 27025375196348417;13594803971 -48 27025375192154176;-2594885829499 -49 27025375192154120\
    \x3b2922972824107 -50 27025375192154113;2858085093975 -49 27025375190057472;4567350884030\
    7 -52 27025375190056968;33194094609841 -52 27025375190056961;76583688063919 -52 2702537518\
    7963904;66147763936925 -52 27025375187960320;72602480895093 -52 27025375187959809;16888896\
    0099413 -51 27025358431719424;23320867867555 -49 27025358431715840;-20737458420071 -51 270\
    25358431715329;20690746808203 -48 27025358425427968;115587158311677 -51 27025358425424384;\
    13237852633145 -49 27025358425423873;-83031798542771 -51 27025358291210240;-9497513729609\
    5 -51 27025358291206656;-1348243307407 -48 27025358291206145;7265556588501 -47 27025358289\
    113088;8238703533811 -48 27025358289109504;146372325775 -45 27025358289108993;-15068200523\
    7515 -51 27025358284915200;501996513691 -50 27025358284914689;16107057587283 -49 270253581\
    56992512;73749950832847 -51 27025358156988928;-4746968649227 -50 27025358156988417;8552998\
    824317 -50 27025358150697472;-6054939680529 -51 27025358150696961;2181854450885 -51 270253\
    58029066240;23270732095083 -51 27025358029062656;35428217777 -46 27025358029062145;5058600\
    7957053 -51 27025358026969088;83993337165993 -51 27025358026965504;24986502966105 -51 2702\
    5358026964993;8139733546265 -50 27025358022774784;5687634795707 -50 27025358022771200;7132\
    556140879 -50 27025358022770689;1831802577967 -46 27025358020677632;61421866459793 -51 270\
    25358020674048;-1295768677541 -51 27025358020673537;-43013009249577 -51 27025358016483328;\
    -82592467082301 -51 27025358016479744;-14444519204911 -51 27025358016479233;3075383506767\
    3 -51 27025358012289024;6427321157059 -48 27025358012285440;10565291782447 -51 27025358012\
    284929;1985373644355 -48 27025358010188288;-1623791517575 -51 27025358010187777;1073906145\
    3763 -49 27025358008094720;11475439768283 -50 27025358008091136;6317709088913 -51 27025358\
    008090625;1041203612003 -52 27025354405183552;14115290382287 -52 27025354405183496;6404276\
    61027 -50 27025354203860992;15602033785937 -51 27025354203857408;15175321928529 -52 270253\
    54203856960;-47158188123415 -52 27025354203856904;6101522478299 -50 27025354201759808;5638\
    1445434009 -52 27025354201759752;3957356783451 -50 27025354197569536;21128626028143 -52 27\
    025354197565448;-532963586379 -47 27025354136748096;-648227023349 -48 27025354136748040;64\
    90425618883 -51 27025354130460672;5080227950641 -51 27025354130456584;-2275179438639 -52 2\
    7025354002530368;101382731279045 -52 27025354002530312;11287297677631 -50 2702535399624294\
    4;118098828309109 -51 27025353996239360;52145537199891 -52 27025353996238912;-345394341517\
    45 -51 27025353996238856;29855117117083 -52 27025353994141760;-1521018831213 -52 270253539\
    94141704;-11096898133063 -52 27025353734098944;4718848026073 -50 27025353734095360;4675679\
    610365 -52 27025353734094912;38707615184335 -52 27025353734094856;18502004965863 -50 27025\
    353732001792;-853355019055 -48 27025353731998208;-65728985401167 -52 27025353731997760;223\
    24317906047 -52 27025353731997704;40226055789889 -52 27025353727807488;-25153011241465 -5\
    1 27025353727803400;42490780112553 -52 27025353725710336;482463153707 -49 2702535372570624\
    8;1243602179045 -49 27025353721516032;4398613861841 -51 27025353721512448;-40694490904613 \
    -51 27025353721512000;-182058534732699 -52 27025353721511944;-12034703663351 -50 270253537\
    17317696;-8906396448197 -52 27025353717317640;1160279616899 -48 27025353713127424;23033255\
    46525 -51 27025353713123336;29646869391073 -51 27023794860195904;-6311072500933 -50 270237\
    94860195848;9549180567331 -50 27023794860195841;-28589954744199 -51 27023794858098752;6277\
    059110959 -51 27023794858098689;1727990397921 -51 27023794856001600;13853544846191 -51 270\
    23794856001544;-5028674959101 -51 27023794856001537;1935659449755 -51 27023794849710144;38\
    176922246039 -51 27023794849710081;527385556471 -47 27023794847612992;-2220168762785 -50 2\
    7023794847612936;39233692636239 -51 27023794847612929;-6813648298167 -51 27023794725978624\
    \x3b-12743211271459 -50 27023794725978113;7239712750707 -50 27023794721784320;-10159885267\
    27 -48 27023794721783872;8475920409209 -50 27023794721783816;11049547177583 -51 2702379472\
    1783809;-2721272253785 -51 27023794719686720;-17519665247041 -51 27023794719686657;7050265\
    054939 -51 27023794717590016;11846062156615 -51 27023794717589505;35511304288631 -51 27023\
    794713395712;-30745592722085 -51 27023794713395264;3590242805179 -51 27023794713395208;497\
    67729326069 -50 27023794713395201;12421326442247 -51 27023794711298112;-12309955351463 -5\
    1 27023794711298049;-9232992303263 -51 27023794709201408;24564563048701 -51 27023794709200\
    897;-7641832606999 -51 27023794658869312;7328700033763 -50 27023794658869249;-103719573408\
    01 -50 27023794646286400;-4444453701587 -50 27023794646286344;-8351788563117 -51 270237946\
    46286337;-11670720698789 -51 27023794642092544;438432988023 -46 27023794642092096;31898279\
    45485 -49 27023794642092033;41891450797561 -51 27023792712712256;-15060470327189 -51 27023\
    792712712200;-12922449964945 -50 27023792712712193;949668680349 -49 27023792710615104;-808\
    671988497 -48 27023792710615041;-2993190018315 -51 27023792708517952;-268801385947 -46 270\
    23792708517896;-12528433551481 -50 27023792708517889;-14656355804709 -51 27023792702226496\
    \x3b25791645013711 -51 27023792702226433;-18140026143377 -51 27023792700129344;-1266156143\
    2629 -51 27023792700129288;-13380020489133 -51 27023792700129281;16640863935129 -50 270237\
    92578494976;-6128433239687 -48 27023792578494465;9233232789961 -49 27023792574300672;-3651\
    7785104857 -51 27023792574300224;-17094516957239 -50 27023792574300168;-2985558518001 -48 \
    27023792574300161;1876220439007 -49 27023792572203072;-30959454138927 -50 2702379257220300\
    9;790887673269 -46 27023792570106368;47793531018371 -51 27023792570105857;5813035518815 -4\
    9 27023792565912064;-7597638415709 -49 27023792565911616;1268491031817 -50 270237925659115\
    60;-1811259273849 -49 27023792565911553;3055180664911 -51 27023792563814464;-3257218627703\
    1 -51 27023792563814401;3414091832533 -50 27023792561717760;21907165650163 -51 27023792561\
    717249;-1427612977527 -51 27023657823899648;1398005379471 -50 27023657823896064;1864872416\
    8029 -51 27023657823895616;-12090640532067 -49 27023657823895553;1496325863211685591995 -7\
    6 27023657823895552;-40800055395373 -50 27023657689681920;76069611596959 -52 2702365768967\
    8336;-13904002267379 -51 27023657689677888;10889345227653 -49 27023657689677832;4730003248\
    83 -46 27023657689677825;-580111059916021131771 -74 27023657689677824;-4910037347843 -51 2\
    7023657687584768;10130960793021 -52 27023657687581184;-31907202282741 -51 2702365768758073\
    6;68531744371647 -51 27023657687580673;4596566371985813461509 -76 27023657687580672;-24968\
    864078681 -52 27023657685487616;57402466374207 -51 27023657685484032;-18820089071023 -50 2\
    7023657685483584;45980897726027 -51 27023657685483528;15484584048307 -49 27023657685483521\
    \x3b1952747535496409540343 -75 27023657685483520;-40670499934743 -51 27023657555464192;-55\
    691896671507 -52 27023657555460608;14547904605199 -51 27023657555460160;-12181257111415 -4\
    9 27023657555460097;1271191487994763936655 -78 27023657555460096;-165227616152393 -52 2702\
    3657551269888;16319437556305 -49 27023657551266304;-9291033898401 -50 27023657551265856;33\
    761866714707 -51 27023657551265800;2433770560851 -51 27023657551265793;2371533104030154269\
    013 -75 27023657551265792;-59041303906513 -52 27023657547075584;121140377479779 -52 270236\
    57547072000;9556267208525 -51 27023657547071552;-15362747874421 -51 27023657547071489;1675\
    838642985477750367 -78 27023657547071488;13039409218529 -50 27023657421246464;-89567695431\
    11 -49 27023657421242880;1319962333909 -48 27023657421242432;-25000127752929 -51 270236574\
    21242376;5666714321713 -48 27023657421242369;2570977180440002170473 -76 27023657421242368;\
    -19281371364579 -51 27023657419149312;-16013074951455 -52 27023657419145728;3748342784477\
    1 -51 27023657419145280;37039711757071 -51 27023657419145224;-9457647408471 -50 2702365741\
    9145217;-11333876880418690412451 -77 27023657419145216;33773679187485 -52 2702365741705216\
    0;7890862215191 -52 27023657417048576;47647693384749 -51 27023657417048128;-5360529096784\
    9 -51 27023657417048072;-238617225075 -44 27023657417048065;-6345357894678338361735 -77 27\
    023657417048064;27183881518095 -51 27023657412857856;-36103492130051 -50 27023657412854272\
    \x3b-16513321685231 -50 27023657412853824;26267453955327 -51 27023657412853768;-1112663412\
    389 -48 27023657412853761;2592734180057996355083 -78 27023657412853760;1935659449755 -51 2\
    7023657410757120;6813667552707 -51 27023657410756672;15317159632801 -50 27023657410756609;\
    527385556471 -47 27023657408659968;12261225955145 -51 27023657408659520;-4175722662897 -5\
    1 27023657408659464;65305283379183 -51 27023657408659457;-6403992970303 -51 27023657354137\
    600;14414253613133 -51 27023657354134016;353591053155 -50 27023657354133568;-4499147030749\
    3 -51 27023657354133505;1657791371583920487369 -77 27023657354133504;-12800569704459 -52 2\
    7023657349943296;-64665159052949 -52 27023657349939712;4568990742791 -49 27023657349939264\
    \x3b-18216842397847 -50 27023657349939208;7990430375915 -50 27023657349939201;-16154690177\
    08349134695 -77 27023657349939200;-4927836253061 -50 27023657345748992;-13569807437099 -5\
    1 27023657345745408;-6462876897265 -51 27023657345744960;841683269435 -48 2702365734574489\
    7;339873698144700344763 -76 27023657345744896;-30745592722085 -51 27023657341551104;247060\
    7211699 -49 27023657341550656;13260345687413 -51 27023657341550600;50200435571727 -51 2702\
    3657341550593;-8502595905 -40 27023657339453504;1519278250399 -49 27023657339453441;-23804\
    742866637 -51 27023657287028736;-6422930336669 -52 27023657287025152;-4899603260019 -50 27\
    023657287024704;-4890711049709 -48 27023657287024641;774968635513975662669 -76 27023657287\
    024640;-82145580316327 -52 27023657282834432;-96617052141 -43 27023657282830848;1197177207\
    2467 -51 27023657282830400;10639785885485 -49 27023657282830344;62280600174831 -51 2702365\
    7282830337;318074300807867538753 -77 27023657282830336;-557029212787 -49 27023657278640128\
    \x3b-2777289650179 -49 27023657278636544;-415987357075 -51 27023657278636096;-550983805409\
    5 -49 27023657278636033;351365738656404638741 -76 27023657278636032;35511304288631 -51 270\
    23657274442240;-5927750559701 -49 27023657274441792;10023301154125 -51 27023657274441736;8\
    0930167193691 -51 27023657274441729;12421326442247 -51 27023657272345088;2433405364393 -5\
    1 27023657272344640;-82895048155 -48 27023657272344577;-9232992303263 -51 2702365727024793\
    6;24564563048701 -51 27023657270247425;-8719382346771 -51 27023657219919872;-688072066884\
    5 -51 27023657219916288;53062007769 -43 27023657219915840;-4845522803027 -51 2702365721991\
    5777;5207092758315242067 -76 27023657219915776;-14166128343713 -51 27023657215725568;-1118\
    9014114227 -52 27023657215721984;-859483178445 -47 27023657215721536;19231365457285 -50 27\
    023657215721480;24856050750191 -51 27023657215721473;2462211555635282308221 -77 2702365721\
    5721472;-11972180769009 -52 27023657211531264;102374892727915 -52 27023657211527680;792372\
    2728525 -50 27023657211527232;-365144989843 -46 27023657211527169;-180557377326298461521 -\
    78 27023657211527168;-10371957340801 -50 27023657207333376;-2772888083745 -50 270236572073\
    32928;148134955537 -51 27023657207332872;-3158723299335 -51 27023657207332865"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "43843298802\
    3 -46 27023657205236224;1939952427635 -50 27023657205235776;1468805782331 -50 270236572052\
    35713;-11670720698789 -51 27023657203139072;313730522735 -50 27023657203138624;31079379277\
    017 -51 27023657203138561;85340557935445 -52 27023655676416000;-55122673391187 -52 2702365\
    5676412416;-1934373392489 -47 27023655676411968;56115271858991 -51 27023655676411905;25124\
    6953637006554227 -76 27023655676411904;-20512829178555 -50 27023655542226944;-339120342609\
    53 -51 27023655542198272;106039739060807 -50 27023655542194688;116329857942673 -51 2702365\
    5542194240;76450157002683 -52 27023655542194184;-89190429125875 -52 27023655542194177;-148\
    31520110772241171113 -76 27023655542194176;4801010054175 -52 27023655540129792;12946200508\
    1113 -52 27023655540101120;121342577093225 -52 27023655540097536;-29156431882633 -49 27023\
    655540097088;127985284471975 -50 27023655540097025;626852141931068843517 -72 2702365554009\
    7024;-305371684845 -51 27023655538032640;136620526461407 -51 27023655538003968;18435953472\
    5993 -52 27023655538000384;-98415298827211 -51 27023655537999936;103153072339627 -51 27023\
    655537999880;90749678210679 -51 27023655537999873;25034649486186216413901 -77 270236555379\
    99872;14246695592923 -49 27023655407980544;-50649528018781 -50 27023655407976960;-32552403\
    461205 -51 27023655407976512;18690817991825 -50 27023655407976449;-1978084479619480687689 \
    -78 27023655407976448;41016421699647 -51 27023655403814912;-158988084688323 -52 2702365540\
    3786240;125888154468263 -51 27023655403782656;49952525472795 -50 27023655403782208;7642634\
    348971 -50 27023655403782152;19598964747603 -51 27023655403782145;-2875859310545899066175\
    3 -78 27023655403782144;95188061746333 -52 27023655399591936;-163627195242109 -52 27023655\
    399588352;-10421568291021 -51 27023655399587904;1963433653039 -50 27023655399587841;-26794\
    40148753449824197 -78 27023655399587840;-98609771128257 -52 27023655273791488;459925650813\
    69 -52 27023655273762816;189095957453625 -52 27023655273759232;-6539142549403 -50 27023655\
    273758784;230628774445713 -52 27023655273758728"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 1664).take 160) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0232Slice003.rows).drop 128).take 160 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 128 160
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice005.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 12861).take 415) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows).drop 61).take 415 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 61 415 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 575
    (certificateNumeral% "108201867100404668182845618655838711770755570733689900537133577049150\
    3114115002284407384215900264990362816253730519946110978446651223238396319669076408529439\
    0790802837605300644453172508352877749376110091029364201803243523122777378886621215942812\
    6299078660801466873670319250327404932672042087918936336362722645")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 1664).take 160)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 12861).take 415) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0116Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-35288695347929 -51 27023655273758721\
    \x3b1706807628645825217239 -75 27023655273758720;15690104851211 -52 27023655271694336;7411\
    6662266345 -51 27023655271665664;9040772470121 -50 27023655271662080;120019108958865 -51 2\
    7023655271661632;-188486852202355 -52 27023655271661576;-3512445842527 -52 270236552716615\
    69;-5376743276763156303915 -75 27023655271661568;31946016443749 -52 27023655269597184;1375\
    0616546189 -48 27023655269568512;-12574413575171 -49 27023655269564928;87704386460981 -51 \
    27023655269564480;-485331240013435 -52 27023655269564424;-15329063387313 -50 2702365526956\
    4417;-13276776337535288885853 -76 27023655269564416;36604876920071 -52 27023655265402880;4\
    24096880784281 -52 27023655265374208;-64089610400613 -51 27023655265370624;-6560581524457\
    3 -51 27023655265370176;8794701159747 -51 27023655265370120;331200305415601 -52 2702365526\
    5370113;-30903333251629625539629 -78 27023655265370112;11957307137397 -51 2702365526330572\
    8;-14656355804709 -51 27023655263273472;-11822116092363 -51 27023655263273024;76690205097\
    9 -45 27023655263272961;17303296598681 -52 27023655261208576;-18140026143377 -51 270236552\
    61176320;7210510710765 -49 27023655261175872;-12005661047043 -52 27023655261175816;7185886\
    002109 -50 27023655261175809;-5794242534677 -51 27023655206682624;70511402906559 -52 27023\
    655206653952;84668685218787 -52 27023655206650368;12794331655703 -51 27023655206649920;-10\
    594045009105 -50 27023655206649857;2924561689037203969299 -77 27023655206649856;3010994755\
    7555 -52 27023655202488320;30793695644183 -51 27023655202459648;-231740136387731 -52 27023\
    655202456064;42322988410087 -51 27023655202455616;-669067423273 -44 27023655202455560;-127\
    42865172457 -52 27023655202455553;-13364349155639372989371 -77 27023655202455552;862791558\
    4975 -50 27023655198294016;57779586220325 -52 27023655198265344;149560182815 -52 270236551\
    98261760;-7623991152689 -51 27023655198261312;-172494956085237 -52 27023655198261249;-3051\
    733873140773070273 -77 27023655198261248;11456286177155 -50 27023655194099712;-75976384157\
    09 -49 27023655194067456;69343692339879 -51 27023655194067008;1985841522541 -49 2702365519\
    4066952;19236775485109 -51 27023655194066945;28678579900225 -52 27023655192002560;65918880\
    19905 -51 27023655191969856;363656691787773 -52 27023655191969793;51595223347629 -52 27023\
    655139545088;-16513334658693 -50 27023655139541504;-7631131092767 -50 27023655139541056;24\
    986791040645 -51 27023655139540993;793298562106587957693 -76 27023655139540992;45001766861\
    871 -51 27023655135379456;1469521389011 -48 27023655135350784;-47487664195481 -52 27023655\
    135347200;14492001365741 -49 27023655135346752;49947035099625 -51 27023655135346696;657701\
    23783165 -52 27023655135346689;-12583742735364495561321 -77 27023655135346688;102558142767\
    893 -52 27023655131156480;-2426333153087 -47 27023655131152896;3628800882915 -51 270236551\
    31152448;70993436421933 -51 27023655131152385;-1540184302969664721183 -75 2702365513115238\
    4;53241606452469 -52 27023655126990848;5813035518815 -49 27023655126958592;4186626939463 -\
    50 27023655126958144;-456293070455 -46 27023655126958088;19364861809215 -50 27023655126958\
    081;50339702360595 -52 27023655124893696;3055180664911 -51 27023655124861440;351938884484\
    3 -50 27023655124860992;-26581701891559 -50 27023655124860929;3414091832533 -50 2702365512\
    2764288;21907165650163 -51 27023655122763777;-11098092092401 -51 27023653528932352;1122866\
    2026783 -50 27023653528928320;-1055580100201 -51 27023653528928257;-241059868497938612031 \
    -76 27023653528928256;10464365393107 -50 27023653126307840;33494862943623 -52 270236531262\
    79168;-226501611120807 -52 27023653126275584;-99330278740861 -52 27023653126275136;-131235\
    340061323 -51 27023653126275080;-6297406064487 -50 27023653126275073;381953026183718112368\
    7 -76 27023653126275072;-37651866358021 -51 27023653124182016;-24530669322439 -52 27023653\
    124177984;-145196768051657 -51 27023653124177921;-4888845029890762818423 -76 2702365312417\
    7920;-19900731952265 -51 27023653122084864;-104158142023165 -52 27023653122080832;-9784028\
    1500211 -51 27023653122080776;-18396129820807 -50 27023653122080769;-305108841409895089612\
    5 -75 27023653122080768;-37414243468485 -52 27023653115822080;-15717692832051 -51 27023653\
    115789824;962900567863 -48 27023653115789376;30166639187911 -51 27023653115789313;42266348\
    33470925749419 -77 27023653115789312;-24839381357547 -52 27023653113724928;-5520161878337 \
    -49 27023653113692672;22004524965029 -52 27023653113692224;15027308191473 -51 270236531136\
    92168;7701481283111 -50 27023653113692161;4424396516490552836871 -77 27023653113692160;628\
    29441308157 -52 27023653059198976;2126702897 -44 27023653059170304;10528014594351 -49 2702\
    3653059166720;2642160911631 -49 27023653059166272;-975008622383 -51 27023653059166209;1584\
    32084232085859083 -74 27023653059166208;134965255928167 -52 27023653055004672;147084811736\
    9 -50 27023653054976000;-6328737132305 -52 27023653054972416;-91500129231237 -51 270236530\
    54971968;-32631082149407 -51 27023653054971912;30932776678581 -51 27023653054971905;262735\
    726147339509411 -76 27023653054971904;-16165226963563 -51 27023653050781696;-2055419468501\
    9 -52 27023653050777664;-5892672747755 -49 27023653050777601;232105615523965298389 -75 270\
    23653050777600;2292880939209 -49 27023653046616064;13732695750461 -50 27023653046583808;-1\
    43919224799 -52 27023653046583360;35782658451873 -50 27023653046583304;-4153030220171 -48 \
    27023653046583297;-16964628342858065686237 -78 27023653046583296;54228134431319 -52 270236\
    53044518912;-11308008034867 -51 27023653044486656;1496817587595 -49 27023653044486208;1161\
    9180695369 -51 27023653044486145;-4191163961758600615935 -78 27023653044486144;72992232156\
    53 -50 27023652924952576;-44578031161727 -52 27023652924948544;16197329123299 -51 27023652\
    924948481;1626356622184640149713 -77 27023652924948480;-31170474535865 -52 270236529123983\
    36;19623987446555 -50 27023652912366080;-28856596048475 -52 27023652912365632;-20338391146\
    079 -49 27023652912365576;-14685723690465 -50 27023652912365569;-6180662603720870432895 -7\
    7 27023652912365568;38240741955197 -52 27023652910301184;-12937184915 -47 2702365291026892\
    8;-7460362907059 -50 27023652910268480;-17644771483081 -50 27023652910268417;-216813880070\
    34701923 -77 27023652910268416;1070082045671313641571 -75 27023651381448704;81904112048807\
    30948785 -77 27023651381444672;-14707160655214838480177 -77 27023651381444609;535197846746\
    983122422160232155 -103 27023651381444608;-10237533456213799492469 -77 27023650978824192;7\
    314777498411877480807 -76 27023650978795520;795649264986127816871 -75 27023650978791936;-2\
    4614350465761675249143 -77 27023650978791488;23287768553806471990393 -77 27023650978791432\
    \x3b2284239867227623919191 -74 27023650978791425;1302335658151522596055520788449 -103 2702\
    3650978791424;-3808322198649866573337 -77 27023650976698368;16313767685012779494223 -77 27\
    023650976694336;-96012765004550033117517 -77 27023650976694273;-51107302014633994907268547\
    59381 -103 27023650976694272;6219745021451325402857 -76 27023650974601216;-772704766122216\
    909499 -75 27023650974597184;-14084181715664223561845 -75 27023650974597128;-6562551850500\
    990532817 -75 27023650974597121;-2344294342420461138264904807551 -102 27023650974597120;-1\
    0108834742701223104903 -77 27023650968338432;-2515251280019533871541 -77 27023650968306176\
    \x3b13264729827780047928109 -77 27023650968305728;-12758807689127280317435 -77 27023650968\
    305665;-78772707161820556401632169873 -102 27023650968305664;-8210390738899969110933 -77 2\
    7023650966241280;-2017723160723471369823 -76 27023650966209024;-2859029848886361252721 -7\
    7 27023650966208576;2758289240778636132871 -77 27023650966208520;-1867818923978233005797 -\
    77 27023650966208513;246052439312793653989322342469 -102 27023650966208512;-57381972001717\
    53819183 -77 27023650911715328;-499998530867018792619 -75 27023650911686656;97999939990405\
    46945965 -77 27023650911683072;-22620462714119363503265 -77 27023650911682624;293212075591\
    07090483497 -77 27023650911682561;601584037238278908735898046187 -104 27023650911682560;18\
    905395182569913919509 -76 27023650907521024;11813847756433982216635 -76 27023650907492352;\
    -11857586835063927040945 -77 27023650907488768;-2434252640729126301025 -75 270236509074883\
    20;-2368522788722326040155 -73 27023650907488264;-29255052040777389184743 -77 270236509074\
    88257;-191625957008463051690336981467 -99 27023650907488256;15468707670147481671657 -77 27\
    023650903298048;-8466826213881514591443 -76 27023650903294016;10760425181657278071455 -77 \
    27023650903293953;-1328969426038576702816871965161 -103 27023650903293952;-408714132812167\
    5881587 -76 27023650899132416;7222199737845276172413 -77 27023650899100160;-50187684781330\
    71570545 -77 27023650899099712;-35897191541801604232233 -77 27023650899099656;-11672670816\
    86695095349 -74 27023650899099649;-1887719147015338379307578916383 -104 27023650899099648;\
    5152937466066492820483 -77 27023650897035264;-332855310063173714709 -77 27023650897003008;\
    -12365255958021089587641 -77 27023650897002560;-2129446908241932135463 -77 270236508970024\
    97;6365531633543586826605818687 -99 27023650897002496;1632976811885 -49 27023649233965056;\
    -33338930318221 -51 27023649233961472;2143016866413 -49 27023649233961024;-56219297011191 \
    -51 27023649233960961;2585131625915651300397 -76 27023649233960960;-154473532954233 -51 27\
    023648831340544;52212404203103 -51 27023648831311872;17796762422375 -51 27023648831308288;\
    -20842097908263 -49 27023648831307840;67474370058539 -51 27023648831307784;36783161340469 \
    -50 27023648831307777;-938079835348638204495 -75 27023648831307776;13804314516851 -50 2702\
    3648829214720;3910618054887 -49 27023648829211136;9199837878097 -51 27023648829210688;-172\
    976047120279 -51 27023648829210625;-17525712979218623521251 -77 27023648829210624;74282300\
    075217 -51 27023648827117568;-11138436055361 -50 27023648827113984;92341748570909 -51 2702\
    3648827113536;-86671387823981 -51 27023648827113480;-27171834023359 -49 27023648827113473;\
    -2194015789486670366217 -76 27023648827113472;1802177168447 -48 27023648820854784;16995561\
    5891 -46 27023648820822528;-33837000475405 -50 27023648820822080;14228256574175 -49 270236\
    48820822017;12511129292500181536011 -77 27023648820822016;-4263693325461 -50 2702364881875\
    7632;39692514462877 -51 27023648818725376;-10851951071483 -50 27023648818724928;1870675411\
    61 -48 27023648818724872;3118280110015 -47 27023648818724865;3640135105031552222277 -75 27\
    023648818724864;-27897549762525 -50 27023648697122816;1469468571867 -49 27023648697094144;\
    1949292090699 -50 27023648697090560;-62153214765787 -51 27023648697090112;-398985615633 -5\
    1 27023648697090049;1729220940262981208041 -76 27023648697090048;101832782018091 -51 27023\
    648692928512;35784845259865 -51 27023648692899840;-16297411030325 -48 27023648692896256;-1\
    092738565451 -50 27023648692895808;-5146396497503 -49 27023648692895752;-29439842175201 -5\
    1 27023648692895745;-7014057875770453644297 -78 27023648692895744;19002552338557 -51 27023\
    648688705536;-23481454961549 -51 27023648688701952;-3218434807903 -49 27023648688701504;-2\
    9930251989993 -51 27023648688701441;-1344870702649111315951 -78 27023648688701440;-3566233\
    2151241 -50 27023648684539904;111757188947353 -51 27023648684507648;35367515402509 -51 270\
    23648684507200;62638685494953 -51 27023648684507144;-58774667016829 -51 27023648684507137;\
    5569471648524187430015 -77 27023648684507136;-6555502447035 -49 27023648680345600;78023457\
    66877 -49 27023648680313344;-2910512325727 -50 27023648680312896;3446425915017 -48 2702364\
    8680312833;-633635251497141599405 -77 27023648680312832;204548799635 -49 27023648629985280\
    \x3b1401859458929 -47 27023648629981696;-3374326908805 -50 27023648629981248;329789049061\
    5 -48 27023648629981185;-1142457859680711527499 -77 27023648629981184;5879405894425 -49 27\
    023648617431040;-2782321371115 -49 27023648617398784;-2628020175853 -51 27023648617398336;\
    9625389618679 -51 27023648617398280;-9257794716829 -51 27023648617398273;12162377962897699\
    5825 -74 27023648617398272;9364466573437 -50 27023648613236736;7591247856555 -49 270236486\
    13204480;1603686770067 -49 27023648613204032;2037451006985 -51 27023648613203969;-22431528\
    19683137584571 -77 27023648613203968;31230106735792013067699 -77 27023647086481408;-664833\
    00187355603437 -73 27023647086477824;64723331267137728733 -75 27023647086477376;5656174736\
    980648308325 -77 27023647086477313;368210248533397479971919510717 -103 27023647086477312;3\
    4444078624952810359937 -77 27023646683856896;10891743861932832089963 -75 27023646683828224\
    \x3b9373198434540520577327 -77 27023646683824640;3089306822500093013071 -75 27023646683824\
    192;-5177438908026236118547 -75 27023646683824136;-813036056983924093993 -76 2702364668382\
    4129;-3455307532471981163630942841279 -103 27023646683824128;31981134693490920791859 -76 2\
    7023646681731072;5589667245809434943741 -77 27023646681727488;-875391672602191601027 -74 2\
    7023646681727040;4985685481607347108587 -75 27023646681726977;7902524768008776234899505054\
    21 -103 27023646681726976;825556171706677447593 -75 27023646679633920;76306684366586718991\
    7 -75 27023646679630336;-2284585953632916795881 -76 27023646679629888;68459743794524226792\
    5 -76 27023646679629832;2854209037961438978819 -76 27023646679629825;311169585125199055445\
    603329917 -102 27023646679629824;510794463526923790387 -71 27023646673371136;1092102686572\
    195 -52 27023646673342464;7428365453260084708297 -77 27023646673338880;1845388662134876319\
    507 -77 27023646673338432;1793338601798969405653 -77 27023646673338369;2126123217365922069\
    24116526177 -103 27023646673338368;5760469752743878397519 -76 27023646671273984;7997728164\
    847023282707 -77 27023646671241728;-1413035095209257092985 -77 27023646671241280;715235439\
    3588624837217 -76 27023646671241224;-872453968598628868413 -77 27023646671241217;753624298\
    837259718637948071711 -102 27023646671241216;28403470001833669199565 -77 27023646549639168\
    \x3b1298427448162199542915 -73 27023646549610496;-6541101378400945880315 -76 2702364654960\
    6912;-687643270850170356955 -77 27023646549606464;-6073308861083735764185 -76 270236465496\
    06401;2021395001703446178578610094545 -104 27023646549606400;4404083583942102906203 -75 27\
    023646545444864;31880736693610414827121 -77 27023646545416192;9824253854735578241497 -77 2\
    7023646545412608;758721245933191890753 -73 27023646545412160;-13442807786732498582719 -77 \
    27023646545412104;-45291518007300625111 -74 27023646545412097;-203903742224766924790867896\
    7919 -104 27023646545412096;5085753454394586514495 -75 27023646541221888;-3915255440004624\
    075775 -76 27023646541218304;-801252417197488379875 -75 27023646541217856;9491968895418283\
    318237 -77 27023646541217793;-75379597999821425024186922333 -100 27023646541217792;-209655\
    7893432433800109 -77 27023646537056256;465670755864453 -51 27023646537027584;-366442960359\
    771461603 -77 27023646537024000;-5035224968475043152011 -76 27023646537023552;219231094271\
    23835385767 -77 27023646537023496;11999759935174784962801 -77 27023646537023489;-527468523\
    076459085232190731077 -103 27023646537023488;832580942399458943061 -77 27023646532861952;1\
    98285391589389 -51 27023646532833280;-504758025631014242685 -76 27023646532829696;41805837\
    075033170451 -70 27023646532829248;979610894318897526565 -76 27023646532829185;11621551112\
    03794290014893301551 -104 27023646532829184;-1595910481211 -50 27023588970201152;407754702\
    8035 -48 27023588970201096;380632632931 -50 27023588970201089;2053860670311 -50 2702358870\
    1765696;3276276539521 -48 27023588701765640;-4028049729159 -51 27023588701765633;430972026\
    6981 -50 27023588699668544;7424164949379 -50 27023588699668488;7265710021711 -51 270235886\
    99668481;3578440165331 -49 27023588697571392;-11521789351481 -51 27023588697571336;6119275\
    175579 -50 27023588697571329;6813667552707 -51 27023588691279936;-7542602980437 -51 270235\
    88691279873;12261225955145 -51 27023588689182784;264614862673 -51 27023588689182728;814737\
    210717 -46 27023588689182721;-2906150440233 -50 27023588567548416;-13338386166559 -51 2702\
    3588567547905;17399534390239 -51 27023588563354112;-316113296199 -51 27023588563353664;-98\
    07892725457 -51 27023588563353608;31928597327195 -51 27023588563353601;2470607211699 -49 2\
    7023588554965504;-5927750559701 -49 27023588554965056;19693404036359 -51 27023588554965000\
    \x3b246837063385 -44 27023588554964993;2433405364393 -51 27023588552867904;11646794966223 \
    -51 27023588552867841;-8502595905 -40 27023588550771200;1519278250399 -49 2702358855077068\
    9;6383812176403 -51 27023588500439104;120364735517 -51 27023588500439041;-2772888083745 -5\
    0 27023588487856192;9037042358711 -51 27023588487856136;2596532631891 -50 2702358848785612\
    9;1939952427635 -50 27023588483662336;313730522735 -50 27023588483661888;21257679059739 -5\
    1 27023588483661825;-8830167084573 -51 27023586822717504;39049423995295 -50 27023586822717\
    448;82168945713037 -51 27023586822717441;6102175051053 -50 27023586554282048;6648813014381\
    7 -51 27023586554281992;37219634864063 -51 27023586554281985;25819948544147 -51 2702358655\
    2184896;-15480706755373 -51 27023586552184840;-6504254364833 -50 27023586552184833;-100478\
    5506971 -48 27023586550087744;-1711062502781 -46 27023586550087688;-66700097535 -44 270235\
    86550087681;-11822116092363 -51 27023586543796288;18558042144593 -51 27023586543796225;721\
    0510710765 -49 27023586541699136;6837087612487 -51 27023586541699080"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "27751792493351 -51 27\
    023586541699073;-1379029363819 -48 27023586420064768;10165621255493 -51 27023586420064257;\
    886809668831 -50 27023586415870464;-933285682605 -48 27023586415870016;12125399395 -47 270\
    23586415869960;65484315356777 -51 27023586415869953;69343692339879 -51 27023586407481856;4\
    186626939463 -50 27023586407481408;-11606651424831 -51 27023586407481352;42469811395739 -5\
    0 27023586407481345;3519388844843 -50 27023586405384256;-8609818791739 -50 270235864053841\
    93;6591888019905 -51 27023586403287552;17301662571989 -48 27023586403287041;-410716825777\
    7 -49 27023580514516992;-1640671464261 -48 27023580514484736;-3663841810229 -48 2702358051\
    4484288;-22574714275193 -51 27023580514484225;90974597196738720465 -76 27023580514484224;1\
    9325294408295 -51 27023580380299264;-23133251115853 -51 27023580380267008;-601558371645 -4\
    6 27023580380266560;5229141112761 -49 27023580380266504;-622129698765 -50 2702358038026649\
    7;-1539912525226765795833 -77 27023580380266496;-110574668462395 -51 27023580111863808;521\
    62810594841 -51 27023580111831552;-48454700785909 -51 27023580111831104;40074711656807 -5\
    1 27023580111831048;3566632736889 -50 27023580111831041;2777986901267496033297 -75 2702358\
    0111831040;22760956978009 -50 27023580109766656;-17322188101149 -51 27023580109734400;1955\
    5104127229 -50 27023580109733952;-71915975019891 -51 27023580109733896;-13097568939437 -5\
    0 27023580109733889;-77135730533802512481 -75 27023580109733888;15476130940465 -51 2702358\
    0107669504;-77420739183913 -51 27023580107637248;-1147013730749 -51 27023580107636800;-148\
    66295726791 -48 27023580107636744;-13585798446931 -49 27023580107636737;-55477182982465130\
    39469 -77 27023580107636736;-2286201886557 -51 27023580101378048;9007201819497 -50 2702358\
    0101345792;-6539133875349 -51 27023580101345344;34050638916219 -51 27023580101345281;99848\
    4668658664943301 -76 27023580101345280;1496611667451 -51 27023580099280896;-8049181619637 \
    -51 27023580099248640;-2765628504129 -49 27023580099248192;-11413240188519 -50 27023580099\
    248136;1357484851131 -49 27023580099248129;2786121634801956836931 -76 27023580099248128;-3\
    4169897838615 -50 27023579977646080;39575948956537 -50 27023579977613824;-62890088998903 -\
    51 27023579977613376;-19419712619427 -51 27023579977613313;-1877282292022110981557 -78 270\
    23579977613312;35005664252525 -51 27023579973451776;-57449539954209 -51 27023579973419520;\
    263222966765 -51 27023579973419072;-9311225036851 -50 27023579973419016;608157412183 -48 2\
    7023579973419009;-8927239359861949636293 -78 27023579973419008;12668845510941 -51 27023579\
    965063168;16137353829869 -49 27023579965030912;6404906690047 -50 27023579965030464;3312158\
    3112643 -50 27023579965030408;-5974412185027 -48 27023579965030401;8177149080313470575749 \
    -78 27023579965030400;6680530326235 -51 27023579960868864;1042173929809 -51 27023579960836\
    608;-1545804585671 -49 27023579960836160;17079560895 -49 27023579960836097;-14130447237128\
    44573495 -76 27023579960836096;-15120390621845 -51 27023579910537216;2821607109599 -51 270\
    23579910504960;-52215743418997 -51 27023579910504512;31593310893213 -51 27023579910504449;\
    501181042666478577039 -77 27023579910504448;8674485373515 -49 27023579897954304;1270119634\
    167 -49 27023579897922048;1808966916715 -47 27023579897921600;-50120464374651 -50 27023579\
    897921544;-40675988621585 -51 27023579897921537;-531026475243366165609 -76 270235798979215\
    36;13305429764489 -51 27023579893760000;10041495897225 -51 27023579893727744;-110920948441\
    53 -51 27023579893727296;-6065277691231 -51 27023579893727233"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 1824).take 103) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0232Slice003.rows).drop 288).take 103 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 288 103
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0232Slice005.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 13276).take 499) =
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.rows ++
        EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.rows).drop 476).take 499 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 476
    499 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice025.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0233Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge02Part0233Slice032.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 602
    (certificateNumeral% "458554462491053128811591457531599325842491931016997682307579169777501\
    061990316671712807369064062930862470406365084287669513594502")
    ((EN.Certificate.ReplayResidualRows.Merge02Part0232.rows.drop 1824).take 103)
      ((EN.Certificate.ReplayResidualRows.Merge02Part0233.rows.drop 13276).take 499) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge03Part0116Slice029
end
end
