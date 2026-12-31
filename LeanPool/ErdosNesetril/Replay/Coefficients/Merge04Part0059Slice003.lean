/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0118
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0116
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge04Part0059Slice003 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 1536).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 2048).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice005.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 2560).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice006.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 3072).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice007.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 3584).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice008.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 4096).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice009.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 4608).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice010.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 5120).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice011.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 5632).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice012.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 6144).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice013.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 6656).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice014.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 7168).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 7680).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 8192).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 8704).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice018.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 9216).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018
end
end

/- ENReplay.Coefficients.Merge04Part0059Slice019 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice019.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength (by decide))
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
    [] ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 9728).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "860742681652335 -51 2994345;938977390\
    74005 -51 2994341;149278404021781 -49 2994283;36017691747367 -47 2994281;329822832746787 -\
    51 2994280;-5617137119843 -49 2994277;398181050076915 -50 2994275;452996889199647 -51 2994\
    251;969892462336843 -51 2994249;1167251427429327 -51 2994248;40577078316443 -50 2994246;-3\
    33545297652185 -51 2994245;316082339121565 -51 2994243;43272877312323 -49 2994242;69258932\
    9821 -44 2992299;-453249204647347 -51 2992297;341228713134843 -51 2992293;-2692239281111 -\
    48 2992235;162385731629483 -50 2992233;1730504345965 -48 2992229;-8643817155239 -51 299217\
    1;-317374408862279 -51 2992169;35308051795943 -50 2992168;-50833866972689 -51 2992166;-317\
    0856339111 -51 2992165;-1538009567279 -47 2992163;-87269274540943 -51 2992161;290969724088\
    475 -50 2943339;390981800139667 -51 2943243;48732447717873 -48 2943241;-38889034904645 -4\
    8 2943240;140283542639957 -50 2943147;37791609701829 -50 2943144;-63691272784897 -50 29430\
    83;66052422578213 -49 2943081;-93593978048695 -51 2943080;63890070629619 -51 2943077;76879\
    2031037 -48 2943076;-163712809271857 -51 2943075;-100953418679899 -50 2943019;546037941784\
    75 -51 2943016;130597168749725 -51 2943013;-26467925016757 -51 2943011;-245040904251497 -5\
    1 2943009;-7544777246201 -51 2930987;136755433607961 -49 2930985;-12129364376195 -50 29309\
    55;-104317966091527 -50 2930953;350160228079153 -51 2930952;5755635603625 -48 2930859;-149\
    20580591457 -47 2930857;147564402440991 -50 2930856;63940492902887 -49 2930853;12053022678\
    7 -46 2930795;-29970700136341 -50 2930793;72094988886211 -49 2930792;309317887240831 -51 2\
    930789;435995639065173 -51 2930787;-10518248976747 -51 2930731;29916625622005 -49 2930729;\
    190620008305175 -51 2930728;249175022778605 -49 2930725;721417074153 -50 2930723;101442089\
    2050159 -52 2930722;-36206943873045 -49 2930721;80407448935523 -50 2927979;35818139607896\
    7 -51 2927915;-50076170372321 -51 2927913;132926154636701 -51 2927883;66447228793335 -51 2\
    927881;42431291493695 -51 2927787;36419051719 -43 2927785;28205696934247 -51 2927784;71147\
    198808853 -51 2927723;6340805561481 -49 2927721;23006480283817 -50 2927717;13154445346812\
    1 -50 2927659;120969033469721 -51 2927657;65114176809163 -51 2927656;9104051321519 -49 292\
    7653;63721172868469 -51 2927651;116609279455845 -51 2927649;50872824266481 -49 2927627;638\
    5283102391 -48 2927625;9412938124135 -49 2927624;4120075103901 -47 2927621;6709701271377 -\
    50 2927619;52640154895005 -51 2927617;13067166190565 -51 2927616;-74221947136543 -51 29269\
    55;-117697448517711 -50 2926891;-60490023569187 -51 2926889;-30948518807687 -51 2926859;-5\
    5626725583401 -51 2926857;3780705908583 -48 2926856;103648611221537 -51 2926763;-126873846\
    096933 -50 2926761;-36515928423265 -50 2926760;-273731046057323 -51 2926699;204124799439 -\
    43 2926697;-152692048935415 -50 2926696;-162948191934919 -50 2926693;-43578337520621 -50 2\
    926691;16851913805395 -51 2926635;81446458458539 -49 2926633;64723502834975 -51 2926632;13\
    3427470674619 -51 2926629;-8271015252933 -51 2926627;-96091941065081 -49 2926625;352527480\
    66215 -51 2615563;-11036327551421 -50 2615560;48105656098221 -51 2615531;13680843424399 -4\
    8 2615528;-61690766349991 -51 2615527;23578955561141 -51 2615496;93576613683459 -51 261549\
    5;37361366759139 -51 2615435;122385690087467 -50 2615432;-140928072298559 -51 2615431;4458\
    1215318009 -51 2615430;-40314978616953 -48 2615429;5046964313361 -48 2615428;-441852898449\
    53 -51 2615403;-15301101184941 -51 2615400;775383533463 -45 2615399;2493819800533 -50 2615\
    398;-175364259820049 -51 2615396;52888829928965 -51 2615395;991845236127 -47 2615336;-1688\
    096700511 -51 2615335;39419482178303 -51 2615332;-17482232078605 -50 2615331;-317772399153\
    7 -51 2613515;2606455203945 -48 2613512;5191086583713 -51 2613451;20206721039695 -51 26134\
    48;183495439309185 -50 2613447;25163570497181 -51 2613446;9106605743667 -48 2613387;-20711\
    5384068361 -51 2613384;-173783268424539 -50 2613382;428567273246705 -51 2613381;-227234596\
    5755 -48 2613380;-11320344903889 -51 2613355;-9063525873105 -50 2613352;-4592154349673 -4\
    9 2613350;4153108197187 -51 2613348;3726058039771 -51 2613347;-5258224656721 -49 2611467;-\
    96292078242499 -51 2611464;-7098359264501 -51 2611403;78890722626151 -50 2611400;-49706721\
    187749 -51 2611399;23663565079323 -49 2611398;11024240202307 -49 2611339;-56987815475715 -\
    51 2611336;-59836440615753 -51 2611334;-47894673022299 -49 2611333;65217710921751 -51 2611\
    332;2888654369121 -50 2611243;20471309096157 -49 2611240;-21614757390103 -49 2611239;60896\
    111274425 -50 2611238;38309035884855 -51 2611236;-6721630368735 -50 2611234;4089915408277 \
    -47 2611233;588806936075 -44 2607371;70048448126281 -50 2607368;5309201612253 -48 2607336;\
    6284313829173 -51 2607307;18012225042071 -51 2607304;34965433195763 -51 2607303;6548268214\
    13 -47 2607302;2800597687105 -47 2607243;6346026028861 -51 2607240;42032449471847 -50 2607\
    239;35093961129867 -51 2607238;342686473230669 -51 2607237;-44206801450673 -50 2607236;335\
    8677557361 -49 2607147;58322074121115 -51 2607144;-1724904965939 -51 2607143;2700697697042\
    5 -51 2607142;22565338147855 -50 2607140;-22884969678925 -51 2607137;24682660338445 -50 24\
    86539;-239055417811827 -51 2486536;546415222698025 -51 2486472;-228766126871547 -50 248647\
    0;126895955939905 -51 2486408;531899917698247 -50 2486406;-240857895033089 -50 2486405;300\
    645638425609 -51 2486404;-115895444664739 -50 2486347;-98627912596433 -51 2486344;28061382\
    9888729 -50 2486342;-162086440829327 -51 2486340;-13712846602569 -49 2486339;-221083886584\
    361 -51 2486338;9827171827651 -49 2480395;194305783288619 -51 2480392;4145371206685 -51 24\
    80331;-5923344743425 -50 2480328;126418167336649 -51 2480326;44919012262405 -50 2480267;40\
    359120284899 -51 2480264;21397746604867 -48 2480262;258342168347117 -51 2480261;-194612854\
    1767 -49 2480260;4741577795655 -49 2480200;7922771301191 -51 2480198;23630509149443 -48 24\
    80196;5110787137513 -47 2480171;39840050513065 -51 2480168;142467690201695 -51 2480166;204\
    359340993153 -51 2480164;31256799225125 -50 2480162;184706520984287 -51 2480161;1129360462\
    4213 -48 2478443;5115478021865 -50 2478347;160992130787889 -52 2478344;92525223742529 -51 \
    2478283;113888799063583 -51 2478280;232068258985445 -52 2478278;2517086024261 -48 2478219;\
    153097190689283 -50 2478216;-38627142728257 -50 2478214;417813697495291 -51 2478213;-23451\
    138835339 -51 2478212;-88514967764423 -51 2478155;-65128223112187 -50 2478152;560560608138\
    65 -50 2478150;-564501693535 -43 2478148;85736588078183 -50 2478146;-43529142431355 -51 24\
    75371;-34638174690457 -51 2475275;194342493023203 -51 2475211;-5987552423089 -50 2475208;1\
    4003225348671 -48 2475206;733846604036109 -51 2475147;25614300972237 -51 2475144;189924798\
    699583 -51 2475142;-35194885056983 -51 2475141;-54461551739603 -50 2475140;64078326772127 \
    -49 2475019;62646410043141 -50 2475016;53581618381507 -51 2475014;78323403429611 -51 24750\
    12;-44018180915473 -50 2475008;159250419077737 -51 2411787;361442204570597 -51 2411784;263\
    993854251299 -51 2411656;12887109679515 -48 2411653;63127624342107 -51 2411531;74181261723\
    349 -51 2411528;-79076829106041 -51 2411524;-13060144571239 -51 2411521;81863918463005 -5\
    0 2411520;-122869111270707 -50 1030313;2519835689610975 -52 1030309;746726638708537 -51 10\
    30185;668427450523411 -51 1030183;125840698519137 -51 1030182;46927591218693 -51 1030181;1\
    19000893564693 -48 1030178;112389953913047 -49 1030177;-37176840340823 -47 514312;27680932\
    560215 -47 514248;-254253205497689 -51 514247;-320443080548233 -51 514246;56693514760287 -\
    48 514184;-149221007808841 -49 514182;-619976476624611 -50 514181;-27993346558807 -51 5141\
    80;245156104783467 -51 514088;-333504849993411 -51 514087;-121170367508477 -51 514086;-139\
    968859981705 -51 514084;-67772959110195 -50 514082;-190083326927645 -50 514081;-1944046366\
    92765 -51 510087;155065986829613 -50 510085;-275917945189 -47 510084;-208836016355265 -51 \
    509991;-11576860115337 -51 509990;-35029193610329 -51 509988;-55034630887281 -51 509985;12\
    1833157858295 -50 256231;-136476904359015 -51 256199;123952508003733 -50 256198;-836341251\
    21115 -50 256103;27644590136107 -49 256102;853997201236301 -52 256100;63940492902887 -49 2\
    56099;-842052970463 -46 256039;23802204812743 -49 256038;116437144384449 -51 256035;262030\
    682608759 -51 256033;10482474393047 -51 27036989542891521;65798584936757 -52 2703698954079\
    4376;47218238915277 -51 27036989540794369;-6292523468617 -51 27036989406576648;56620988182\
    61 -51 27036989406576641;2420722542527 -48 27036989402382337;7689634416437 -50 27036989006\
    020616;11053424683173 -50 27036989006020609;3896999169997 -51 27036989003923464;8888700526\
    641 -51 27036989003923457;-1597935072629 -50 27036988999729160;-167086930173 -45 270369889\
    99729153;12304114792473 -51 27036988997632001;20619420166945 -51 27036988995534856;1182375\
    8229631 -50 27036988995534849;28615355903677 -51 27036988871802888;387965993185 -49 270369\
    88871802881;1177455097665 -49 27036988869705736;4433802301975 -50 27036988869705729;606858\
    1274177 -51 27036988865511432;1100356467537 -51 27036988865511425;2247715609427 -51 270369\
    88863414280;-2542867430605 -50 27036988863414273;-2608053775027 -51 27036988861317128;8688\
    416244085 -51 27036988861317121;-957249257271 -50 27036988859219969;32803421229623 -52 270\
    36988857122824;21270492622079 -51 27036988857122817;10482474393047 -51 27036987395407873;6\
    5798584936757 -52 27036987393310728;47218238915277 -51 27036987393310721;-6292523468617 -5\
    1 27036987259093000;5662098818261 -51 27036987259092993;2420722542527 -48 2703698725489868\
    9;7689634416437 -50 27036986858536968;11053424683173 -50 27036986858536961;3896999169997 -\
    51 27036986856439816;8888700526641 -51 27036986856439809;-1597935072629 -50 27036986852245\
    512;-167086930173 -45 27036986852245505;12304114792473 -51 27036986850148353;2061942016694\
    5 -51 27036986848051208;11823758229631 -50 27036986848051201;28615355903677 -51 2703698672\
    4319240;387965993185 -49 27036986724319233;1177455097665 -49 27036986722222088;44338023019\
    75 -50 27036986722222081;6068581274177 -51 27036986718027784;1100356467537 -51 27036986718\
    027777;2247715609427 -51 27036986715930632;-2542867430605 -50 27036986715930625;-260805377\
    5027 -51 27036986713833480;8688416244085 -51 27036986713833473;-957249257271 -50 270369867\
    11736321;32803421229623 -52 27036986709639176;21270492622079 -51 27036986709639169;1308592\
    6029355 -51 27036852171046920;40044532299853 -51 27036852171046913;-65873030974087 -51 270\
    36851902611520;1296129299653 -49 27036851902611464;11100671564717 -50 27036851902611457;50\
    4971780757 -46 27036851900514312;-1573744442531 -48 27036851900514305;21701389183587 -51 2\
    7036851894222912;27568998389823 -51 27036851894222849;7219526282093 -51 27036851835502656;\
    -21783746645543 -51 27036851835502600;-4979108689903 -51 27036851835502593;-3159750193833 \
    -49 27036851833405504;-7980117892025 -51 27036851833405448;-12933568520593 -50 27036851833\
    405441;-2638374986703 -49 27036851829211144;187509129917 -46 27036851829211137;-4532341457\
    479 -48 27036851827114048;-32077863172565 -50 27036851827113985;2251359851579 -50 27036851\
    825016896;2047530992569 -51 27036851825016833;-1394606131897 -51 27036851701284872;8218909\
    93457 -47 27036851701284865;-14355859541587 -50 27036851692896320;-33901601443519 -51 2703\
    6851692896257;2643949078403 -49 27036851690799168;-761132606325 -49 27036851690799105;-211\
    88438500875 -50 27036851634176008;874392972615 -48 27036851634176001;306783769805 -47 2703\
    6851625787456;1581307565463 -47 27036851625787400;1656791251453 -50 27036851625787393;-131\
    41124584495 -51 27036851623690304;12411219294435 -51 27036851623690248;-39204001823653 -5\
    1 27036851623690241;-9480410704711 -51 27036851619495944;238070511197 -46 2703685161949593\
    7;-19654827517979 -51 27036851499958336;-1722316476737 -50 27036851499958280;2191502595257\
    9 -51 27036851499958273;12292668478191 -51 27036851497861184;3022078513049 -51 27036851497\
    861128;7576674071921 -51 27036851497861121;8192046399127 -51 27036851493666880;-9036828098\
    853 -51 27036851493666824;-9115225787027 -50 27036851493666817;-237127050021 -48 270368514\
    91569728;7448849162331 -50 27036851491569672;-714444275489 -48 27036851491569665;-10593249\
    208153 -50 27036851489472576;-10175941485587 -51 27036851489472520;-21519640270593 -51 270\
    36851489472513;-12445485410145 -51 27036851485278272;-3963658068363 -51 27036851485278216;\
    -312866906831 -46 27036851485278209;5310729720529 -50 27036851365740608;168898955727 -45 2\
    7036851365740545;2466102141423 -51 27036851363643456;4610131060547 -50 27036851363643393;-\
    6354863216109 -51 27036851359449152;-10620203154495 -51 27036851359449089;-4534070968517 -\
    50 27036851357352000;-1705838711185 -50 27036851357351937;881291348693 -51 270368513552548\
    48;4452235443745 -51 27036851355254785;12231937257 -49 27036851351060544;-575545588667 -4\
    7 27036851351060481;1296129299653 -49 27036847808970816;-8556927295149 -49 270368478089707\
    53;13085926029355 -51 27036847806874112;30903792958171 -50 27036847806873608;655488895009 \
    -46 27036847806873601;-21783746645543 -51 27036847672656384;-7041432609039 -49 27036847672\
    655880;735679334063 -48 27036847672655873;7699775145221 -49 27036847668461569;-31597501938\
    33 -49 27036847339209216;-21188438500875 -50 27036847339208768;-4653831178123 -51 27036847\
    339208712;646017854009 -48 27036847339208705;7219526282093 -51 27036847337112064;158130756\
    5463 -47 27036847337111616;-21113997836075 -51 27036847337111560;-17945091209969 -51 27036\
    847337111553;-2638374986703 -49 27036847332917760;12411219294435 -51 27036847332917312;207\
    35415623503 -51 27036847332917256;278338453385 -48 27036847332917249;-13141124584495 -51 2\
    7036847328723008;-12518382672313 -51 27036847328722945;2251359851579 -50 27036847322432000\
    \x3b2047530992569 -51 27036847322431496;504971780757 -46 27036847272100352;-1722316476737 \
    -50 27036847272099904;-18074583942789 -50 27036847272099848;38422305134249 -51 27036847272\
    099841;-65873030974087 -51 27036847270003200;7448849162331 -50 27036847270002752;784106068\
    7075 -50 27036847270002696;-12260447049555 -51 27036847270002689;-7980117892025 -51 270368\
    47265808896;-10175941485587 -51 27036847265808448;-32036154184009 -51 27036847265808392;-1\
    1952415630343 -50 27036847265808385;3022078513049 -51 27036847263711296;-2216399223779 -5\
    0 27036847263711233;306783769805 -47 27036847261614592;-9036828098853 -51 2703684726161414\
    4;225182490263 -48 27036847261614088;-31252200020679 -51 27036847261614081;-4532341457479 \
    -48 27036847255323136;-32077863172565 -50 27036847255322632;21701389183587 -51 27036847253\
    225984;27568998389823 -51 27036847253225480;-19654827517979 -51 27036847204991040;-3975975\
    6459985 -51 27036847204990984;-23815310154035 -51 27036847204990977;-1394606131897 -51 270\
    36847202894336;12292668478191 -51 27036847202893888;32662659204595 -51 27036847202893832;3\
    922179926015 -49 27036847202893825;8192046399127 -51 27036847198699584;-13832169513173 -5\
    1 27036847198699528;13989365076791 -50 27036847198699521;-3963658068363 -51 27036847196602\
    880;-237127050021 -48 27036847196602432;-10257357254377 -51 27036847196602376;-33543944631\
    91 -49 27036847196602369;-9480410704711 -51 27036847194505728;-10593249208153 -50 27036847\
    194505280;23570851347359 -51 27036847194505224;-15437573023715 -51 27036847194505217;-1244\
    5485410145 -51 27036847190310976;-5734804155983 -51 27036847190310913;2643949078403 -49 27\
    036847188214272;-761132606325 -49 27036847188213768;-14355859541587 -50 27036847186117120;\
    -33901601443519 -51 27036847186116616;5310729720529 -50 27036847068676608;2466102141423 -5\
    1 27036847068676160;168898955727 -45 27036847068676104;4610131060547 -50 27036847068676097\
    \x3b-6354863216109 -51 27036847064481856;-10620203154495 -51 27036847064481793;88129134869\
    3 -51 27036847053996544;4452235443745 -51 27036847053996040;-4534070968517 -50 27036847051\
    899392;-1705838711185 -50 27036847051898888;12231937257 -49 27036847049802240;-57554558866\
    7 -47 27036847049801736;14735123466159 -51 27036845181239360;7228081694605 -49 27036845181\
    239297;7699775145221 -49 27036845174947848;19512403309283 -51 27036845055410184;3679247184\
    581 -51 27036845055410177;-114187559303 -47 27036845047025664;-5411424160473 -50 270368450\
    47021632;15952594989055 -51 27036845047021576"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 10240).take 298) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.rows).drop 0).take 298 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 298 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "864482410183540199690084971602325239794259631717174354165761943685552\
    6690443558638332723018639799571433745597106876644129989898073774531891430989237737424348\
    0441287570864781743445")
    (EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.take 214)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 10240).take 298) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-1113922750863 -47 27036845047021569;\
    -5093366366985 -48 27036845042831360;-19962470698407 -51 27036845042827328;-747552548971 -\
    48 27036845042827265;-19457213790771 -51 27036845040762880;-5537577447791 -48 270368450407\
    34208;14956981706957 -51 27036845040730624;735679334063 -48 27036845040730176;-13832169513\
    173 -51 27036845040730120;-11779606172665 -50 27036845038665728;-7308030972365 -51 2703684\
    5038633472;-39759756459985 -51 27036845038632968;21763053616489 -51 27036845036539904;6554\
    88895009 -46 27036845036535872;2500163567 -50 27036783109734912;3386346960355 -51 27036783\
    109734408;-29438309589249 -50 27036783109734401;81944386146235 -50 27036783107641344;-1113\
    94633975541 -51 27036783107637312;23471893051987 -51 27036783107637249;-1893410841087 -48 \
    27036783105540608;49690964388441 -50 27036783105540104;-466332820875 -46 27036783105540097\
    \x3b1979789359031 -46 27036782644170752;89616432271459 -51 27036782644167168;569081070045\
    9 -49 27036782644166720;21632664379279 -51 27036782644166664;22026376759235 -51 2703678264\
    4166657;3969458927689 -50 27036782639976448;36642924276079 -51 27036782639972416;552534852\
    52589 -51 27036782639972353;141226203506397 -51 27036782635782144;-8506072953717 -50 27036\
    782635778560;973800699849 -49 27036782635778112;14124311801791 -51 27036782635778056;25197\
    383271579 -51 27036782635778049;-11449894327749 -52 27034790381224448;12951028656363 -52 2\
    7034790381223944;4943471966107 -52 27034790379126848;24892276089287 -52 27034790043582528;\
    -8485306173291 -52 27034790043582472;-2447025977665 -52 27034790041485320;13128048387987 -\
    52 27034790033096712;5412782865015 -50 27034789848547840;-6950711483755 -51 27034789848547\
    336;21723290368535 -52 27034789842256384;7880765699133 -51 27034789842255936;326230906367\
    9 -50 27034789842255880;11698018991159 -52 27034789840159232;4935311706033 -52 27034789840\
    158728;770782107337 -52 27034789835964480;5686498501995 -52 27034789835964424;343604382327\
    7 -51 27034789833867776;26350302794881 -52 27034789833867272;6886869704713 -52 27034789831\
    770624;2843010429969 -51 27034789831770120;7795750882565 -51 27034789827575872;-7791195336\
    377 -52 27034789827575816;1023747802201 -49 27034789825479168;1467191184753 -49 2703478982\
    5478664;-29637646697 -52 27034789775147072;-3804842411103 -52 27034789775147016;-272856226\
    0439 -52 27034789764661256;2131260061913 -52 27034789758370304;-8156158418539 -51 27034789\
    758369800;-7437826857901 -52 27034788233740800;8550654511813 -52 27034788233740296;5837852\
    941033 -50 27034788231643200;771227499815 -51 27034787896098880;1264870784799 -50 27034787\
    896098824;6921629940855 -52 27034787894001672;-4275502234471 -52 27034787885613064;-251465\
    5496533 -49 27034787701064192;-2775961234827 -50 27034787701063688;13577517448431 -52 2703\
    4787694772736;550674190311 -48 27034787694772288;-2799619308797 -52 27034787694772232;1986\
    257082757 -50 27034787692675584;3207183818169 -51 27034787692675080;16687660930413 -52 270\
    34787688480832;-483146485569 -49 27034787688480776;550593614007 -51 27034787686384128;5224\
    297158291 -51 27034787686383624;-3578196086121 -51 27034787684286976;6257036554697 -51 270\
    34787684286472;-104769838973 -46 27034787680092224;910721782967 -50 27034787680092168;-458\
    5525225103 -52 27034787677995520;-300865044117 -52 27034787677995016;4339551933273 -51 270\
    34515574620224;-6124913290131 -51 27034515574620168;3872790470907 -49 27034515574620161;24\
    09665587357 -49 27034515570426368;122856623291439 -52 27034515570425864;20428492552463 -5\
    1 27034515570425857;-21891655510093 -52 27034515503317504;1695046908141 -50 27034515503317\
    056;-20132177310801 -51 27034515503317000;-10060921740405 -50 27034515503316993;4860723994\
    313 -51 27034515501219904;34329512909745 -52 27034515436208640;-13457539220401 -52 2703451\
    5436208192;75152055685497 -51 27034515436208136;-105179296411155 -51 27034515436208129;110\
    64054698537 -52 27034515434111040;-13588572673175 -52 27034515434110984;7943204370165 -51 \
    27034515434110977;6166724222699 -52 27034515432013888;3451524874315 -48 27034515432013832;\
    6778871197693 -50 27034515432013825;6537273752569 -51 27034515239076352;-9388984234145 -5\
    2 27034515239075904;5785979979113 -50 27034515239075848;8703833570347 -51 2703451523907584\
    1;-907418131591 -50 27034515234882048;6625766380183 -52 27034515234881600;-11650359925731 \
    -52 27034515234881544;2829490558663 -51 27034515234881537;803913445393 -48 270345152327848\
    96;4948934303803 -52 27034515232784448;456055197537 -51 27034515232784392;-203481267745 -5\
    1 27034515232784385;1989451150499 -51 27034515230687744;-4362384248853 -51 270345152306872\
    96;5166036282879 -49 27034515230687240;-46441450289571 -51 27034515230687233;120001905292\
    5 -49 27034515226492992;6751539450415 -50 27034515226492936;-1836143547133 -49 27034515226\
    492929;6286396157229 -51 27034515224396288;1931119436201 -52 27034515224395840;-8176194482\
    821 -51 27034515224395784;3115921936765 -50 27034515224395777;-1979375353559 -50 270345151\
    67773184;-38843246064895 -52 27034515167772736;55983978921515 -52 27034515167772680;-19530\
    978477217 -51 27034515167772673;3377613840329 -51 27034515165675584;-20953186071517 -52 27\
    034515165675528;-7150273163529 -51 27034515165675521;11092940209931 -52 27034515163578432;\
    17965202835923 -52 27034515163578376;948203356057 -49 27034515163578369;22728291331 -48 27\
    034515157287424;11966627596173 -52 27034515157286976;-27023664321337 -52 27034515157286920\
    \x3b-4958429213341 -50 27034515157286913;17443831867697 -52 27034515155189824;306888237584\
    1 -51 27034515155189768;19051768146177 -52 27034515100664320;7467115964403 -52 27034515100\
    663872;45134708183279 -52 27034515100663816;18896739444927 -51 27034515100663809;-81240676\
    58721 -51 27034515098566720;-2919940049169 -52 27034515098566664;-803298994315 -47 2703451\
    5098566657;6788204744245 -52 27034515096469568;12884142943901 -51 27034515096469512;149842\
    3467459 -49 27034515096469505;-16713731897029 -52 27034515090178560;5686498501995 -52 2703\
    4515090178112;10692757204109 -51 27034515090178056;8850218418455 -50 27034515090178049;-37\
    907425101 -47 27034515088080960;3687859748541 -51 27034515088080904;-2093365235413 -50 270\
    34515085983808;2020565489443 -51 27034515085983752;6125519652293 -52 27034514970640896;-53\
    47328677865 -51 27034514970640448;12578699867891 -52 27034514970640392;-16700349110043 -5\
    1 27034514970640385;-5867982580987 -52 27034514966446592;-947251162597 -52 270345149664461\
    44;19011950396415 -52 27034514966446088;-10074646985849 -51 27034514966446081;-21634729597\
    73 -51 27034514964349440;7747363868259 -51 27034514964348992;22866880004859 -52 2703451496\
    4348936;1773609526799 -51 27034514964348929;21290539550757 -52 27034514962252288;-67590232\
    25647 -51 27034514962251840;-8450802479237 -52 27034514962251784;2103550449867 -51 2703451\
    4962251777;9939618247709 -52 27034514958057984;3677188234201 -50 27034514958057536;-144159\
    44396069 -52 27034514958057480;-16677038955127 -51 27034514958057473;1156242582823 -51 270\
    34514955960832;31331021855931 -52 27034514955960384;-4656174523081 -51 27034514955960328;-\
    4144848004749 -50 27034514955960321;4455724480687 -51 27034514953863680;10551404387779 -5\
    2 27034514953863232;2055810323525 -49 27034514953863176;-141885412131 -49 2703451495176652\
    8;-15190316775787 -51 27034514951766080;-7392190515823 -52 27034514951766024;827850059523 \
    -48 27034514949668928;-5938555813203 -52 27034514949668872;1412076423441 -52 2703451494757\
    2224;1467191184753 -49 27034514947571776;15607260041123 -52 27034514947571720;21179710321\
    1 -47 27034514899337728;-6977769866373 -51 27034514899337280;46357603210137 -52 2703451489\
    9337224;22838673768153 -51 27034514899337217;-18099610484279 -52 27034514897240128;-481832\
    057563 -51 27034514897240072;-12508599777297 -51 27034514897240065;-939273993635 -52 27034\
    514895142976;6289847348257 -50 27034514895142920;-5059324734317 -50 27034514895142913;-698\
    7563298487 -51 27034514888851968;939114071131 -51 27034514888851520;-727663797791 -48 2703\
    4514888851464;13730735697487 -51 27034514888851457;-1187825538909 -50 27034514886754368;-3\
    593292305045 -52 27034514886754312;24211831457 -48 27034514884657216;-36271296855 -46 2703\
    4514884657160;-620682092487 -50 27034514880463360;-12287925249499 -52 27034514880462912;58\
    88961607741 -52 27034514880462856;6331640835271 -49 27034513427140608;-8025852983915 -52 2\
    7034513427136576;10998201166313 -51 27034513427136520;21362998198173 -51 27034513427136513\
    \x3b-2840501135297 -51 27034513422942720;54782104813069 -52 27034513422942216;526449625153\
    1 -50 27034513422942209;-8227834196833 -52 27034513355833856;913662841617 -50 270345133558\
    33408;-27515334690597 -52 27034513355833352;-12665920125285 -51 27034513355833345;19557974\
    207743 -51 27034513353736256;-18763765098709 -50 27034513288728576;11495440533089 -52 2703\
    4513288724992;-802737750827 -52 27034513288724544;132604378097577 -52 27034513288724488;-1\
    0447193614245 -49 27034513288724481;14358759408745 -52 27034513286627392;8777983970175 -5\
    1 27034513286627336;18668882035529 -50 27034513286627329;3512613066119 -47 270345132845342\
    72;-3891817178279 -51 27034513284530240;105277778671449 -52 27034513284530184;312120638497\
    67 -51 27034513284530177;1323452859445 -49 27034513091596288;-9284198244275 -51 2703451309\
    1592704;1334176368367 -52 27034513091592256;11589467149035 -52 27034513091592200;204787523\
    9815 -47 27034513091592193;14208635704907 -52 27034513087398400;10342355421651 -52 2703451\
    3087397952;-48839253268237 -51 27034513087397896;3545527080357 -51 27034513087397889;10461\
    309447 -45 27034513085301248;-1697009096633 -50 27034513085300800;16358380323347 -51 27034\
    513085300744;17870256547053 -51 27034513085300737;-16367224114811 -51 27034513083207680;-4\
    675885065739 -51 27034513083204096;-325211225745 -51 27034513083203648;-697545524693 -50 2\
    7034513083203592;-12024105525433 -51 27034513083203585;4819775739415 -49 27034513079013376\
    \x3b-17901927420239 -52 27034513079009344;5440839904267 -52 27034513079009288;-46153628956\
    09 -50 27034513079009281;-10079672168027 -52 27034513076912640;-101749096211 -48 270345130\
    76912192;1868770603029 -50 27034513076912136;11714783606875 -51 27034513076912129;-3287627\
    5140837 -51 27034513020293120;5341366327669 -52 27034513020289536;-5837021287411 -51 27034\
    513020289088;-1286082325025 -49 27034513020289032;3211721866769 -51 27034513020289025;2490\
    3808451473 -52 27034513018191936;-205221124647 -47 27034513018191880;-6415665835265 -51 27\
    034513018191873;12008435068565 -49 27034513016098816;9492273615573 -52 27034513016094784;-\
    13056403890617 -50 27034513016094728;4564371372179 -51 27034513016094721;10229793864125 -5\
    1 27034513009807360;587924008481 -51 27034513009803776;6544521515713 -52 27034513009803328\
    \x3b23585768625413 -52 27034513009803272;5893815324187 -49 27034513009803265;6445415160660\
    5 -52 27034513007710208;415652307709 -52 27034513007706176;94991713730155 -52 270345130077\
    06120;15355253399251 -51 27034512953184256;-1202234751645 -51 27034512953180672;3605586361\
    17 -52 27034512953180224;-31943661542395 -51 27034512953180168;6586575622875 -51 270345129\
    53180161;-10541296315461 -52 27034512951083072;13140597645913 -52 27034512951083016;-21197\
    91245147 -48 27034512951083009;-1171610881033 -46 27034512948989952;-6927133900813 -52 270\
    34512948985920;-34218892605425 -52 27034512948985864;-6444645968925 -51 27034512948985857;\
    2271530724681 -51 27034512942698496;-573941677067 -50 27034512942694912;-483146485569 -49 \
    27034512942694464;-9669646894415 -51 27034512942694408;276848809635 -47 27034512942694401;\
    -5358826146703 -49 27034512940601344;-3142399902061 -51 27034512940597312;-49909140970713 \
    -52 27034512940597256;31956763952963 -52 27034512938504192;-2197392420989 -52 270345129385\
    00160;46297436947677 -52 27034512938500104;-22708442158339 -51 27034512823160832;-26374809\
    941397 -52 27034512823157248;3180726062787 -50 27034512823156800;44589476258727 -52 270345\
    12823156744;10496689497891 -51 27034512823156737;19785506518011 -52 27034512818962944;-726\
    886352521 -49 27034512818962496;-89508121549411 -52 27034512818962440;-3620694493603 -51 2\
    7034512818962433;3421521604463 -50 27034512816865792;-25567978919 -51 27034512816865344;85\
    49922482801 -52 27034512816865288;6295118650097 -50 27034512816865281;22306241490333 -50 2\
    7034512814772224;13585776838801 -52 27034512814768640;170393702483 -46 27034512814768192;1\
    191916345015 -52 27034512814768136;22742047758101 -51 27034512814768129;6785329513833 -51 \
    27034512810577920;1103738309099 -50 27034512810574336;1280508047891 -49 27034512810573888;\
    31339345698463 -52 27034512810573832;-5343939542141 -49 27034512810573825;6027717416917 -5\
    2 27034512808477184;951222415769 -49 27034512808476736;7117119094939 -50 27034512808476680\
    \x3b95964473761 -43 27034512808476673;5277728596677 -48 27034512806383616;-18331414359737 \
    -52 27034512806380032;16336957443793 -52 27034512806379584;37801055635083 -52 270345128063\
    79528;-832974079367 -47 27034512804286464;-165734201781 -49 27034512804282880;-12050326233\
    77 -50 27034512804282432;-2055497546635 -51 27034512804282376;59291067053241 -52 270345128\
    02189312;-8720018608359 -52 27034512802185280;36937032605041 -52 27034512802185224;-414055\
    0364059 -52 27034512800088576;-300865044117 -52 27034512800088128;-2053052269457 -52 27034\
    512800088072;21448390461557 -50 27034507118903304;6544518421327 -49 27034507118903297;-306\
    7721374169 -52 27034506917577216;-77717653005435 -52 27034506917576768;-1279851981971 -50 \
    27034506917576712;1504029789913 -51 27034506917576705;-22253329118283 -52 2703450691338291\
    2;-49054468125151 -52 27034506913382408;-10060921740405 -50 27034506913382401;130676447674\
    01 -52 27034506911285760;30757979186393 -50 27034506911285312;20428492552463 -51 270345069\
    11285249;-12383326885323 -51 27034506582032896;-17368461179209 -52 27034506582032448;33586\
    481326151 -51 27034506582032392;-51102753887921 -50 27034506582032385;1281407018219 -49 27\
    034506577838592;-2807025293025 -51 27034506577838144;16749502635895 -51 27034506577838088;\
    10077305454851 -50 27034506577838081;-9232499578857 -52 27034506575741440;101806542722905 \
    -52 27034506575740992;-13914095346189 -52 27034506575740936;-1521137603933 -46 27034506575\
    740929;6530095702611 -52 27034506573644288;13065094238213 -50 27034506573643784;-125257737\
    6701 -48 27034506573643777;1095414122691 -49 27034506565255680;15216705128073 -50 27034506\
    565255232;1397493756551 -51 27034506565255176;878160669793 -46 27034506565255169;-13906723\
    4761 -49 27034506514924032;-3087278644781 -48 27034506514923584;-9631833796747 -51 2703450\
    6514923528;14827817580427 -51 27034506514923521;-15683850124833 -52 27034506510729728;9745\
    3112601 -46 27034506510729280;-5839025910501 -51 27034506510729224;36753084129261 -51 2703\
    4506510729217;-79057613517 -46 27034506508632576;-4556990449341 -50 27034506508632128;1879\
    0636141179 -52 27034506508632072;49580798649435 -51 27034506508632065;-60849743203 -45 270\
    34506506535424;-464157457807 -51 27034506506534976;-44479914434665 -52 27034506506534920;-\
    933995258733 -49 27034506506534913;6523041617543 -50 27034506502340616;19588634708515 -51 \
    27034506502340609;-8054320125289 -52 27034506498146816;-4320951727397 -51 2703450649814636\
    8;-11318667230605 -52 27034506498146312;-38967787990565 -51 27034506498146305;91220566719\
    3 -51 27034506496049664;-7476817443543 -51 27034506496049216;-4683761005975 -50 2703450649\
    6049160;27057826235411 -51 27034506496049153;-1096975998491 -51 27034506380706304;-1472194\
    5266621 -52 27034506380705856;1931401914957 -50 27034506380705800;-5957699802825 -51 27034\
    506380705793;-3486431814345 -50 27034506376512000;144141560889 -49 27034506376511552;98412\
    51817185 -51 27034506376511496;-5139064126797 -50 27034506376511489;2789833098091 -52 2703\
    4506374414848;-3632295205585 -50 27034506374414400;13534943752531 -52 27034506374414344;23\
    01550042731 -50 27034506374414337;6706976684583 -51 27034506372317696;729240279413 -50 270\
    34506372317248;1990569399423 -51 27034506372317192;2726019961629 -49 27034506372317185;407\
    969002641 -48 27034506368123392;7768221916487 -52 27034506368122944;2844349640137 -50 2703\
    4506368122888;4034616878423 -51 27034506368122881;2596959266153 -52 27034506366026240;-586\
    3504390893 -52 27034506366025736;-4144848004749 -50 27034506366025729;11405229714237 -52 2\
    7034506363929088;915094253899 -47 27034506363928640;-2325816222879 -50 27034506363928584;-\
    4666920974901 -48 27034506363928577;819659608351 -50 27034506361831936;-4652095988083 -51 \
    27034506361831488;3680914988883 -50 27034506361831432;22945163077175 -51 27034506361831425\
    \x3b-192638926725 -50 27034506357637632;-8176194482821 -51 27034506357637184;-119889802901\
    43 -52 27034506357637128;3115921936765 -50 27034506357637121;-3839769778845 -52 2703450631\
    3597440;-4400970086717 -52 27034506313596936;6014428510217 -51 27034506313596929;277699471\
    2903 -52 27034506307305984;-14653274644239 -51 27034506307305536;-3245106005113 -51 270345\
    06307305480;29622513789913 -51 27034506307305473;1686972767467 -52 27034506296820224;13639\
    6202145 -51 27034506296819776;-3359136739285 -51 27034506296819720;-19653794281291 -51 270\
    34506296819713;981430982183 -51 27034506294723072;871755008141 -51 27034506294722624;-3275\
    546223821 -51 27034506294722568;25847185145283 -51 27034506294722561;1158049248211 -51 270\
    34506290528768;-2461286094113 -50 27034506290528320;-8779695133979 -52 27034506290528264"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "2\
    2498548884057 -51 27034506290528257;-466332820875 -46 27034504971423744;32333560246313 -5\
    1 27034504971419656;-4997622841873 -47 27034504971419649;-6727264303507 -51 27034504770125\
    824;25197383271579 -51 27034504770097152;-2793967215017 -51 27034504770093568;142439667958\
    05 -52 27034504770093120;-18917990396009 -50 27034504770093064;-72598161337939 -50 2703450\
    4770093057;3808987535641 -51 27034504765899264;-44864843817369 -52 27034504765898760;-1266\
    5920125285 -51 27034504765898753;-3041679231677 -51 27034504763802112;23599310416125 -51 2\
    7034504763801664;5264496251531 -50 27034504763801601;-174341136957623 -51 2703450443458150\
    4;-9316931396879 -49 27034504434552832;-36526258162421 -52 27034504434549248;-381859990331\
    15 -52 27034504434548800;-346726124563455 -52 27034504434548744;-14989298106355 -47 270345\
    04434548737;22026376759235 -51 27034504430387200;2448402290645 -48 27034504430358528;31217\
    44070319 -52 27034504430354944;4038655800833 -50 27034504430354496;-16117154459623 -49 270\
    34504430354440;-299307434035165 -51 27034504430354433;3537172105707 -51 27034504428290048;\
    55253485252589 -51 27034504428261376;18038597905817 -52 27034504428257792;94638190739211 -\
    52 27034504428257344;-47528411398567 -52 27034504428257288;-15367550138835 -47 27034504428\
    257281;-94388397774637 -51 27034504426164224;3798666056385 -51 27034504426160640;-65076011\
    499615 -50 27034504426160136;-23832656619619 -50 27034504426160129;-18583017685997 -49 270\
    34504417804288;-47086178242275 -51 27034504417775616;-41049807921 -50 27034504417772032;-3\
    3495461620599 -51 27034504417771584;-124710007701497 -52 27034504417771528;15087153067425 \
    -50 27034504417771521;23471893051987 -51 27034504367472640"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 10538).take 317) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.rows).drop 298).take 317 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 298 317 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 602
    (certificateNumeral% "579489685506877468894264157323336105567297492711697259204217274431379\
    6200256741073476333278452987192445887141497699805313155383318119068528398250839024486312\
    5928698654586187998233956627513074247907737544021679384353767201487305143050388328591609\
    36146084919935832088593182156877529907705112372424665599049728")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 214).take 285)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 10538).take 317) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-38317278816275 -50 27034504367443968\
    \x3b-3076391733911 -51 27034504367440384;9443195004615 -50 27034504367439936;-220520722105\
    783 -52 27034504367439880;-97541567030527 -50 27034504367439873;14124311801791 -51 2703450\
    4363278336;-7638428348997 -51 27034504363249664;5975906581583 -52 27034504363246080;-62711\
    54262941 -51 27034504363245632;2200322869119 -49 27034504363245576;-137480719171547 -50 27\
    034504363245569;70542379421831 -51 27034504361181184;21632664379279 -51 27034504361152512;\
    88225619399 -52 27034504361148928;33911438388853 -50 27034504361148480;-41285303749173 -5\
    1 27034504361148424;-110386037291377 -51 27034504361148417;-14972088234473 -51 27034504359\
    084032;-154686925009703 -51 27034504359055360;-3335176914055 -50 27034504359051776;-988178\
    81576379 -51 27034504359051328;-391960476824461 -52 27034504359051272;-48791921907561 -49 \
    27034504359051265;-4300095335433 -49 27034504354861056;-29986781761753 -49 270345043548569\
    68;-127520313279805 -51 27034504354856961;-68457668089651 -51 27034504350695424;-785496878\
    0417 -47 27034504350666752;-3943572910671 -51 27034504350663168;-57702982352133 -51 270345\
    04350662720;-34291186988919 -49 27034504350662664;-147950754752577 -51 27034504350662657;4\
    9690964388441 -50 27034504348598272;-7914787807247 -51 27034504348569600;-1422884030939 -5\
    2 27034504348566016;-2102605168425 -51 27034504348565568;-111999130022509 -52 270345043485\
    65512;-75276000359547 -51 27034504348565505;90616321969031 -51 27034504233254912;-72840090\
    5769 -49 27034504233226240;-1433181320323 -49 27034504233222656;-305019924469357 -52 27034\
    504233222208;1976962988229 -49 27034504233222152;33304016882965 -50 27034504233222145;-130\
    0545443051 -50 27034504229028352;14480008500315 -50 27034504229027904;-45169700846339 -52 \
    27034504229027848;7124781026725 -50 27034504229027841;2258980432173 -50 27034504226931200;\
    -85582285410223 -52 27034504226930752;15558621463197 -52 27034504226930696;16135764380551 \
    -51 27034504226930689;19209472593919 -50 27034504224866304;6972682982177 -48 2703450422483\
    7632;1374065471123 -51 27034504224834048;-117937101150971 -51 27034504224833600;-261539186\
    5947 -50 27034504224833544;22106884625733 -49 27034504224833537;26928779515723 -50 2703450\
    4220672000;-29259416104627 -49 27034504220643328;-34895315429 -48 27034504220639744;-79336\
    947864405 -50 27034504220639296;-20676473400057 -49 27034504220639240;29137514843227 -51 2\
    7034504220639233;-10415484810779 -52 27034504218542592;5097946598069 -50 27034504218542088\
    \x3b95964473761 -43 27034504218542081;153077341687943 -51 27034504216477696;-7916480717744\
    5 -51 27034504216449024;-154974133103 -46 27034504216445440;-64103734065223 -50 2703450421\
    6444992;251018245211 -47 27034504216444936;3797455925469 -48 27034504216444929;61232578453\
    883 -50 27034504214380544;-10331969098589 -48 27034504214351872;-13090370182043 -52 270345\
    04214348288;-50839971592115 -50 27034504214347840;-112648317179273 -52 27034504214347784;8\
    982751885419 -50 27034504214347777;-31391012025 -45 27034504210153984;1868770603029 -50 27\
    034504210153536;-1127147503565 -52 27034504210153480;11714783606875 -51 27034504210153473;\
    997974324773 -49 27034497987904000;-12394951976403 -51 27034497987903552;-18961523623917 -\
    50 27034497987903489;12107623278427 -52 27034497983709248;-7868233495657 -50 2703449798370\
    9192;-10893780486277 -51 27034497983709185;6166724222699 -52 27034497975320640;80735385234\
    3 -50 27034497975320584;1101761950545 -47 27034497975320577;2172745720445 -51 270344977824\
    15360;-246242919881 -47 27034497782386688;-95953847619 -48 27034497782383104;-70185858006\
    5 -48 27034497782382656;-18110544604051 -50 27034497782382600;1642992755583 -48 2703449778\
    2382593;1806583336867 -50 27034497778188352;-11180121834443 -50 27034497778188289;-5587247\
    517285 -51 27034497774026752;-3685360518565 -51 27034497773998080;1989451150499 -51 270344\
    97773994496;-4362384248853 -51 27034497773994048;14503403325337 -51 27034497773993992;-482\
    57486137229 -51 27034497773993985;5749933519397 -52 27034497769832448;2490359530525 -51 27\
    034497769803776;1200019052925 -49 27034497769799744;-454428116339 -49 27034497769799688;13\
    02717668145 -50 27034497769799681;6286396157229 -51 27034497767703040;1931119436201 -52 27\
    034497767702592;-2172260819039 -51 27034497767702529;-4088382827183 -51 27034497719472128;\
    792193433753 -49 27034497719468544;-7989999471257 -52 27034497719468096;-7993400432021 -5\
    1 27034497719468040;19956561926711 -51 27034497719468033;-8839981421473 -52 27034497717370\
    944;-2020625984731 -49 27034497717370881;-6447346270287 -52 27034497706917888;-61708410237\
    99 -52 27034497706889216;-939273993635 -52 27034497706885184;-320917180057 -48 27034497706\
    885128;-9078605959191 -51 27034497706885121;4835100161483 -51 27034497700626432;4682130642\
    055 -52 27034497700597760;-6987563298487 -51 27034497700594176;939114071131 -51 2703449770\
    0593728;3965255014379 -51 27034497700593672;641950364539 -50 27034497700593665;47779760225\
    19 -52 27034497698500608;6220743053825 -51 27034378269884424;4339551933273 -51 27034378068\
    558336;-6169559666361 -50 27034378068557888;11607713364545 -52 27034378068557832;-17838874\
    058563 -50 27034378068557825;-3994414912057 -52 27034378064364032;-23911206802041 -51 2703\
    4378064363528;-51998219081705 -51 27034378064363521;2409665587357 -49 27034378062266880;36\
    209139198959 -51 27034378062266432;4955176296855 -52 27034378062266376;24070419537505 -51 \
    27034378062266369;-3071866942107 -52 27034378001449472;11460006505869 -50 2703437800144896\
    8;3890168485421 -51 27034378001448961;9924784677397 -51 27034377995158016;30206074871425 -\
    51 27034377995157568;2027706111915 -51 27034377995157512;13350296372995 -51 27034377995157\
    505;-7373056499179 -50 27034377993060360;42770106255881 -50 27034377993060353;-15232460758\
    05 -52 27034377800122880;-76964710941865 -52 27034377800122376;10844181513103 -51 27034377\
    800122369;-2300942053125 -51 27034377793831424;4590506142387 -52 27034377793830976;-442645\
    73829827 -52 27034377793830920;-2473775009757 -47 27034377793830913;1864330417743 -47 2703\
    4377791733768;-9976547815939 -51 27034377791733761;-1817239418515 -49 27034377785442312;18\
    4942555785 -51 27034377785442305;-3988427054273 -50 27034377733014016;4016086988395 -48 27\
    034377733013512;-4095368775639 -51 27034377733013505;-317580513195 -52 27034377726722560;3\
    1882625609523 -52 27034377726722112;29074263164367 -52 27034377726722056;-6326614411151 -5\
    1 27034377726722049;1432342909169 -52 27034377724625408;14949713571643 -52 270343777246249\
    04;4940815429245 -49 27034377724624897;-1352712686501 -50 27034377718333952;2412704349621\
    3 -52 27034377718333448;-4077222449431 -51 27034377718333441;2157891739855 -51 27034377716\
    236800;200184149999 -51 27034377716236296;7467115964403 -52 27034377598796288;104790991587\
    7 -48 27034377598795840;8097858256103 -51 27034377598795784;-216735147145 -46 270343775987\
    95777;-14550580503615 -52 27034377594601984;5382167377925 -52 27034377594601536;-282236664\
    2309 -52 27034377594601480;-28987840073483 -51 27034377594601473;19051768146177 -52 270343\
    77592504832;16351423372205 -52 27034377592504384;-14024469673757 -52 27034377592504328;142\
    68295301963 -51 27034377592504321;11531211464131 -52 27034377590407680;22759342814945 -52 \
    27034377590407232;-2897567247931 -52 27034377590407176;10993574206625 -51 2703437759040716\
    9;-62476167321 -52 27034377584116224;1333486463189 -49 27034377584115776;-44676200362255 -\
    52 27034377584115720;-325224645435 -51 27034377584115713;3652345924609 -52 270343775820190\
    72;25351936426837 -52 27034377582018624;16414920890895 -52 27034377582018568;-225894382151\
    97 -52 27034377579921920;-2623866720233 -50 27034377579921416;-2093365235413 -50 270343775\
    77824768;6003752694109 -51 27034377577824320;388846707289 -47 27034377577824264;-263665483\
    3857 -51 27034377531687424;1536537778929 -48 27034377531686920;-3504618761483 -51 27034377\
    531686913;-8289548725645 -51 27034377525395968;-3451838961205 -50 27034377525395520;931506\
    978357 -49 27034377525395464;-11412171662479 -51 27034377525395457;8451142764401 -51 27034\
    377523298816;-17546142956749 -52 27034377523298312;35305753541451 -51 27034377523298305;-1\
    0309536000305 -52 27034377517007360;-257611405293 -50 27034377517006856;-2400178202621 -4\
    9 27034377517006849;2024579256661 -52 27034377514910208;16680746281985 -52 270343775149097\
    04;-1740492054905 -51 27034377510715904;6261931407477 -52 27034377510715456;-301754279975\
    5 -50 27034377510715400;-6777905994167 -52 27034377508618752;15607260041123 -52 2703437750\
    8618248;-1080348925193 -51 27034377464578560;-2055758529135 -52 27034377464578056;10264178\
    630589 -51 27034377464578049;-8790031583381 -52 27034377458287104;19981257337825 -51 27034\
    377458286656;-8854856789463 -52 27034377458286600;400450137269 -48 27034377458286593;-3007\
    507573157 -51 27034377456189448;-5851249542335 -51 27034377456189441;18478941835731 -52 27\
    034377449897992;-73872519013 -50 27034377449897985;-2022739895197 -52 27034377447801344;-1\
    4214338530415 -52 27034377447800840;4411780890891 -52 27034377443607040;-4905798431577 -5\
    0 27034377443606592;-4452747072481 -52 27034377443606536;-4613988431861 -52 27034377441509\
    888;7737862434687 -51 27034377441509384;5522073771651 -51 27034376122400776;-984089653025 \
    -50 27034375853965824;138885653589077 -52 27034375853965320;38140056090269 -51 27034375853\
    965313;-5397633633747 -49 27034375845576712;452859344897 -50 27034375845576705;-5074664726\
    943 -52 27034375585562624;3527538519583 -48 27034375585533952;-18694301854645 -52 27034375\
    585530368;-10720638065313 -51 27034375585529864;10447070716925 -51 27034375585529857;-4969\
    3976187999 -51 27034375577145344;901623735967 -50 27034375577141760;4908428190805 -48 2703\
    4375577141256;-5565080748273 -50 27034375577141249;2941170274339 -51 27034375570850304;-14\
    850154894879 -52 27034375570849800;10744420665221 -51 27034375570849793;-640227207153 -51 \
    27034375568756736;1172788635545 -50 27034375568753152;-70888285332973 -52 2703437556875264\
    8;-8025852983915 -52 27034375451344896;-10183889321897 -50 27034375451316224;360558636117 \
    -52 27034375451312640;-18428501125623 -51 27034375451312192;-996910655067 -50 270343754513\
    12136;-12316652708637 -51 27034375451312129;3206748821477 -52 27034375447118336;2052851011\
    5657 -52 27034375447117832;-46369342113563 -51 27034375447117825;-1202234751645 -51 270343\
    75445021184;4398480250571 -51 27034375445020736;-955894324895 -48 27034375445020680;848533\
    8909741 -50 27034375445020673;15777807864007 -52 27034375442956288;7908336905079 -51 27034\
    375442927616;11671045078497 -52 27034375442924032;9305142010639 -49 27034375442923584;5988\
    3341922075 -52 27034375442923528;1398886368493 -49 27034375442923521;6929053227203 -51 270\
    34375436664832;-4918517171191 -50 27034375436636160;160704426163 -47 27034375436632576;146\
    66407182035 -52 27034375436632128;-14155049551073 -52 27034375436632072;-4409699642569 -5\
    1 27034375436632065;10881308677453 -52 27034375434567680;25241162261201 -50 27034375434539\
    008;-2461915469723 -52 27034375434535424;-141475251221463 -52 27034375434534976;-561530447\
    3673 -49 27034375434534920;1233120968015 -52 27034375432470528;-41110255348943 -51 2703437\
    5432441856;-264469300793 -47 27034375432438272;-25832480614337 -51 27034375432437768;-2840\
    501135297 -51 27034375430373376;17878118455605 -51 27034375430344704;-2197392420989 -52 27\
    034375430341120;419865628131 -47 27034375430340672;-43837560683 -44 27034375430340616;1313\
    838438987 -49 27034375384203776;30427906618415 -52 27034375384203272;36372304742751 -51 27\
    034375384203265;2385885900045 -52 27034375375815168;-1250310483619 -52 27034375375814664;-\
    36330661408637 -51 27034375375814657;1389450132127 -52 27034375367458816;-22012505857733 -\
    51 27034375367430144;-11175022187495 -52 27034375367426560;19658384096085 -52 270343753674\
    26056;9364017368733 -51 27034375363264512;19896674839599 -51 27034375363235840;-3340622528\
    335 -52 27034375363232256;-419428777463 -48 27034375363231808;-6255375859975 -51 270343753\
    63231752;111243715261 -50 27034375361135104;-2053052269457 -52 27034375361134600;153381282\
    97067 -52 27034373974917128;-1279851981971 -50 27034373773591040;-148239039266521 -52 2703\
    4373773590592;9508545986481 -52 27034373773590536;-36860687619253 -51 27034373773590529;-3\
    8175750655095 -51 27034373769396736;-5795973110171 -49 27034373769396232;-44478148696489 -\
    51 27034373769396225;21448390461557 -50 27034373767299584;-21926619369797 -52 270343737672\
    99136;861911979845 -49 27034373767299080;34239219642863 -51 27034373767299073;217672564545\
    9 -49 27034373706482176;26852616873549 -51 27034373706481672;563003016331 -50 270343737064\
    81665;8722833145079 -49 27034373700190720;-3170273949801 -52 27034373700190272;24811614106\
    717 -52 27034373700190216;990974734043 -45 27034373700190209;-16476735898159 -51 270343736\
    98093064;3060251388105 -49 27034373698093057;-185486976909 -51 27034373505155584;-69622274\
    71595 -48 27034373505155080;2584778472969 -49 27034373505155073;-32426112381199 -51 270343\
    73498864128;-63137840150097 -51 27034373498863680;-46923098420635 -52 27034373498863624;46\
    397396806335 -51 27034373498863617;83931813009 -43 27034373496766472;-111461014695195 -51 \
    27034373496766465;-16026736411459 -50 27034373490475016;2070011633833 -50 2703437349047500\
    9;2026890486671 -49 27034373438046720;46821613012113 -51 27034373438046216;-653749060291 -\
    51 27034373438046209;-26053672034143 -51 27034373431755264;15881599901981 -52 270343734317\
    54816;4882599476621 -52 27034373431754760;-2110038525965 -47 27034373431754753;59588286733\
    07 -50 27034373429658112;-15129995706179 -52 27034373429657608;-9114210103911 -50 27034373\
    429657601;-1970686232437 -47 27034373423366656;11512260318717 -51 27034373423366152;117432\
    25094111 -51 27034373423366145;1410605630813 -50 27034373421269504;766729271705 -49 270343\
    73421269000;7271699518995 -50 27034373421268993;97453112601 -46 27034373303828992;19335186\
    678011 -52 27034373303828544;4480928850103 -51 27034373303828488;-2850082969753 -49 270343\
    73303828481;-5853420331959 -49 27034373299634688;9658516211677 -52 27034373299634240;-2223\
    329169947 -52 27034373299634184;27122270560209 -50 27034373299634177;-3087278644781 -48 27\
    034373297537536;-30268960531677 -52 27034373297537088;-1152322757033 -49 27034373297537032\
    \x3b11923696763395 -50 27034373297537025;7564184930557 -50 27034373295440384;-218387477722\
    7 -50 27034373295439936;-343329386665 -51 27034373295439880;-7941096526505 -51 27034373295\
    439873;-200425408807 -46 27034373289148928;-2646620721801 -49 27034373289148480;-594823642\
    7317 -52 27034373289148424;34022483717805 -51 27034373289148417;-10343588796529 -51 270343\
    73287051776;10420861397417 -52 27034373287051328;-1732708463901 -49 27034373287051272;-149\
    30852750101 -50 27034373287051265;-18155174888913 -51 27034373284954624;2277467237849 -51 \
    27034373284954120;30289737265707 -51 27034373284954113;-7476817443543 -51 2703437328285747\
    2;343676628427 -52 27034373282857024;-3367861811945 -52 27034373282856968;27057826235411 -\
    51 27034373282856961;841984236449 -51 27034373169611264;-98708345890833 -52 27034373169610\
    760;-427316836361 -45 27034373169610753;-5190421281137 -48 27034373163319808;-115935098491\
    77 -49 27034373163319360;-58732502887943 -52 27034373163319304;4275026650677 -49 270343731\
    63319297;991695168125 -50 27034373161222152;-7523478197633 -49 27034373161222145;-77951481\
    474543 -52 27034373154930696;6363115082571 -50 27034373154930689;-12443298494369 -51 27034\
    373152834048;-509966071141 -50 27034373152833544;-9535144812657 -51 27034373152833537;1770\
    493202243 -51 27034373148639744;211492770649 -52 27034373148639296;486971145163 -49 270343\
    73148639240;34614998331853 -51 27034373148639233;9487311568211 -51 27034371827433480;-8205\
    829217781 -51 27034371558998528;100080552725061 -50 27034371558998024;16855928358403 -51 2\
    7034371558998017;381675418211707 -52 27034371550609920;-76728111790961 -51 270343715506094\
    16;219241277889705 -51 27034371550609409;-25174236727425 -50 27034371290595328;-2505180447\
    69 -48 27034371290566656;2686553588143 -51 27034371290563072;173739152038937 -51 270343712\
    90562568;-12382207852119 -49 27034371290562561;109541166286315 -49 27034371282206720;11805\
    1919009705 -50 27034371282178048;348123720442487 -51 27034371282174464;-42888246739239 -5\
    1 27034371282173960;350353473892961 -51 27034371282173953;635546701086257 -51 270343712758\
    83008;-895246813697 -46 27034371275882504;162172287142305 -51 27034371275882497;8768831312\
    78893 -52 27034371273818112;40161867136427 -50 27034371273789440;833625878870391 -52 27034\
    371273785856;39749195545145 -51 27034371273785352;-1037757714917 -51 27034371273785345;-18\
    917990396009 -50 27034371156377600;-43190475657777 -51 27034371156348928;-6271154262941 -5\
    1 27034371156345344;345055955479235 -51 27034371156344896;-18772979372963 -51 270343711563\
    44840;6894807829145 -51 27034371156344833;850997975120829 -50 27034371152151040;1277655899\
    8661 -47 27034371152150536;83824425263701 -50 27034371152150529;9443195004615 -50 27034371\
    150053888;93128041053227 -51 27034371150053440;4091559330383 -51 27034371150053384;-186167\
    538417431 -51 27034371150053377;380095096601331 -50 27034371147988992;-157524765841711 -5\
    1 27034371147960320;63339625239819 -48 27034371147956736;-124876495468265 -52 270343711479\
    56288;256877187340685 -52 27034371147956232;17500225548041 -48 27034371147956225"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "122322930\
    0620707 -51 27034371141697536;-251158135529213 -51 27034371141668864;1040621228558845 -51 \
    27034371141665280;78140882650981 -51 27034371141664832;15768260976625 -48 2703437114166477\
    6;73133908774307 -51 27034371141664769;663777727446037 -50 27034371139600384;-145718047130\
    215 -51 27034371139571712;247803553815593 -49 27034371139568128;21525840743835 -51 2703437\
    1139567680;18677427665363 -50 27034371139567624;-3298343806981 -46 27034371139567617;28789\
    9007339303 -49 27034371137503232;-48116387878895 -51 27034371137474560;1677795998420921 -5\
    2 27034371137470976;67811954193325 -51 27034371137470472;3399528695257 -48 270343711374704\
    65;32333560246313 -51 27034371135406080;-109468484036287 -51 27034371135377408;-2102605168\
    425 -51 27034371135373824;30197765605649 -51 27034371135373376;-2722667770053 -49 27034371\
    135373320;-75276000359547 -51 27034371135373313;-12892154998245 -52 27034360821580288;6003\
    0901730709 -52 27034360821579840;36714718741797 -51 27034360821579777;3315974842083 -52 27\
    034360813195264;-7373056499179 -50 27034360813191232;87826156487 -49 27034360813191176;158\
    351821590341 -51 27034360813191169;8615195900929 -52 27034360553177088;388703291891 -48 27\
    034360553148416;-11874498772401 -52 27034360553144832;4824660106529 -49 27034360553144384;\
    39515973941121 -51 27034360553144328;-102129371447821 -51 27034360553144321;-105555747441\
    3 -52 27034360548950528;-7053695383969 -52 27034360548950080;-9831128464423 -50 2703436054\
    8950017;-815665920397 -51 27034360544759808;6530095702611 -52 27034360544756224;1083568934\
    6285 -51 27034360544755776;-27552770990121 -51 27034360544755720;-146520128101 -49 2703436\
    0544755713;12946138561063 -52 27034360536371200;1095414122691 -49 27034360536367616;139749\
    3756551 -51 27034360536367168;806025650475 -48 27034360536367112"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 10855).take 276) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.rows).drop 103).take 276 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 103 276 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 625
    (certificateNumeral% "151232835984788484254268019871414311302841351790301469509277103021433\
    9800268453248915262299774079982790684921760169789039016188498039519070470630892922107359\
    4550073553470132096526531412033793494495054272235292633483367800797684785865701905915011\
    032650700373532006417852597414863692715592744289632329384083588")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 499).take 349)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 10855).take 276) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "50045234699245 -52 27034360536367105;\
    1864330417743 -47 27034360418930688;-139067234761 -49 27034360418927104;20079113019429 -5\
    2 27034360418926656;-90826074227703 -52 27034360418926600;2940352636999 -51 27034360418926\
    593;-163096787 -51 27034360414765056;1430163393585 -48 27034360414736384;-79057613517 -46 \
    27034360414732800;5586352007665 -50 27034360414732352;86967113245 -44 27034360414732296;-1\
    4301824665459 -49 27034360414732289;10156677874409 -52 27034360410570752;-91631101929677 -\
    52 27034360410542080;-60849743203 -45 27034360410538496;20078240097193 -52 270343604105380\
    48;113653314377 -51 27034360410537992;-14727468319911 -51 27034360410537985;407969002641 -\
    48 27034360404247040;52506469783105 -52 27034360404246592;-7676250349363 -49 2703436040424\
    6529;-12611771653997 -52 27034360402182144;-6723086432043 -50 27034360402153472;-805432012\
    5289 -52 27034360402149888;-11318667230605 -52 27034360402149440;-17533741685337 -51 27034\
    360402149384;-114100618846827 -52 27034360402149377;-4395680128031 -52 27034360397959168;9\
    12205667193 -51 27034360397955584;-4683761005975 -50 27034360397955136;-2079967543785 -50 \
    27034360397955080;-13267570830775 -51 27034360397955073;-12350629871391 -52 27034360343461\
    888;16030280544659 -52 27034360343433216;3353569890685 -50 27034360343429632;-40087937419\
    7 -46 27034360343429184;-753073140185 -49 27034360343429128;92271714124109 -52 27034360343\
    429121;-377675404891 -51 27034360335073280;-5671385523437 -51 27034360335044608;1140522971\
    4237 -52 27034360335041024;-2325816222879 -50 27034360335040576;861116854929 -50 270343603\
    35040520;-21017254692467 -50 27034360335040513;2596959266153 -52 27034360330878976;-380513\
    6152383 -52 27034360330850304;819659608351 -50 27034360330846720;3680914988883 -50 2703436\
    0330846272;-18895926460631 -50 27034360330846216;5019586809349 -52 27034360330846209;-1926\
    38926725 -50 27034360328749568;-11988980290143 -52 27034360328749120;-2172260819039 -51 27\
    034360328749057;-2044235526111 -50 27034360284741632;30306718489405 -52 27034360284712960;\
    -3839769778845 -52 27034360284709376;-7498278205913 -51 27034360284708928;-17286930859727 \
    -50 27034360284708872;15005725896201 -51 27034360284708865;1636060244823 -52 2703436028054\
    7328;1075456101437 -49 27034360280518656;215503525311 -51 27034360280515072;-2516443124543\
    9 -52 27034360280514624;-82661229276431 -52 27034360280514568;11534084075657 -51 270343602\
    80514561;2345987662281 -52 27034360278417920;8671387032919 -50 27034360278417472;-12977850\
    401219 -51 27034360278417409;-3067721374169 -52 27034360276353024;-36938659148889 -52 2703\
    4360276324352;-3007507573157 -51 27034360276320320;-12264903857433 -50 27034360276320264;-\
    76230988821373 -52 27034360276320257;-15683850124833 -52 27034360270061568;5374008926371 -\
    50 27034360270032896;11257241621331 -52 27034360270028864;4196222072479 -50 27034360270028\
    808;287740098301 -50 27034360270028801;-22253329118283 -52 27034360267964416;-517474350473\
    3 -49 27034360267935744;1686972767467 -52 27034360267932160;-3359136739285 -51 27034360267\
    931712;-28097042114869 -50 27034360267931656;-9474011317685 -49 27034360267931649;35451839\
    07873 -52 27034360263770112;10470914662825 -52 27034360263741440;981430982183 -51 27034360\
    263737856;-3275546223821 -51 27034360263737408;-13050805846989 -50 27034360263737352;-2787\
    8223188293 -52 27034360263737345;-1333955603383 -52 27034360261672960;-7122106238541 -50 2\
    7034360261644288;1158049248211 -51 27034360261640704;-8779695133979 -52 27034360261640256;\
    -33537510865113 -51 27034360261640200;17105219021725 -51 27034360261640193;13067644767401 \
    -52 27034360259575808;28005074540011 -51 27034360259547136;24070419537505 -51 270343602595\
    43048;10699603516839 -52 27034360259543041;16178084378149 -51 27034356258177536;2611754142\
    873 -47 27034356258177088;-45395377269583 -51 27034356258177025;23381497880167 -51 2703435\
    6253983232;4088720141383 -49 27034356253982784;-7433794840399 -50 27034356253982721;120103\
    858863 -52 27034356249792512;-14130246988023 -51 27034356249788480;1541986034719 -50 27034\
    356249788424;37493888950359 -51 27034356249788417;-7931154612093 -52 27034356241432576;-87\
    04898528579 -52 27034356241403904;-16476735898159 -51 27034356241400320;1510092170969 -50 \
    27034356241399816;117990833276881 -52 27034356241399809;16299444006051 -52 270343561156034\
    56;-102398084519825 -52 27034356115574784;11512260318717 -51 27034356115571200;-2341047596\
    27 -50 27034356115570752;-33192146465089 -51 27034356115570696;7490029905981 -49 270343561\
    15570689;1303799306817 -52 27034356109279296;41210548997447 -52 27034356109279233;67378466\
    34045 -51 27034356107214848;-8490879446917 -50 27034356107186176;83931813009 -43 270343561\
    07182592;-34173525754187 -51 27034356107182088;-229363552091429 -52 27034356107182081;-212\
    608466865 -44 27034356102988288;27348795244391 -52 27034356102987777;-2311300407835 -50 27\
    034355985580032;6011363138927 -50 27034355985551360;-57126420271763 -51 27034355985547776;\
    -25430094963879 -51 27034355985547328;-50912128963295 -52 27034355985547272;-5932863162058\
    3 -51 27034355985547265;-55118174137599 -52 27034355983450176;19558085759737 -52 270343559\
    83450113;-4136778382925 -47 27034355972997120;-84465902276029 -52 27034355972968448;991695\
    168125 -50 27034355972964864;-51294917663659 -51 27034355972964360;-1370071613673 -49 2703\
    4355972964353;-22584461549289 -52 27034355968802816;-108305102249713 -52 27034355968774144\
    \x3b-72734582061825 -52 27034355968770560;32231500515557 -51 27034355968770056;22140219624\
    617 -50 27034355968770049;-11247797205269 -52 27034355964579840;8061145957555 -51 27034355\
    964575752;2340607982421 -52 27034355964575745;4982563082407 -52 27034309344887296;11364903\
    84023 -51 27034309344886792;5681517847603 -52 27034309342789696;33685465425 -46 2703430927\
    5680832;-10404442252669 -52 27034309275680776;155010995863 -48 27034308812210688;406700665\
    1647 -50 27034308812210184;2347623317447 -52 27034308805919232;3822906866535 -52 270343088\
    05918784;-5940563775757 -52 27034308805918728;-4505138166731 -52 27034308803822080;1764451\
    1022011 -52 27034308803821576;49353985037 -46 27034308791238720;-6131615385817 -52 2703430\
    8791238664;1991593602333 -50 27034308789142016;388846707289 -47 27034308789141512;11965707\
    182771 -51 27034308738809920;11008908617197 -50 27034308738809864;1869097151387 -51 270343\
    08736712712;-5310523112685 -51 27034308728324104;674386202167 -52 27034308722033152;272290\
    0096729 -49 27034308722032648;-1434349112921 -50 27034308719935496;1936803527421 -50 27034\
    292236320776;2171791112179 -49 27034292236320769;68737038033711 -51 27034292232126472;8782\
    6156487 -49 27034292232126465;-2668884519511 -52 27034292165018112;8829757960699 -52 27034\
    292165017664;-28414797754667 -51 27034292165017608;2786985100565 -49 27034292165017601;744\
    2860822851 -52 27034292162920512;6074927681539 -52 27034292097909248;-7544554649581 -52 27\
    034292097908800;-15228679822019 -51 27034292097908744;-11830542663353 -50 2703429209790873\
    7;1735559496691 -50 27034292095811648;1917638856257 -50 27034292095811592;-19903773019845 \
    -51 27034292095811585;3541923892685 -50 27034292093714433;-15831861724869 -52 270342916323\
    41504;9956461248643 -52 27034291632341056;-3249094255175 -51 27034291632341000;-7006798424\
    177 -51 27034291632340993;416849346159 -52 27034291628147200;-10364140498229 -52 270342916\
    28146752;-43580005242131 -51 27034291628146696;9875877345639 -51 27034291628146689;-927836\
    095497 -52 27034291626050048;6996967176207 -52 27034291626049600;514680940819 -49 27034291\
    626049544;-6140779190065 -51 27034291626049537;-30465156525 -44 27034291623952896;-3433293\
    86665 -51 27034291623952448;4770227045943 -51 27034291623952392;-3497246465033 -50 2703429\
    1623952385;2277467237849 -51 27034291611369536;-13186713822711 -50 27034291611369480;59648\
    32801 -43 27034291611369473;343676628427 -52 27034291609272832;-3367861811945 -52 27034291\
    609272384;-4344877643355 -51 27034291609272328;-23362524348423 -52 27034291609272321;-3668\
    0649983115 -51 27034291561041920;-37961525289381 -52 27034291561038336;-19851396654869 -5\
    2 27034291561037888;-1980596576639 -51 27034291561037832;-15494981333419 -51 2703429156103\
    7825;8146902409253 -51 27034291558944768;2459803898665 -49 27034291558940736;1590258823973\
    1 -51 27034291558940680;-7162731991047 -52 27034291558940673;-6225110294869 -50 2703429155\
    6847616;13130498269867 -52 27034291556843584;-20503468447523 -51 27034291556843528;-229960\
    0487025 -51 27034291556843521;-509966071141 -50 27034291548454976;-1628527707577 -51 27034\
    291548454920;-12319808528795 -50 27034291548454913;-24156536754805 -50 27034291542167552;5\
    316177084033 -51 27034291542163968;-622868659369 -48 27034291542163520;-42926717055695 -5\
    1 27034291542163464;-24970968171909 -52 27034291542163457;-39605359931 -50 270342915400704\
    00;766729271705 -49 27034291540066368;2416748749557 -50 27034291540066312;8194742870383 -5\
    2 27034291540066305;-2089092688519 -47 27034283512168449;25323800580631 -52 27034283503779\
    841;-33303403182037 -51 27034283034017800;1924840259755 -48 27034283034017793;308689437036\
    91 -51 27034283019337729;-1262265605749 -47 27034282975301632;-30606981503625 -51 27034282\
    975297544;-4991584858697 -49 27034282975297537;-19907924857951 -50 27034282969006144;82881\
    22635697 -52 27034282969006081;49054415277921 -51 27034282966913024;1541986034719 -50 2703\
    4282966908936;254416276407 -51 27034282966908929;501774579949 -46 27034282958520328;-18541\
    54441943 -48 27034282958520321;2110964105467 -49 27034282952232960;-24570459124387 -50 270\
    34282952228872;31621257038263 -51 27034282952228865;189454275586653 -52 27034282950135808;\
    1510092170969 -50 27034282950131720;48309295842637 -52 27034282950131713;-12438053163615 -\
    51 27034240361168904;19099449246965 -52 27034240348590080;19504389324841 -51 2703424034858\
    6048;15562734546285 -51 27034240348585992;24288246393161 -51 27034240346489344;33102459394\
    79 -51 27034240279380480;-9547050486477 -51 27034240279379976;11629174359501 -51 270342402\
    77282824;-13561696589 -49 27034240019337216;8123826711647 -49 27034240019333184;-676133794\
    0627 -51 27034240019333128;2980114541079 -48 27034240010948608;3598749451085 -51 270342400\
    10945024;-4050261514319 -51 27034240010944520;11158470897429 -51 27034240008851456;9573192\
    564695 -50 27034240008847368;6914524751621 -51 27034240002556416;9551484841877 -49 2703424\
    0002555912;26363209689481 -52 27034240000462848;50690813163733 -52 27034240000458760;13995\
    204304457 -51 27034223311323144;52766607310757 -50 27034223311323137;113617422960031 -52 2\
    7034223305031688;35183422600013 -51 27034223305031681;-8596275488611 -51 27034223181300224\
    \x3b-2200108374229 -49 27034223181299776;-3667239331289 -51 27034223181299720;-12534998758\
    083 -50 27034223181299713;69535815347 -51 27034223170818048;-8093305088147 -51 27034223170\
    814464;191899399341 -48 27034223170814016;-3344488018071 -49 27034223170813960;-2223084342\
    557 -49 27034223170813953;6019447731427 -51 27034223168720896;-2422012910119 -51 270342231\
    68716864;32612235991517 -52 27034223168716808;34126395869149 -52 27034223168716801;2935646\
    322163 -51 27034223166620160;758404411025 -47 27034223103709184;-7814016392375 -51 2703422\
    3103705152;14325197105989 -49 27034223103705096;-39174309706867 -51 27034223103705089;1074\
    8614966779 -51 27034223099511296;-6411796801433 -50 27034223099510848;-9908316821247 -51 2\
    7034223099510792;8033415180747 -50 27034223099510785;1401417784111 -50 27034223097413696;6\
    0859384226165 -52 27034223097413640;38382872637767 -52 27034223097413633;-26943625619 -43 \
    27034222841565184;11570945537167 -50 27034222841561600;-7667278265707 -50 2703422284156115\
    2;432230891755 -47 27034222841561096;113819970142707 -51 27034222841561089;8652102548179 -\
    51 27034222839468032;434280842077 -50 27034222839464000;1570241113433 -50 2703422283946394\
    4;-10682185168195 -50 27034222839463937;646735713717 -48 27034222835273728;2058541615391 -\
    51 27034222835269696;-3110423549211 -51 27034222835269640;4950411012755 -50 27034222835269\
    633;-3401766854965 -49 27034222831079424;25240614870783 -51 27034222831075840;-59485537279\
    79 -51 27034222831075392;701140829315 -47 27034222831075336;-2699387594439 -50 27034222831\
    075329;-2288703530533 -50 27034222828982272;23575640819987 -51 27034222828978240;505207431\
    0895 -50 27034222828978184;-26857350581729 -51 27034222828978177;-99598294321 -44 27034222\
    822687232;414604216091 -51 27034222822686784;70766303417013 -52 27034222822686728;61601166\
    221367 -52 27034222822686721;4027246055909 -51 27034222820593664;-14553862269679 -51 27034\
    222820589632;15169962109279 -51 27034222820589576;40879206193327 -52 27034222820589569;675\
    9968260047 -52 27034215061127176;35539063474627 -52 27034214658474048;10853771121085 -51 2\
    7034214658473992;137807197157 -49 27034214658473985;-4238244477123 -51 27034214654280192;-\
    1193859848595 -52 27034214654279688;-49629694593885 -50 27034214654279681;41099777420591 -\
    52 27034214652182592;-505244118625 -48 27034214652182536;28847072699905 -50 27034214652182\
    529;2296037490959 -48 27034214647992320;21020090088255 -51 27034214647988736;-807300795133\
    3 -49 27034214647988232;-25934551635303 -50 27034214647988225;108885105862917 -52 27034214\
    645891136;4955176296855 -52 27034214645891080;24797181943609 -50 27034214645891073;2677160\
    1011445 -52 27034214591365128;888529491515 -51 27034214591365121;-408116213027 -48 2703421\
    4578786304;-11735778344877 -51 27034214578782720;-41966262825577 -52 27034214578782272;145\
    67136212985 -52 27034214578782216;33796396673551 -51 27034214578782209;34349887169299 -52 \
    27034214576685568;-3546768444057 -49 27034214524256264;473771608061 -46 27034214524256257;\
    495847506931 -51 27034214511677440;-4022132052727 -49 27034214511673856;8392092517757 -49 \
    27034214511673408;-7086912146929 -50 27034214511673352;-89582147511387 -50 270342145116733\
    45;17503969791153 -51 27034214509576704;-9571403536549 -51 27034214509576200;2011632180156\
    3 -51 27034214509576193;46133731011119 -52 27034214507479552;4170337648887 -51 27034214507\
    479048;22688708509751 -51 27034214507479041;-3262261395119 -52 27034214255820808;410074546\
    3241 -50 27034214255820801;-668061801693 -50 27034214249533440;-8955560819269 -51 27034214\
    249529856;18833901752593 -50 27034214249529408;-65589448432221 -52 27034214249529352;-1375\
    7732783149 -51 27034214249529345;-16595355521095 -51 27034214243241984;2821067541221 -51 2\
    7034214243238400;-4462956749031 -51 27034214243237952;-4224863649281 -52 27034214243237896\
    \x3b-11764530204389 -50 27034214243237889;-1943918569687 -51 27034214241144832;-9359733502\
    773 -51 27034214241141248;-138221599141 -45 27034214241140744;-41303777875 -48 27034214241\
    140737;1404349749941 -49 27034214239047680;2699819920799 -51 27034214239044096;29019982733\
    61 -49 27034214239043592;-108709482669277 -51 27034214239043585;-1475328503147 -50 2703421\
    4232752640;10508085771459 -52 27034214232752136;24726006799377 -51 27034214232752129;38762\
    986265183 -52 27034214230659072;279894494475 -45 27034214230655488;1195378279359 -51 27034\
    214230654984;-8910918892317 -51 27034214230654977;108420795650079 -52 27034210560639488;63\
    92441709719 -50 27034210560638984;51934772341675 -52 27034210560638977;5522073771651 -51 2\
    7034210558541888;1744468664287 -49 27034210296398336;32970324911589 -51 27034210296397832;\
    27505974223287 -51 27034210296397825;47809325540255 -51 27034210290106880;-3694676182393 -\
    49 27034210290106432;-955894324895 -48 27034210290106376;-15192786014563 -51 2703421029010\
    6369;7831574410257 -51 27034210283814976;14323774307313 -52 27034210283814920;793439718599\
    57 -52 27034210283814913;56742326912867 -52 27034210281718272;-43837560683 -44 27034210281\
    717768;10349007018575 -49 27034210281717761;-45983791431791 -52 27034210222997568;10684676\
    37933 -51 27034210222997512;-6156611695589 -50 27034210222997505;16092312167413 -51 270342\
    10214609408;26219910813625 -52 27034210214608904;15071314734931 -51 27034210214608897;4631\
    6671994075 -52 27034210212511752;178046442296153 -52 27034210212511745;35067776047993 -51 \
    27034209954562112;-3149580059019 -50 27034209954562056;-11490898998339 -51 270342099545620\
    49;3201314311569 -49 27034209946173952;273132463481 -50 27034209946173448;2260510633485 -4\
    8 27034209946173441;4836789358819 -50 27034209944076296;19839419764331 -51 270342099440762\
    89;28177611092857 -52 27034209935687688;54541718367395 -52 27034209935687681;443533863138\
    1 -52 27025994288202240;4431524843023 -52 27025994288201736;-8129429240427 -52 27025994286\
    105088;823635821287 -48 27025994286104640;-38344609421517 -52 27025993950560768;-119978126\
    78021 -51 27025993950560320;-5123431450943 -50 27025993950560264;759473702389 -50 27025993\
    948463616;12587595252385 -52 27025993948463112;18793265623855 -52 27025993940075008;226793\
    07549747 -52 27025993940074504;-1112259649409 -51 27025993818440192;5204764577341 -50 2702\
    5993818439744;419017850035 -52 27025993818439688;7801822029595 -52 27025993816343040;18143\
    585719015 -52 27025993816342592;-9898283188017 -52 27025993814245888;-8064835996351 -52 27\
    025993814245440;2080584243261 -51 27025993814245384;-2346772024829 -51 27025993812148736;5\
    654945035183 -52 27025993812148232;-359813829015 -49 27025993810051584;918565022643 -49 27\
    025993810051136;2829714287247 -50 27025993805857280;-1588457627623 -52 27025993805856832;1\
    5706996951 -44 27025993805856776;-9955429066161 -52 27025993803760128"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "136442321563 -52 270\
    25993803759624;-6541902266533 -52 27025993801662976;10647112611589 -52 27025993801662528;2\
    732893645419 -52 27025993749234176;1385780682605 -49 27025993749233728;76692107849 -47 270\
    25993749233672;-834401923111 -51 27025993747137024;-27756382641799 -52 27025993747136520;-\
    6874647478361 -52 27025993742942720;9715292528185 -52 27025993742942272;-9698087242183 -5\
    2 27025993742942216;366148315653 -51 27025993740845568;1768402147431 -49 27025993740845064\
    \x3b1018947868551 -52 27025993738748416;8727770854063 -52 27025993738747912;-378032529289 \
    -48 27025993734554112;9124194253773 -51 27025993734553664;-7948377622517 -52 2702599373455\
    3608;3346206105209 -52 27025993732456960;1222321367079 -52 27025993732456456;362497928166\
    1 -51 27025993682125312;772840536969 -50 27025993682124864;-11019612394373 -52 27025993682\
    124808;-230983362989 -52 27025993671639552;2284873068247 -51 27025993671639048;-4210492070\
    85 -50 27025993667445248;5483192976359 -52 27025993667444800;8754941719655 -52 27025993667\
    444744;1128648409003 -49 27025993665348096;-759841469007 -49 27025993665347592;-2466482064\
    479 -51 27025992140718592;4660969012085 -51 27025992140718088;914733567559 -49 27025992138\
    621440;-278463024359 -50 27025992138620992;-3902634050833 -51 27025991803077120;-148428112\
    17505 -52 27025991803076672;5822017843789 -51 27025991803076616;9932656258307 -51 27025991\
    800979968;1802392638357 -48 27025991800979464;6282565245069 -52 27025991792591360;10591126\
    026259 -52 27025991792590856;3481259536783 -50 27025991670956544;-50314939173761 -52 27025\
    991670956096;8088225323531 -52 27025991670956040;-1818062154529 -50 27025991668859392;1600\
    65137579 -50 27025991668858944"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 848).take 260) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.rows).drop 336).take 260 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 336 260
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 11131).take 374) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.rows).drop 379).take 374 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 379 374 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 634
    (certificateNumeral% "268896448904195845013343069879395425838611917338172049535846534239393\
    5227296215870626363326278791946055223606608441580367293308040077755904757179620860258560\
    7024113331194522042819389333731200676833329998243264579586113948700564880254867789197141\
    9839205704473350802")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 848).take 260)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 11131).take 374) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "3187247908091 -52 27025991666762240;-\
    6948630724259 -51 27025991666761792;-11051314188673 -52 27025991666761736;401238414803 -4\
    9 27025991664665088;3623543699531 -51 27025991664664584;3124933045673 -52 2702599166256793\
    6;-3507619584651 -50 27025991662567488;4933127115241 -51 27025991658373632;18397083437923 \
    -52 27025991658373184;-252311896691 -47 27025991658373128;-11717494160405 -52 270259916562\
    76480;2530657669741 -51 27025991656275976;92324877681 -47 27025991654179328;-1051449854817\
    9 -51 27025991654178880;-2639934225441 -52 27025991601750528;927477502155 -50 270259916017\
    50080;13617912708547 -52 27025991601750024;5937792245693 -52 27025991599653376;-6374099719\
    655 -51 27025991599652872;184288319381 -51 27025991595459072;-8132316110111 -52 2702599159\
    5458624;1050380131299 -51 27025991595458568;-8480216017301 -51 27025991593361920;142014397\
    83093 -52 27025991593361416;14429048527861 -51 27025991591264768;-7814009957135 -52 270259\
    91591264264;-6222144330233 -52 27025991587070464;-6658956127995 -52 27025991587070016;4456\
    968221885 -52 27025991587069960;1326137358325 -50 27025991584973312;424206184887 -50 27025\
    991584972808;-147652655079867 -52 27025925568725504;269514605595 -48 27025925568725000;267\
    5973947393 -51 27025925568724993;-2871433938829 -47 27025925566628352;29980971889605 -52 2\
    7025925566627904;7868691401979 -49 27025925566627841;-271358953108563 -51 2702592549951948\
    8;-12618043516049 -52 27025925499519040;-8615982199885 -50 27025925499518984;-100562911807\
    49 -51 27025925499518977;19909473731849 -50 27025925497422336;-17202532019811 -51 27025925\
    497421825;1484998606613 -52 27025925367398912;4210400156153 -50 27025925367398464;62614646\
    840005 -51 27025925367398401;-59007720005259 -52 27025925365301760;572073293273 -49 270259\
    25365301312;-29785913796039 -51 27025925365301249;-6137990979309 -48 27025925363204608;-96\
    337571325933 -51 27025925363204097;49177694235241 -51 27025925361107456;-4061513612065 -5\
    1 27025925361106945;41906284922569 -51 27025925359010304;10599200359665 -51 27025925359009\
    793;-86305639327215 -51 27025925231084032;-8552047985699 -51 27025925231083584;-1221197194\
    0659 -51 27025925231083528;-10488791549503 -50 27025925231083521;21560695847285 -51 270259\
    25228986880;4908729443767 -51 27025925228986376;253370666263 -49 27025925228986369;-352255\
    554793 -43 27025925224792576;-11794935870203 -52 27025925224792128;-16379491317119 -51 270\
    25925224792065;1076238871763 -52 27025925220598272;9854499446155 -51 27025925220597768;-87\
    3901915279 -52 27025925098963456;-20499734406945 -52 27025925098963008;14370530406981 -52 \
    27025925098962952;-10234796285797 -50 27025925098962945;-34775106874815 -52 27025925096866\
    304;-8412521449909 -51 27025925096865856;7573592414487 -51 27025925096865793;-532778896551\
    59 -52 27025925094769152;-11043822517281 -51 27025925094768704;-1134259895301 -51 27025925\
    094768648;17367903916987 -51 27025925094768641;-40148028925985 -52 27025925092672000;-9227\
    58612453 -50 27025925092671496;-7683361469101 -50 27025925092671489;-28117738155513 -51 27\
    025925090574848;2043870143093 -51 27025925090574400;-5420320874075 -51 27025925090574337;-\
    1240706788865 -52 27025925086380544;-3003294182977 -52 27025925086380096;1107386333757 -5\
    2 27025925086380040;-368583578637 -50 27025925084283392;3867422034661 -52 2702592508428288\
    8;-385091808123 -47 27025925082186240;-8792139613759 -52 27025925082185792;-9648892412651 \
    -48 27025925029757440;3456808364361 -52 27025925029756992;17667377647617 -52 2702592502975\
    6936;20487839242881 -51 27025925029756929;-12959155780213 -50 27025925027660288;-199342816\
    9597 -50 27025925027659784;2112701366785 -50 27025925027659777;-72500687836613 -51 2702592\
    5023465984;-1764137898285 -50 27025925023465536;-4499565951555 -51 27025925023465473;18909\
    90857147 -52 27025925019271680;-1087868406535 -48 27025925019271176;8952694787195 -51 2702\
    5925015077376;-3823602539947 -52 27025925015076928;6095071065255 -52 27025925015076872;169\
    55386395325 -52 27025925012980224;713112855703 -52 27025925012979720;-6656835354533 -52 27\
    025924962648576;-6333111894459 -52 27025924962648128;-6730252931127 -52 27025924962648072;\
    -15374335015511 -50 27025924962648065;-564054686923 -45 27025924960551424;-13219991278869 \
    -51 27025924960550913;16991676205051 -51 27025924956357120;4743360204955 -49 2702592495635\
    6609;3409742655109 -52 27025924952162816;9005460161763 -52 27025924952162312;48273021569 -\
    43 27025924947968512;-7571985983199 -52 27025924947968064;-148641594637 -48 27025924947968\
    008;2413139782515 -51 27025924945871360;-10146033592075 -52 27025924945870856;633164083527\
    1 -49 27025923421245440;20569074389149 -50 27025923421241856;-6547361879835 -51 2702592342\
    1241352;7241550623709 -49 27025923421241345;30168737680227 -50 27025923419144704;-62193726\
    87807 -52 27025923419144256;1427601871513 -50 27025923419144193;-18763765098709 -50 270259\
    23352039424;-231632449089675 -51 27025923352035840;-144161271467 -48 27025923352035392;-35\
    939744396825 -52 27025923352035336;10111739485415 -50 27025923352035329;3512613066119 -47 \
    27025923349942272;231479199489645 -52 27025923349938688;-8640003952987 -51 270259233499381\
    77;1323452859445 -49 27025923219918848;367663813271647 -52 27025923219915264;-757817382154\
    9 -51 27025923219914816;11641028902125 -48 27025923219914753;169338567751999 -51 270259232\
    17818112;-1571239572263 -48 27025923217817664;-1299359089859 -45 27025923217817601;-163672\
    24114811 -51 27025923215724544;-11488339907773 -48 27025923215720960;-34169493128253 -51 2\
    7025923215720449;4819775739415 -49 27025923213627392;170633924565117 -52 27025923213623808\
    \x3b-18653767430983 -50 27025923213623297;96999349616417 -51 27025923211526656;49309765819\
    751 -51 27025923211526145;-32876275140837 -51 27025923083603968;89231001801935 -52 2702592\
    3083600384;-19245013892471 -52 27025923083599936;-33218474334667 -52 27025923083599880;-89\
    0537055561 -50 27025923083599873;12008435068565 -49 27025923081506816;3201780091767 -48 27\
    025923081503232;-927613471721 -49 27025923081502728;-13705481857219 -51 27025923081502721;\
    10229793864125 -51 27025923077312512;184836289993519 -52 27025923077308928;4669187583611 -\
    50 27025923077308480;1944795172985 -51 27025923077308417;64454151606605 -52 27025923073118\
    208;103245087916699 -52 27025923073114624;2915905482897 -50 27025923073114120;-22708442158\
    339 -51 27025922951483392;-26687032559005 -52 27025922951479808;213840608511 -47 270259229\
    51479360;-139617558947 -50 27025922951479304;4553702723837 -48 27025922951479297;-71986994\
    131761 -52 27025922949382656;-7915284947535 -52 27025922949382208;-27313264823489 -50 2702\
    5922949382145;22306241490333 -50 27025922947289088;192743207630481 -52 27025922947285504;-\
    5962949307389 -51 27025922947285056;1572983146395 -49 27025922947285000;-16496681725475 -5\
    1 27025922947284993;6785329513833 -51 27025922945191936;-926436393831 -49 2702592294518835\
    2;5475457285983 -52 27025922945187848;-41048340317947 -51 27025922945187841;770107393837 -\
    52 27025922943091200;256137473855 -47 27025922943090752;57206055348335 -51 270259229430906\
    89;5277728596677 -48 27025922938900480;6031738487531 -49 27025922938896896;-2461816456625\
    5 -52 27025922938896448;-4187879849867 -52 27025922938896392;59291067053241 -52 2702592293\
    6803328;2045940084817 -48 27025922936799744;9016650772943 -52 27025922936799240;-517622314\
    497 -49 27025922934702592;5609903259433 -51 27025922934702144;15355253399251 -51 270259228\
    82277376;-193734817078847 -52 27025922882273792;1934172309287 -52 27025922882273344;365582\
    4543179 -51 27025922882273288;8186261939185 -49 27025922882273281;-1171610881033 -46 27025\
    922880180224;-17191459809969 -52 27025922880176640;-2016830405341 -49 27025922880176136;64\
    13578796295 -50 27025922880176129;2271530724681 -51 27025922875985920;-219695282410817 -5\
    2 27025922875982336;-3905693146999 -51 27025922875981888;1573722860995 -48 270259228759818\
    25;-5358826146703 -49 27025922871791616;-32212413522203 -51 27025922871788032;-32166950332\
    29 -50 27025922871787528;-832974079367 -47 27025922867597312;2243024340425 -50 27025922867\
    593728;776324438715 -49 27025922867593280;169027469607 -52 27025922867593224;3195676395296\
    3 -52 27025922865500160;17380410032761 -52 27025922865496576;-1666836325935 -52 2702592286\
    5496072;-517925634575 -51 27025921273761792;44097011915515 -51 27025921273758208;-84083526\
    70581 -51 27025921273757697;-3891817178279 -51 27025921271664640;40033871152861 -50 270259\
    21271661056;11353312843709 -49 27025921271660545;8957018487345 -51 27025920936148992;12735\
    99250475 -50 27025920936120320;38129522063979 -48 27025920936116736;74901888410131 -51 270\
    25920936116225;107058664484683 -51 27025920934019584;17676350636375 -50 27025920934019073;\
    -2598889312459 -51 27025920925630976;10222498052851 -51 27025920925630465;-362907480997 -5\
    0 27025920804028416;-7562828141023 -52 27025920803999744;5217968869837 -47 270259208039961\
    60;-10197036867765 -50 27025920803995649;-4675885065739 -51 27025920801931264;-32521122574\
    5 -51 27025920801902592;100728463228235 -51 27025920801899008;4451756727335 -50 2702592080\
    1898497;-7565501310659 -50 27025920799834112;11412880421885 -52 27025920799805440;30018593\
    3805399 -51 27025920799801856;41698874512963 -51 27025920799801345;-9466951656373 -52 2702\
    5920797708288;-56007044821279 -51 27025920797704704;4627914127551 -49 27025920797704193;-1\
    7901927420239 -52 27025920795611136;-9073534154237 -49 27025920795607552;9042910360843 -5\
    0 27025920795607041;1652388778745 -52 27025920791445504;915860488785 -49 27025920791416832\
    \x3b108717859852153 -51 27025920791413248;-51993496998735 -51 27025920791412737;4421350070\
    97 -49 27025920789348352;-1419407495215 -51 27025920789319680;86301265043665 -51 270259207\
    89316096;29249175713379 -51 27025920789315585;-10079672168027 -52 27025920787251200;-10174\
    9096211 -48 27025920787222528;10052240180127 -48 27025920787218944;11666941484463 -51 2702\
    5920787218433;7006968428243 -52 27025920667684864;44080772412383 -51 27025920667681280;-91\
    09043422393 -51 27025920667680769;-2023128306947 -52 27025920657227776;-4896003145345 -52 \
    27025920657199104;-12729013510983 -51 27025920657195520;-148642040383 -49 2702592065719500\
    9;4180026607891 -52 27025920653033472;-7824979694673 -51 27025920653004800;19543515481207 \
    -51 27025920653001216;10677776807859 -49 27025920653000705;7882268325677 -51 2702592064881\
    0496;96488286297693 -50 27025918788632577;120603273488339 -50 27025918786535936;5367681526\
    4393 -50 27025918786535425;117027205230609 -51 27025918778147328;112660481126097 -51 27025\
    918778146817;174191285217259 -49 27025918652318208;410309822717011 -51 27025918652317697;2\
    60226756947 -46 27025918650220545;-106431255454797 -50 27025918643929600;406736123739845 -\
    51 27025918643929089;56705574073603 -49 27025918641832448;17893404115913 -50 2702591864183\
    1937;110936803893297 -50 27025918639734785;-24681113964189 -52 27025719343186432;-44866597\
    662517 -52 27025719343185984;-57760774392257 -52 27025719343185921;-657805921535 -51 27025\
    719338995712;-3518934431471 -52 27025719338992128;14079238059227 -52 27025719338991680;-11\
    157290341705 -51 27025719338991624;59641243923727 -52 27025719338991617;2469042857969 -51 \
    27025719208972288;-10039713772387 -52 27025719208968704;32445796363717 -51 270257192089682\
    56;-2441784519357 -48 27025719208968200;-14770161469085 -52 27025719208968193;158847826289\
    5 -52 27025719206871552;-1216808439027 -51 27025719206871104;4867471529821 -52 27025719204\
    777984;2355812957597 -50 27025719204774400;3966170897423 -52 27025719204773952;-4456713145\
    175 -48 27025719204773896;-24803817505177 -52 27025719204773889;2979370951149 -51 27025719\
    200583680;340697831075 -49 27025719200580096;12158217713841 -52 27025719200579648;-1414718\
    266469 -51 27025719137669120;-23500500618015 -51 27025719137665536;-12125186222647 -51 270\
    25719137665088;-2530831189659 -48 27025719137665032;12645110400367 -52 27025719137665025;-\
    74105499687 -45 27025719133474816;8085248518383 -51 27025719133471232;39478436702003 -52 2\
    7025719133470784;-3116371562289 -51 27025719133470728;-119641259561 -49 27025719133470721;\
    1440150217285 -51 27025719131374080;6071254230523 -52 27025719131373632;247079140311 -51 2\
    7025719131373569;-3572249005651 -50 27025719007645696;-12365416703 -48 27025719007642112;2\
    5098241949111 -52 27025719007641664;1759442563603 -48 27025719007641608;6746473774013 -52 \
    27025719007641601;691615443721 -51 27025719005548544;16096222711397 -52 27025719005544960;\
    -13593667148739 -52 27025719005544512;7165174148751 -51 27025719005544456;-19789874021561 \
    -51 27025719005544449;-5549505965781 -49 27025719003451392;-1060123650251 -48 270257190034\
    47808;-18027185951041 -52 27025719003447360;-10643234219157 -51 27025719003447304;-3667035\
    3131047 -52 27025719003447297;-27051369580049 -52 27025718999257088;-2346772024829 -51 270\
    25718999253504;-9883792279561 -52 27025718999253056;2598520427629 -51 27025718999253000;-2\
    4075676492355 -52 27025718999252993;-35024526404521 -52 27025718997159936;8458208281259 -5\
    2 27025718997156352;-23524538128203 -52 27025718997155904;1961348233927 -49 27025718997155\
    848;-5825098872375 -50 27025718997155841;-569884887199 -52 27025718995059200;15706996951 -\
    44 27025718995058752;-6651430729679 -52 27025718995058689;8290323948973 -50 27025718992965\
    632;-51023358423 -48 27025718992962048;22679307549747 -52 27025718992961600;1381956370211 \
    -49 27025718992961544;1960928044463 -51 27025718992961537;21594044485735 -52 2702571893634\
    2528;-6078411678229 -51 27025718936338944;219916450571 -51 27025718936338496;-101614622623\
    1 -50 27025718936338440;-305812192487 -49 27025718936338433;9956569839109 -52 270257189321\
    48224;-137963942825 -50 27025718932144640;21999630891175 -52 27025718932144192;18504031697\
    269 -52 27025718930047488;-1490769201111 -52 27025718930047040;-11251907966261 -52 2702571\
    8930046977;442130152947 -50 27025718925856768;-2023605853429 -51 27025718925853184;-363003\
    826515 -50 27025718925852736;-2645001518731 -51 27025718925852680;217943854307 -50 2702571\
    8925852673;-6541902266533 -52 27025718923756032;10647112611589 -52 27025718923755584;-2097\
    567403759 -52 27025718806319104;13099165437511 -52 27025718806315520;-7546985890045 -50 27\
    025718806315072;20486402549863 -52 27025718806315016;2105812489163 -50 27025718806315009;-\
    13343914205699 -52 27025718804221952;-4962129365255 -52 27025718804218368;-934939628225 -4\
    8 27025718804217920;-10819549497009 -52 27025718804217864;-3196271435833 -51 2702571880421\
    7857;-18228956698723 -52 27025718802124800;11184116201345 -52 27025718802121216;-130062453\
    5653 -51 27025718802120768;-11736285687593 -51 27025718802120712;722458926493 -52 27025718\
    802120705;151852342057 -48 27025718797930496;-3665365754685 -52 27025718797926912;-4964441\
    898399 -52 27025718797926464;-3837638006697 -50 27025718797926408;11514528079279 -52 27025\
    718797926401;-22838458204565 -52 27025718795833344;-5018701004003 -51 27025718795829760;35\
    015175325065 -52 27025718795829312;-4798613383209 -51 27025718795829256;12987001792677 -5\
    2 27025718795829249;-26774037537491 -52 27025718793736192;1497438887229 -50 27025718793732\
    608;-3378631486023 -52 27025718793732160;-3773648219923 -51 27025718793732104;264169292248\
    9 -50 27025718793732097;2204746734063 -52 27025718791639040;-1050835461187 -50 27025718791\
    635456;8741356286859 -51 27025718791635008;10338131161269 -52 27025718791634952;-168777311\
    00067 -52 27025718791634945;6551203149519 -51 27025718789541888;4142536171799 -51 27025718\
    789538304;23731581483905 -52 27025718789537856;1592376375491 -52 27025718789537800;2160685\
    68757 -50 27025718789537793;1189384108717 -49 27025718787441152;-759841469007 -49 27025718\
    787440704;3976043496279 -52 27025718787440641;843662578255 -51 27025718785347584;122232136\
    7079 -52 27025718785343552;30858598173 -46 27025718785343489;6960474048447 -51 27025715182\
    440448;49608246658007 -49 27025715182436864;-7636822413547 -52 27025715182436416;-58732274\
    82887 -51 27025715182436360;57741100886747 -51 27025715182436353;12037491421029 -52 270257\
    15115331584;33091552728943 -50 27025715115328000;-6294429173985 -51 27025715115327552;-265\
    8475814139 -49 27025715115327496;-767026719087 -51 27025715115327489;10708930349673 -52 27\
    025715113234432;-96303995121439 -52 27025715113230848;-615317924615 -51 27025715113230400;\
    7868691401979 -49 27025715113230337;492810303945 -48 27025715048222720;-245396141764333 -5\
    2 27025715048219136;-14050947938137 -52 27025715048218688;-12675642664045 -50 270257150482\
    18632;-176420640630105 -52 27025715048218625;3725561803869 -52 27025715046125568;-15573414\
    1443711 -52 27025715046121984;-1058355618641 -48 27025715046121536;10798518039315 -51 2702\
    5715046121480;-8178577226735 -50 27025715046121473;-282478692045 -49 27025715044028416;-10\
    90546780441 -51 27025715044024832;8483456554595 -52 27025715044024384;13502127913219 -51 2\
    7025715044024328;-7966493389581 -51 27025715044024321;-11111635173295 -51 2702571491400499\
    2;-4422269695093 -51 27025714914001408;-371657100723 -47 27025714914000960;16204294321253 \
    -51 27025714914000904;-30337639192395 -52 27025714914000897;-18471377296945 -52 2702571491\
    1907840;-9665577286185 -51 27025714911904256;-7932330334649 -50 27025714911903808;75735924\
    14487 -51 27025714911903745;5099456332195 -51 27025714909810688;1257083775721 -49 27025714\
    909807104;3903737737447 -49 27025714909806656;-3271167269961 -51 27025714909806600"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-156910\
    71683615 -50 27025714909806593;-3796588350691 -52 27025714905616384;330716895297 -52 27025\
    714905612800;-2945493632701 -52 27025714905612352;-345339635035 -49 27025714846896128;-761\
    51227675745 -52 27025714846892544;8299825382615 -52 27025714846892096;-9159381872429 -51 2\
    7025714846892040;37010560491139 -51 27025714846892033;4513480513993 -51 27025714844798976;\
    -91419305718635 -52 27025714844795392;5531296673813 -50 27025714844794944;-766227392839 -5\
    1 27025714844794888;25278956458219 -50 27025714844794881;11049792984491 -52 27025714842701\
    824;-1367382159811 -49 27025714842698240;-4551004153667 -51 27025714842697792;148450467622\
    29 -51 27025714842697736;-125436544033057 -52 27025714842697729;-16337648331157 -52 270257\
    14838507520;2852370973289 -50 27025714838503936;-37454891112967 -52 27025714838503488;3019\
    73751357 -45 27025714838503432;-10128963744423 -52 27025714838503425;-125984396647 -52 270\
    25714836410368;-9158465041607 -52 27025714836406784;9209317528841 -51 27025714836406336;45\
    18922522129 -50 27025714836406280;1738176260673 -49 27025714836406273;221424240977 -47 270\
    25714779787264;-21558123416591 -48 27025714779783680;-10408593638283 -50 27025714779783232\
    \x3b1542488505835 -50 27025714779783176;-17885669024103 -50 27025714779783169;40123841480\
    3 -49 27025714777690112;-495402002978191 -52 27025714777686528;17095531265447 -51 27025714\
    777686080;445703032687 -49 27025714777686024;99721462073171 -51 27025714777686017;-1169970\
    3142861 -52 27025714775592960;1070201401643 -46 27025714775589376;2505910376165 -50 270257\
    14775588928;-1874369081175 -51 27025714775588872;6774991941851 -52 27025714775588865;65783\
    23541867 -51 27025714771398656;-54455548898475 -52 27025714771395072;10307785968733 -52 27\
    025714771394624"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 1108).take 235) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.rows).drop 84).take 235 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 84 235 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 11505).take 356) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.rows).drop 241).take 356 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 241
    356 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 591
    (certificateNumeral% "267531523956008054660221347182528537369634497981595055822301291662776\
    9072799822998785860709807375834447995144516585997235723758028773447399004990736634125692\
    3855426597499770462812656686828344322244660690437987014364796066695714219068930504816197\
    423863508366528040205747399910859547730865456541707373179655509")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 1108).take 235)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 11505).take 356) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-21038672136903 -51 27025714771394568\
    \x3b32200379380997 -51 27025714771394561;-8136691766855 -52 27025714769301504;-74016015499\
    347 -52 27025714769297920;-7736222682525 -52 27025714769297472;10398205511301 -51 27025714\
    769297416;-4166829456483 -51 27025714769297409;-1633641215123 -52 27025714767204352;989212\
    24332573 -51 27025714767200768;1929720765735 -49 27025714767200257;8201683221925 -51 27025\
    714712678400;291204669644755 -51 27025714712674816;2610442652133 -48 27025714712674368;-43\
    41914277749 -50 27025714712674312;-220485936625727 -52 27025714712674305;-246419399849 -4\
    7 27025714710581248;4172639660611 -47 27025714710577664;-16277995582199 -52 27025714710577\
    216;11020879970087 -51 27025714710577160;4153622799517 -46 27025714710577153;-228614370342\
    21 -52 27025714708484096;-70620001500243 -51 27025714708480512;-12672784751229 -52 2702571\
    4708480064;5608239870203 -50 27025714708480008;-99900730386457 -52 27025714708480001;-1480\
    850578575 -49 27025714704289792;-10543795261895 -51 27025714704286208;826599750835 -51 270\
    25714704285760;5118862941723 -50 27025714704285704;-23881554799149 -50 27025714704285697;-\
    13458142232201 -52 27025714702192640;-47922742732007 -51 27025714702189056;-1767317937414\
    7 -52 27025714702188608;20198234076287 -51 27025714702188552;58750546574577 -52 2702571470\
    2188545;1176406510511 -51 27025714700095488;-71087050645075 -51 27025714700091904;-2523118\
    96691 -47 27025714700091456;-19005219541693 -49 27025714700091393;11148648762821 -52 27025\
    714697998336;9843524700533 -48 27025714697994752;10591126026259 -52 27025714697994304;6744\
    4573238623 -52 27025714697994241;7812186071151 -52 27025714645569536;167468933855203 -51 2\
    7025714645565952;12764545496017 -51 27025714645565504;109519947620761 -52 2702571464556544\
    1;669038001879 -51 27025714643472384;-70244265451223 -52 27025714643468800;-1284826333734\
    3 -51 27025714643468352;-29785913796039 -51 27025714643468289;3882493115155 -51 2702571464\
    1375232;-72147487539745 -51 27025714641371648;-55246770167763 -52 27025714641371200;595592\
    34589365 -52 27025714641371137;-2599209026877 -52 27025714637180928;-26733039147637 -51 27\
    025714637177344;17623785362015 -52 27025714637176896;-5420320874075 -51 27025714637176833;\
    1977219321381 -51 27025714635083776;-34411549646923 -50 27025714635080192;8976277162855 -5\
    1 27025714635079744;-2214775703435 -49 27025714635079681;-5979559318965 -52 27025714632986\
    624;-21888688222749 -50 27025714632983040;2530657669741 -51 27025714632982592;-10454681320\
    9861 -52 27025714632982529;-2076343966845 -50 27025714630889472;12538411379819 -48 2702571\
    4630885888;18397083437923 -52 27025714630885440;104698544317201 -52 27025714630885377;9232\
    4877681 -47 27025714628792320;41906284922569 -51 27025714628788736;-10514498548179 -51 270\
    25714628788288;10599200359665 -51 27025714628788225;3796606388147 -51 27025714511351808;87\
    074305174107 -50 27025714511348224;-37695250843957 -52 27025714511347776;-1419030107707 -5\
    0 27025714511347720;3988770463185 -52 27025714511347713;-15218971635131 -52 27025714509254\
    656;248286700872885 -52 27025714509251072;-8095635986429 -52 27025714509250624;-8884947962\
    781 -51 27025714509250568;5411429422915 -49 27025714509250561;8235811725935 -52 2702571450\
    7157504;791755648335 -49 27025714507153920;15709674802095 -51 27025714507153472;1559332073\
    367 -48 27025714507153416;-16298930762119 -50 27025714507153409;-6319139547767 -52 2702571\
    4502963200;270012582531 -52 27025714502959616;-4593478316581 -50 27025714502959168;-418341\
    494219 -50 27025714502959112;-12608010357237 -52 27025714502959105;-10047659558059 -51 270\
    25714500866048;-2670135427409 -51 27025714500862464;12318513919099 -52 27025714500862016;-\
    766721677349 -50 27025714500861960;-4360765983769 -52 27025714500861953;11780953570365 -5\
    1 27025714498768896;-48896257781921 -50 27025714498765312;4456968221885 -52 27025714498764\
    864;6903525792253 -52 27025714498764801;4093363173245 -49 27025714496671744;11547426497840\
    7 -51 27025714496668160;-7814009957135 -52 27025714496667712;-10213944362949 -52 270257144\
    96667649;9588934296885 -52 27025714494574592;49762338313753 -50 27025714494571008;-6658956\
    127995 -52 27025714494570560;113665317887751 -52 27025714494570497;10400518598501 -51 2702\
    5714490380288;424206184887 -50 27025714490376256;-1134539921231 -52 27025714490376193;1080\
    4446795491 -50 27025712900767744;-410255705832869 -50 27025712900735488;-39971519066079 -5\
    2 27025712900735040;17170724131345 -47 27025712900734977;-47086178242275 -51 2702571289657\
    3440;-442959479918175 -51 27025712896544768;-133624833625635 -52 27025712896541184;5535970\
    525113 -52 27025712896540736;85615212289133 -50 27025712896540680;72775847480405 -51 27025\
    712896540673;-761203512469 -48 27025712766550016;-871728435452017 -52 27025712766521344;-8\
    7745600739255 -52 27025712766517760;3850314394287 -51 27025712766517312;-557958804125499 -\
    51 27025712766517256;73928327454071 -50 27025712766517249;-44204225586333 -51 270257127644\
    20608;-4737920678923 -51 27025712764420160;-27313264823489 -50 27025712764420097;-22446818\
    570087 -49 27025712762355712;-527698928360303 -52 27025712762327040;-17311546573515 -52 27\
    025712762323456;16068726850003 -52 27025712762323008;-137578785248123 -51 2702571276232295\
    2;18907977231961 -49 27025712762322945;60477209110733 -51 27025712758132736;-347932532222\
    1 -52 27025712758129152;-616819179667 -50 27025712758128704;1427601871513 -50 270257127581\
    28648;-90919424143681 -51 27025712695246848;-1278870282858415 -51 27025712695218176;-25651\
    1945576829 -52 27025712695214592;-783107781423 -47 27025712695214144;9525453467311 -47 270\
    25712695214088;34987844839627 -49 27025712695214081;-73282035230275 -51 27025712691052544;\
    -930619688294897 -51 27025712691023872;-136376471154451 -52 27025712691020288;-12969742680\
    55 -52 27025712691019840;-117272584923373 -49 27025712691019784;27155720613797 -51 2702571\
    2691019777;7232498921449 -51 27025712688955392;-5563864756713 -48 27025712688923136;-19599\
    16264735 -50 27025712688922688;54750526971817 -51 27025712688922625;-94388397774637 -51 27\
    025712565223424;-998070650310369 -52 27025712565194752;-1049899557789993 -51 2702571256519\
    1168;2164033999291 -52 27025712565190720;-312825070193887 -51 27025712565190664;-258449631\
    17069 -50 27025712565190657;9176852751947 -49 27025712563126272;164533262542659 -52 270257\
    12563097600;-28435642583081 -48 27025712563094016;-2876134781959 -50 27025712563093568;124\
    275697321387 -51 27025712563093512;-83168047273695 -51 27025712563093505;-192699572152451 \
    -51 27025712561029120;-285972284502847 -49 27025712561000448;-869424147831659 -51 27025712\
    560996864;-7933205995773 -50 27025712560996416;-198605608936709 -51 27025712560996360;-308\
    173332895833 -51 27025712560996353;-9383963536805 -47 27025712556834816;-1275213435971451 \
    -52 27025712556806144;-97359716959589 -51 27025712556802560;488410038277 -49 2702571255680\
    2112;-129093526485377 -50 27025712556802056;83851175161465 -51 27025712556802049;-17189230\
    6678569 -51 27025712554737664;-129418816471577 -49 27025712554708992;-1332926406171729 -5\
    1 27025712554705408;115124572379 -49 27025712554704960;-58438686396699 -49 270257125547049\
    04;-11971773528015 -50 27025712554704897;-232346440382121 -51 27025712552640512;-232861425\
    409093 -49 27025712552608256;-1558138074885 -43 27025712552607745;-18583017685997 -49 2702\
    5712550543360;-7360416075951 -51 27025712550514688;-213484934653347 -50 27025712550511104;\
    -15862616111155 -47 27025712550510600;-20056646726079 -48 27025712550510593;6568200766787\
    7 -51 27025712493920256;-34214502340691 -47 27025712493891584;-103099508990179 -48 2702571\
    2493888000;-8888184044701 -52 27025712493887552;-82949144013123 -51 27025712493887496;-604\
    5477475723 -46 27025712493887489;338102116728691 -52 27025712489697280;398245214459 -51 27\
    025712489693696;5592927452527 -51 27025712489693248;-1299359089859 -45 27025712489693192;5\
    7206055348335 -51 27025712489693185;11479660294017 -49 27025712487628800;-250783270083682\
    7 -52 27025712487596544;-6460804751185 -50 27025712487596096;-233027605764317 -51 27025712\
    487596033;4197384221541 -46 27025712483434496;-762643286675541 -51 27025712483405824;-1095\
    14039033233 -49 27025712483402240;-3498499072595 -46 27025712483401736;-65673516537803 -5\
    1 27025712483401729;96999349616417 -51 27025712481305088;49309765819751 -51 27025712481304\
    577;-6537883391471 -52 27025710417711104;-8910585653721 -52 27025710417707520;-18028618748\
    889 -52 27025710417707016;20539658724643 -52 27025710417707009;1576609959715 -51 270257104\
    13545472;-23445811644741 -52 27025710413516800;-6167170027757 -52 27025710413513216;-63951\
    583727729 -52 27025710413512768;-65861159554493 -52 27025710413512712;14993675438601 -51 2\
    7025710413512705;-2757249553105 -50 27025710409322496;-4938990167463 -50 27025710409318408\
    \x3b-36757691682873 -52 27025710409318401;-89319871271 -51 27025710405156864;-352182110118\
    1 -50 27025710405124608;-4456713145175 -48 27025710405124160;-51190384406791 -52 270257104\
    05124097;-468442795921 -52 27025710403059712;-1670560329365 -49 27025710403031040;-2726531\
    94755 -48 27025710403027456;-11157290341705 -51 27025710403027008;7631975518065 -49 270257\
    10403026952;34426001843 -43 27025710403026945;-9172388948003 -52 27025710214316032;7891876\
    35005 -49 27025710214287360;1237347509909 -52 27025710214283776;954424676575 -49 270257102\
    14283328;-46520897479709 -52 27025710214283272;762240651935 -48 27025710214283265;-6236925\
    666469 -52 27025710203830272;-8150877757413 -51 27025710203801600;7769800039441 -52 270257\
    10203798016;-7426328624941 -50 27025710203797568;4215036555859 -50 27025710203797512;42736\
    83396441 -52 27025710203797505;-33871635811 -49 27025710201733120;-4071138723467 -52 27025\
    710201704448;-4972996107127 -52 27025710201700864;-13960962765333 -50 27025710201700416;-2\
    3506593940911 -51 27025710201700360;1256820216047 -52 27025710201700353;962565992645 -49 2\
    7025710197538816;-2315033457993 -50 27025710197506560;-4798613383209 -51 27025710197506112\
    \x3b34208699386345 -52 27025710197506049;-5822321696869 -51 27025710195412992;24707914031\
    1 -51 27025710195408904;6336370815515 -52 27025710195408897;59051543701297 -49 27025650623\
    709696;-1966948675333 -48 27025650623709248;248892831580323 -51 27025650623709185;18719717\
    7312063 -51 27025650623709184;21941806591949 -51 27025650619518976;6528477337517 -50 27025\
    650619515392;1906767430237 -51 27025650619514944;21990164496857 -51 27025650619514888;1122\
    49319150125 -52 27025650619514881;76850508695489 -51 27025650619514880;84934062776279 -50 \
    27025650489495552;-219548003473223 -52 27025650489491968;-123256837042853 -52 270256504894\
    91520;-18667859310587 -51 27025650489491464;14622196888763 -52 27025650489491457;-14373006\
    0854565 -51 27025650489491456;4241552935261 -52 27025650487394816;-15995946899461 -51 2702\
    5650487394368;-12372961486297 -51 27025650487394305;-31098215048483 -51 27025650487394304;\
    -51798718148157 -52 27025650485301248;-616455947193 -50 27025650485297664;3761644108881 -5\
    1 27025650485297216;-69752650199329 -51 27025650485297160;1793764302891 -50 27025650485297\
    153;-43071630371039 -51 27025650485297152;48716178879759 -51 27025650481106944;-4994556403\
    2599 -51 27025650481103360;49652242899799 -52 27025650481102912;24597886539073 -51 2702565\
    0481102856;-14986948105763 -51 27025650481102849;86026609054807 -51 27025650481102848;-854\
    7112014339 -50 27025650288168960;69129297935703 -51 27025650288165376;1967918392543 -48 27\
    025650288164928;131034864594491 -52 27025650288164872;-124806356686745 -52 270256502881648\
    65;22339142734703 -50 27025650288164864;22044190629127 -50 27025650286071808;437159455631\
    1 -48 27025650286068224;17235390796493 -50 27025650286067776;12799744126997 -52 2702565028\
    6067720;-3011341214005 -51 27025650286067713;-39694229360547 -51 27025650286067712;2911605\
    62740979 -52 27025650283974656;-42148316499431 -52 27025650283971072;-6531358094055 -51 27\
    025650283970624;-76999703120519 -52 27025650283970568;-16289946251927 -52 2702565028397056\
    1;57412861823091 -50 27025650283970560;166640441159999 -52 27025650279780352;-201586194457\
    27 -52 27025650279776768;15418215565113 -50 27025650279776320;-2748211801743 -50 270256502\
    79776264;-20431921740037 -51 27025650279776257;3901121993667 -49 27025650279776256;4079746\
    4517 -44 27025650275582464;1107386333757 -52 27025650275582016;8966311068541 -52 270256502\
    75581953;-10333662196231 -52 27025650273488896;-2756642279507 -50 27025650273485312;985449\
    9446155 -51 27025650273484864;-6243044071451 -52 27025650273484808;-6394078159669 -50 2702\
    5650273484801;9720473972281 -50 27025650216865792;35990994752381 -52 27025650216862208;-59\
    849294335811 -52 27025650216861760;278347342478647 -52 27025650216861704;54419013172089 -5\
    1 27025650216861697;135266227379441 -51 27025650216861696;-65492618561443 -52 270256502126\
    71488;1402331409309 -49 27025650212667904;-13236374284843 -51 27025650212667456;-538337203\
    1745 -50 27025650212667400;13452236948787 -51 27025650212667393;-49721700046293 -51 270256\
    50212667392;169614739633 -48 27025650206380032;-6790825438497 -51 27025650206376448;216031\
    962921 -50 27025650206376000;-6843129001325 -52 27025650206375944;2665972013651 -50 270256\
    50206375937;-385091808123 -47 27025650204279296;-8792139613759 -52 27025650204278848;37693\
    9661923 -46 27025650086842368;3680440601263 -52 27025650086838784;-30883016192871 -52 2702\
    5650086838336;60938840336647 -51 27025650086838280;-1389186686425 -52 27025650086838273;60\
    386327081619 -51 27025650086838272;9625030908203 -50 27025650084745216;-103341640606543 -5\
    2 27025650084741632;16711997383107 -52 27025650084741184;35390166803047 -52 27025650084741\
    128;13385173504915 -51 27025650084741121;-13239589765775 -49 27025650084741120;10083666889\
    7077 -52 27025650082648064;-22993188916495 -51 27025650082644480;41793935096271 -52 270256\
    50082644032;-11760120437439 -49 27025650082643976;54360084550503 -52 27025650082643969;103\
    398469681563 -51 27025650082643968;-30112179384061 -52 27025650078453760;-6386238432161 -5\
    0 27025650078450176;-44818493736151 -52 27025650078449728;3272351978051 -51 27025650078449\
    672;-1569007078367 -50 27025650078449665;-40125396685409 -51 27025650078449664;7607351775\
    5 -47 27025650074259456;-1967071007275 -50 27025650074255872;7550265613509 -51 27025650074\
    255424;-6147734605797 -50 27025650074255368;-34975992475601 -52 27025650074255361;-1109707\
    503263 -52 27025650072162304;19227783306383 -51 27025650072158720;-309127500293 -46 270256\
    50072158272;2912991464529 -51 27025650072158216;-15859546953865 -52 27025650072158209;1321\
    9757685269 -52 27025650070065152;12590394236591 -51 27025650070061568;-5697794261573 -51 2\
    7025650070061120;4432790337071 -51 27025650070061064;-3571291769519 -51 27025650070061057;\
    4866722066375 -52 27025650067964416;-10146033592075 -52 27025650067963968;5964988840681 -5\
    2 27025650067963905;-1438831141613 -49 27025650065870848;713112855703 -52 2702565006586681\
    6;-514090632005 -50 27025650065866753;-636262081789 -47 27025646462963712;-7547333514851 -\
    48 27025646462960128;-4760995280169 -48 27025646462959680;60073680654889 -51 2702564646295\
    9624;59026262066877 -51 27025646462959617;523845961430631 -51 27025646462959616;3798666056\
    385 -51 27025646395883520;10599860964497 -48 27025646395854848;-180041057079127 -50 270256\
    46395851264;-91634963499883 -51 27025646395850816;-2995180620905 -49 27025646395850760;528\
    14026062359 -51 27025646395850753;-37171292184141 -47 27025646395850752;-41049807921 -50 2\
    7025646393786368;15803559498223 -52 27025646393757696;81881602052941 -51 27025646393754112\
    \x3b10215907036683 -49 27025646393753664;-41060947330267 -51 27025646393753608;92720638074\
    55 -50 27025646393753601;180596389353437 -51 27025646393753600;-25859186204829 -52 2702564\
    6328774656;835196658699409 -52 27025646328745984;212516845258505 -50 27025646328742400;-19\
    830246265717 -52 27025646328741952;74911282879079 -49 27025646328741896;135632731172129 -4\
    9 27025646328741889;18385477436497 -46 27025646328741888;-1333383994699 -49 27025646326677\
    504;-28765637482607 -48 27025646326648832;254661215299973 -51 27025646326645248;2960974067\
    6521 -50 27025646326644800;69310479542537 -51 27025646326644744;-70553762862307 -50 270256\
    46326644737;-103649771429527 -51 27025646326644736;-7758881057971 -51 27025646324551680;-1\
    2964504698129 -50 27025646324548096;-1059554236685 -47 27025646324547648;-53196016004117 -\
    51 27025646324547592;60618698957015 -51 27025646324547585;127609527150469 -51 270256463245\
    47584;-3335176914055 -50 27025646194556928;72126818227317 -51 27025646194528256;-271316601\
    8689 -45 27025646194524672;-19771018106941 -49 27025646194524224;33073096381435 -51 270256\
    46194524168;-23347318164001 -51 27025646194524161;-286832476462459 -51 27025646194524160;-\
    3943572910671 -51 27025646192459776;-139106114421791 -51 27025646192431104;-6965399584233\
    9 -51 27025646192427520;-5639721793549 -51 27025646192427072;2510568479709 -50 27025646192\
    427016;44163046099699 -51 27025646192427009;94722711800615 -50 27025646192427008;-30763917\
    33911 -51 27025646190362624;-285089100070557 -52 27025646190333952;31745191361777 -50 2702\
    5646190330368;-15753821807455 -49 27025646190329920;-44561567059999 -49 27025646190329864;\
    21539752457545 -50 27025646190329857;-265302422042051 -51 27025646190329856;-142288403093\
    9 -52 27025646186168320;31040309443681 -52 27025646186139648"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "8584309569651 -50 27025646186\
    136064;9465396037057 -52 27025646186135616;-56680484444097 -51 27025646186135560;-52457343\
    18285 -50 27025646186135553;69828411754405 -51 27025646186135552;3996834159855 -52 2702564\
    6060339200;30808319677915 -52 27025646060310528;232671498652137 -51 27025646060306944;5133\
    6834102345 -51 27025646060306496;-68100231511043 -51 27025646060306440;-87324835175495 -5\
    1 27025646060306433;-55709397638677 -51 27025646060306432;6472820368337 -51 27025646058242\
    048;-130221495559977 -52 27025646058213376;248541609703063 -51 27025646058209792;827566683\
    45585 -52 27025646058209344;-42684512091217 -51 27025646058209288;21956441806461 -50 27025\
    646058209281;222997204333575 -51 27025646058209280;-96417756082509 -51 27025646056116224;1\
    09078277248335 -51 27025646056112640;-16411548850111 -49 27025646056112192;-8517519343127\
    3 -51 27025646056112136;62503967470443 -50 27025646056112129;37011910167871 -49 2702564605\
    6112128;88225619399 -52 27025646051950592;-127025284057603 -51 27025646051921920;847016406\
    433 -46 27025646051918336;-28738372298229 -51 27025646051917888;-2162618159763 -46 2702564\
    6051917832;1926851323369 -46 27025646051917825;-917729461839 -44 27025646051917824;-665979\
    113583 -51 27025646047727616;41542549355415 -51 27025646047724032;22962250123319 -50 27025\
    646047723521;57852198233563 -51 27025645993201664;-416719223325433 -51 27025645993198080;-\
    29344937976411 -50 27025645993197632;45009105282539 -51 27025645993197576;118798345330411 \
    -52 27025645993197569;-4433779790637 -46 27025645993197568;19309796574317 -52 270256459911\
    33184;-25907112850747 -52 27025645991104512;-22340137843227 -49 27025645991100928;-3958968\
    3688703 -51 27025645991100480;19000391694747 -51 27025645991100424;-31063087078777 -50 270\
    25645991100417;-25247242047841 -51 27025645991100416;-14140115207597 -52 27025645989036032\
    \x3b-32871307584351 -52 27025645989007360;184313972051835 -51 27025645989003776;-384428328\
    72203 -52 27025645989003328;-1758725630057 -48 27025645989003272"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 1343).take 282) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.rows).drop 319).take 282 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 319
    282 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 11861).take 410) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.rows).drop 85).take 410 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 85
    410 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 692
    (certificateNumeral% "108390482733578951044645710850237901969853579026283165510840859700291\
    9835433380960632165259230092090132171960941038112237921392936408566173307725263947091469\
    3126923423875656809379605175962992558475641415244141359911122227538535057940818876372012\
    4505135702521069658160652709826538764386032705336412732065866136")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 1343).take 282)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 11861).take 410) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-131343165288709 -51 2702564598900326\
    5;14819104608393 -50 27025645989003264;-34895315429 -48 27025645984841728;-14794982117881\
    1 -52 27025645984813056;-59942513507213 -50 27025645984809472;-111633448499271 -52 2702564\
    5984809024;-775177582417 -48 27025645984808968;-382777232443 -50 27025645984808961;2980051\
    1113305 -51 27025645984808960;7997928063887 -52 27025645980647424;7299113309809 -50 270256\
    45980618752;17207829391777 -48 27025645980615168;-4187879849867 -52 27025645980614720;-312\
    048572045 -43 27025645980614657;-34267923520137 -52 27025645978521600;-48149857199451 -50 \
    27025645978518016;2915905482897 -50 27025645978517568;-5913321862921 -49 27025645978517505\
    \x3b-16561665632071 -52 27025645926121472;-2557348217317 -52 27025645926092800;-6153339430\
    1933 -50 27025645926089216;6027972709073 -50 27025645926088768;-920507870663 -50 270256459\
    26088712;61654159619781 -51 27025645926088705;-67742224308095 -49 27025645926088704;-15497\
    4133103 -46 27025645924024320;54533912858061 -52 27025645923995648;94643904265535 -50 2702\
    5645923992064;-6032747300539 -51 27025645923991616;1524269460655 -49 27025645923991560;-30\
    178784449387 -51 27025645923991553;7245852048723 -48 27025645923991552;2674664645013 -52 2\
    7025645921927168;55377794872203 -52 27025645921898496;78935519103537 -50 27025645921894912\
    \x3b-1134549329077 -47 27025645921894464;99307260881903 -50 27025645921894408;223009514035\
    39 -51 27025645921894401;-13247361799293 -47 27025645921894400;-13090370182043 -52 2702564\
    5917732864;4891473377289 -50 27025645917704192;-176869469663 -49 27025645917700608;-604733\
    24097419 -52 27025645917700160;-341126610193 -45 27025645917700104;72586112180443 -51 2702\
    5645917700097;10582887270483 -50 27025645917700096;177566486075 -51 27025645913538560;1994\
    3920630517 -52 27025645913509888;118905431857685 -51 27025645913506304;9016650772943 -52 2\
    7025645913505856;-381482417759 -50 27025645913505793;-10415484810779 -52 27025645911441408\
    \x3b570922123411 -50 27025645911412736;-70215095372933 -51 27025645911409152;-246181645662\
    55 -52 27025645911408704;31605437969585 -50 27025645911408641;-31391012025 -45 27025645909\
    344256;-5268126019541 -52 27025645909315584;10052240180127 -48 27025645909312000;560990325\
    9433 -51 27025645909311552;11666941484463 -51 27025645909311489;5092957169143 -52 27025645\
    791903744;-16938607856109 -50 27025645791875072;-16256926216113 -48 27025645791871488;-150\
    3935406905 -48 27025645791871040;-10956840665363 -51 27025645791870984;-3329109738415 -49 \
    27025645791870977;-66751790854135 -51 27025645791870976;-13673282649 -46 27025645789806592\
    \x3b-9926776862839 -52 27025645789777920;63410846341 -44 27025645789774336;201710939331 -5\
    1 27025645789773888;7429037264755 -50 27025645789773832;3763274288045 -51 2702564578977382\
    5;30590234711613 -51 27025645789773824;-2793967215017 -51 27025645787709440;-4451763844345\
    5 -51 27025645787680768;-7219430635997 -50 27025645787677184;-166868162329 -44 27025645787\
    676736;-42946121449847 -50 27025645787676680;29305208044689 -50 27025645787676673;-1837149\
    5302723 -50 27025645787676672;5975906581583 -52 27025645783515136;-91249819841941 -51 2702\
    5645783486464;-1878546146623 -48 27025645783482880;-95925550982177 -52 27025645783482432;-\
    30228785142269 -51 27025645783482376;3230443799745 -51 27025645783482369;-59398731099355 -\
    50 27025645783482368;3808987535641 -51 27025645779320832;-34720162602293 -51 2702564577929\
    2160;-23258664267697 -48 27025645779288576;169027469607 -52 27025645779288128;-13586716115\
    553 -49 27025645779288065;4340394378271 -51 27025645777223680;-113175114459509 -52 2702564\
    5777195008;-31658239094379 -51 27025645777191424;-3216695033229 -50 27025645777190976;-325\
    22120060503 -51 27025645777190913;-13200109836091 -52 27025645775126528;-9401793961011 -5\
    1 27025645775097856;-40999501940737 -50 27025645775094272;776324438715 -49 270256457750938\
    24;28641517925957 -51 27025645775093761;-3041679231677 -51 27025645770932224;6800973353943\
    7 -52 27025645770903552;17878118455605 -51 27025645770899968;-1666836325935 -52 2702564577\
    0899520;-1796891309727 -51 27025645770899457;-31477559247865 -49 27025644181258304;2419446\
    63616643 -49 27025644181258241;604781600530945 -51 27025644181258240;57980238356531 -51 27\
    025644177064000;181627503658171 -50 27025644177063944;602362285859013 -51 2702564417706393\
    7;568356394375229 -51 27025644177063936;22675670631913 -49 27025643845746688;-898939283237\
    5 -49 27025643845718016;-249465805935351 -50 27025643845714432;-93563997365499 -50 2702564\
    3845713984;448580927707919 -51 27025643845713928;-79008549926611 -50 27025643845713921;-15\
    52438019280233 -51 27025643845713920;-248298774149245 -51 27025643843616832;4880165324873\
    1 -49 27025643843616776;-36290293630571 -49 27025643843616769;-167706584788301 -51 2702564\
    3843616768;-417401086677215 -51 27025643841552384;18847915046083 -48 27025643841523712;390\
    28945907417 -50 27025643841520128;14001903489091 -48 27025643841519680;76080722125133 -48 \
    27025643841519624;-689798755193969 -50 27025643841519617;-656038056109013 -50 270256438415\
    19616;7153033375197 -50 27025643837325376;60705739587653 -48 27025643837325320;-4795219701\
    50217 -51 27025643837325313;666222487310175 -51 27025643837325312;-157338797019023 -51 270\
    25643833163776;-96481126230493 -51 27025643833131520;-522671643518531 -51 2702564383313100\
    9;46346577029265 -51 27025643833131008;9498987770295 -49 27025643831066624;12067917850110\
    1 -51 27025643831037952;3903101927057 -50 27025643831034368;341876506946199 -50 2702564383\
    1033864;-204904084591271 -51 27025643831033857;935263952782267 -51 27025643831033856;29609\
    560320599 -50 27025643774410816;208758805948585 -51 27025643774410760;-73141571709325 -50 \
    27025643774410753;-855100994076437 -50 27025643774410752;-6331669640695 -50 27025643763957\
    760;92869520456297 -50 27025643763929088;679964676763793 -51 27025643763925504;-9489576806\
    5515 -51 27025643763925000;25841640532779 -50 27025643763924993;-66217814736493 -49 270256\
    43763924992;110936803893297 -50 27025643761827841;386815718849787 -51 27025642033775104;-2\
    5577163644895 -51 27025642033774656;329018924337117 -52 27025642033774593;35312618359289 -\
    47 27025642033774592;9835905642525 -52 27025642029613056;30549909506229 -48 27025642029584\
    384;32741441411679 -51 27025642029580800;4470015112463 -50 27025642029580352;3263601003481\
    5 -50 27025642029580296;46658038632973 -51 27025642029580289;568681220674903 -51 270256420\
    29580288;-3869872574569 -50 27025641899589632;277752726116667 -52 27025641899560960;-12974\
    86081571 -44 27025641899557376;-10864297096971 -51 27025641899556928;71724560364869 -51 27\
    025641899556872;-83786663036197 -51 27025641899556865;-184052995956771 -51 270256418995568\
    64;-920592762727 -52 27025641897492480;-31737741650105 -50 27025641897460224;1325048306687\
    5 -49 27025641897459776;54703535231601 -52 27025641897459713;-261860625249 -46 27025641897\
    459712;-7470620659489 -51 27025641895395328;-9392074834081 -47 27025641895366656;225259208\
    09255 -51 27025641895363072;65293735502893 -51 27025641895362624;-62441417361657 -50 27025\
    641895362568;-42416418702985 -50 27025641895362561;15141183797205 -48 27025641895362560;-5\
    179986318257 -50 27025641891201024;-52701243787617 -51 27025641891172352;-42896184144315 -\
    51 27025641891168768;15262183458361 -49 27025641891168320;-276146833017 -50 27025641891168\
    264;-89559812225465 -52 27025641891168257;40342737287723 -51 27025641891168256;-5246617596\
    505 -52 27025641698263040;-66024148534105 -51 27025641698234368;-8573611366831 -52 2702564\
    1698230784;26223741728387 -51 27025641698230336;-6641508782611 -48 27025641698230280;40325\
    84739129 -51 27025641698230273;-62188406798247 -50 27025641698230272;8769992748705 -52 270\
    25641696165888;42228819555407 -50 27025641696137216;7386736050347 -50 27025641696133632;53\
    725368049091 -50 27025641696133184;-875361819417 -49 27025641696133128;100643083155995 -5\
    2 27025641696133121;-10265661141271 -50 27025641696133120;-5189632149677 -51 2702564169406\
    8736;219539301936275 -52 27025641694040064;-56856230957659 -52 27025641694036480;343044730\
    0137 -51 27025641694036032;-81153554861327 -51 27025641694035976;32573626437593 -52 270256\
    41694035969;-7732418790071 -47 27025641694035968;-4011488777221 -52 27025641689874432;5236\
    1685302627 -51 27025641689845760;75028951157265 -51 27025641689842176;82732495399565 -51 2\
    7025641689841728;14722279765091 -52 27025641689841672;-44262491848327 -51 2702564168984166\
    5;-44596460504559 -51 27025641689841664;8502426342499 -52 27025641685680128;-994303718243\
    5 -52 27025641685647872;-3271167269961 -51 27025641685647424;-29799018087489 -51 270256416\
    85647361;969873223923 -51 27025641683582976;-40600221787 -52 27025641683554304;-2018221129\
    5079 -52 27025641683550720;13502127913219 -51 27025641683550272;-2208299297329 -50 2702564\
    1683550216;22138129228065 -52 27025641683550209;52336821093 -45 27025641496936448;11732855\
    69727 -52 27025641496907776;-556935753181775 -52 27025641496904192;36014731676321 -51 2702\
    5641496903744;-10007728224249 -48 27025641496903688;-307295006899537 -52 27025641496903681\
    \x3b30294184043253 -50 27025641496903680;-9417476121123 -52 27025641494839296;166477995771\
    11 -49 27025641494810624;-235865278820815 -52 27025641494807040;72526895238755 -51 2702564\
    1494806592;32637921884821 -51 27025641494806536;5045426202189 -48 27025641494806529;-53641\
    739959291 -51 27025641494806528;-14667977216425 -52 27025641492742144;67763370157827 -51 2\
    7025641492713472;27765350552513 -51 27025641492709888;4112309186885 -48 27025641492709440;\
    -4846591102241 -51 27025641492709384;30197199448359 -51 27025641492709377;-40507411013155 \
    -51 27025641492709376;-4693501221621 -51 27025641488547840;146790232375595 -52 27025641488\
    519168;-29267514651905 -51 27025641488515584;93134130888203 -51 27025641488515136;17504403\
    207153 -49 27025641488515080;-6676608682703 -49 27025641488515073;40811211773439 -51 27025\
    641488515072;-2551303336265 -50 27025641484353536;-2812875292955 -52 27025641484324864;-50\
    10973824817 -52 27025641484321280;3975122084223 -48 27025641484320832;-2131604877931 -51 2\
    7025641484320776;-27586036223737 -52 27025641484320769;-15400944321193 -52 270256414822563\
    84;-3754196413247 -51 27025641482227712;-5747047568263 -52 27025641482224128;1400836377379\
    1 -51 27025641482223680;-109768404863285 -52 27025641482223624;1197576159077 -50 270256414\
    82223617;-23450166206129 -52 27025641478062080;8844399230093 -52 27025641478029824;-766721\
    677349 -50 27025641478029376;-5540635302605 -50 27025641478029313;-8186668525647 -51 27025\
    641475964928;-6305455476313 -51 27025641475936256;4518922522129 -50 27025641475932224;1738\
    176260673 -49 27025641475932168;-18024681596645 -52 27025641475932161;124032317338931 -50 \
    27025637805920256;424635661329269 -51 27025637805916672;-188374369003491 -51 2702563780591\
    6168;-277193079706997 -51 27025637805916161;-50972868682599 -51 27025637805916160;59834814\
    723283 -50 27025637803851776;82996046165259 -50 27025637803823104;244642305073527 -50 2702\
    5637803819520;250894723614179 -51 27025637803819072;-191170368743733 -51 27025637803819016\
    \x3b-135712187240061 -51 27025637803819009;238261958974575 -50 27025637803819008;531694568\
    746229 -51 27025637470404608;390989430330109 -51 27025637470375936;-149606664113889 -50 27\
    025637470372352;144997002268191 -51 27025637470371904;-49283278322879 -51 2702563747037184\
    8;-619718868422233 -51 27025637470371841;-100492812330097 -49 27025637470371840;1024934924\
    163143 -51 27025637468307456;326379868391949 -51 27025637468278784;485601483736861 -51 270\
    25637468275200;256868659835309 -50 27025637468274752;37123868142551 -50 27025637468274696;\
    -70950322433825 -50 27025637468274689;2085744485999805 -51 27025637468274688;3818430771499\
    5 -50 27025637466181632;5707924997757 -49 27025637466178048;41554500860325 -50 27025637466\
    177544;-91781430416499 -49 27025637466177537;-161029873157261 -50 27025637466177536;132520\
    912817041 -51 27025637457821696;-5172806174485 -50 27025637457793024;26278553619181 -49 27\
    025637457789440;80684461786611 -51 27025637457788992;-34801910473981 -51 27025637457788936\
    \x3b57795365465473 -49 27025637457788929;456471229152885 -51 27025637457788928;35433276672\
    9715 -50 27025637403295744;533602149096781 -52 27025637403267072;91237324486591 -49 270256\
    37403263488;-180634994057141 -50 27025637403263040;24644035377165 -50 27025637403262984;-7\
    39669970677067 -52 27025637403262977;237809048668583 -51 27025637403262976;109169962070029\
    9 -52 27025637401198592;151724921199831 -51 27025637401169920;807618914859355 -51 27025637\
    401166336;93676260240621 -51 27025637401165888;-502851315731569 -51 27025637401165832;-136\
    7779598365261 -52 27025637401165825;196001465969553 -50 27025637401165824;683366761887909 \
    -51 27025637399101440;303964422897025 -51 27025637399072768;325781866113135 -51 2702563739\
    9069184;26406522489219 -49 27025637399068736;-12758089061873 -50 27025637399068680;-261664\
    398502653 -50 27025637399068673;535057684233269 -50 27025637399068672;641265929792285 -51 \
    27025637394878464;161439885782409 -51 27025637394874880;-234655126577029 -51 2702563739487\
    4376;-192747847662457 -51 27025637394874369;25005678545671 -47 27025637394874368;525033509\
    962357 -51 27025637390712832;39430399686013 -50 27025637390684160;15044028249399 -50 27025\
    637390680576;-145985775106357 -51 27025637390680128;46467472723139 -50 27025637390680072;-\
    18243114985247 -50 27025637390680065;10819249486725 -49 27025637390680064;36258953885983 -\
    47 27025637388615680;41505254470063 -51 27025637388587008;66048397903495 -51 2702563738858\
    3424;-24575080375875 -50 27025637388582976;50374935325329 -49 27025637388582920;-353053721\
    72009 -49 27025637388582913;376642811654247 -51 27025637388582912;17052522263575 -48 27025\
    637199872000;460974274232697 -51 27025637199843328;23433244211483 -47 27025637199839744;11\
    8010184105351 -51 27025637199839296;-157739821819067 -50 27025637199839240;-79495757730019\
    7 -52 27025637199839233;316216081956749 -50 27025637199839232;1032019934513879 -51 2702563\
    7189386240;99904609229291 -51 27025637189357568;333669086536621 -51 27025637189353984;1128\
    54836616469 -51 27025637189353536;96858610724481 -51 27025637189353480;-136912684012523 -5\
    1 27025637189353473;319485638191549 -51 27025637189353472;986099780567197 -51 270256371872\
    89088;1235627440011 -49 27025637187260416;174714448675849 -51 27025637187256832;-359290941\
    46121 -51 27025637187256384;76444903993481 -49 27025637187256328;-114355202746059 -50 2702\
    5637187256321;292130036134909 -51 27025637187256320;6214353935183 -48 27025637180968960;-2\
    9506518566319 -51 27025637180965376;54750526971817 -51 27025637180964872;7320351596565 -5\
    1 27025637180964865;254895631061779 -51 27025635251585088;-1779270107780999 -51 2702563525\
    1585032;-298329112252463 -51 27025635251585025;-260128114410575 -51 27025635251585024;5924\
    66141050041 -50 27025635247390728;-10674924140553 -51 27025635247390721;3647118040435543 -\
    51 27025635247390720;-167783367492753 -51 27025635243229184;-352177753073913 -51 270256352\
    43196928;132355461293431 -50 27025635243196480;295861246436299 -51 27025635243196417;-6015\
    45587214533 -50 27025635243196416;403518925774933 -51 27025635241099328;6318092094559 -44 \
    27025635241099272;-67178509197613 -51 27025635241099265;-84565615325903 -51 27025635241099\
    264;-8374179808381 -50 27025444331061760;-8661546152695 -50 27025444331061256;-66206198206\
    97 -51 27025444328964608;-4322771388211 -51 27025444328964160;26989110101639 -52 270254443\
    24773888;15562734546285 -51 27025444324770304;12129927095581 -51 27025444324769800;-332612\
    800893 -49 27025444322676736;10837145100017 -51 27025444322672704;-2621591371675 -50 27025\
    444255567872;19504389324841 -51 27025444255564288;9141931617565 -51 27025444255563840;9322\
    533676163 -50 27025444255563784;24288246393161 -51 27025444253467136;12641497946853 -51 27\
    025444188459008;-1964586259653 -48 27025444188455424;209706134025 -49 27025444188454976;-9\
    721301256391 -51 27025444188454920;-1004880856069 -49 27025444186358272;-7265504540573 -5\
    0 27025444186357768;6264532662571 -50 27025444184261120;18163695005 -44 27025444184260616;\
    10328607798951 -50 27025444056338432;2518234366845 -50 27025444056334848;-1833331768545 -5\
    1 27025444056334400;1782757542611 -51 27025444056334344;-317382238765 -50 2702544405424128\
    0;990176392645 -48 27025444054237696;6232057173141 -51 27025444054237248;-15639241095775 -\
    51 27025444052140544;9000483898867 -50 27025444052140096;2659905834527 -51 270254440521400\
    40;8539776016025 -51 27025444050043392;-3524896606945 -49 27025444050042944;-83840835379 -\
    45 27025444050042888;19319460215393 -51 27025444047946240;1523110503727 -50 27025444047945\
    736;1201578328683 -51 27025444045849088;1025262876545 -50 27025444045848640;7710031466805 \
    -51 27025443926315008;8262732452017 -50 27025443926311424;-22388516445343 -51 270254439263\
    10976;-38451051801357 -51 27025443926310920;2198026259227 -49 27025443920023552;-405026151\
    4319 -51 27025443920019968;-9141784176791 -51 27025443920019520;-2973918371543 -50 2702544\
    3920019464;3891401006263 -49 27025443917926400;3598749451085 -51 27025443917922816;3914772\
    970711 -51 27025443917922312;-4830521287733 -50 27025443915829248;6236079861507 -50 270254\
    43915825664;1077630635439 -48 27025443915825160;-22541225282111 -51 27025443911634944;2486\
    897289219 -50 27025443911631360;-21177211940499 -51 27025443911630912"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-2537552882137 -48 2\
    7025443911630856;11475209210779 -51 27025443909534208;-5234966643523 -50 27025443909533704\
    \x3b-9704631189663 -52 27025443907440640;50690813163733 -52 27025443907437056;665802794256\
    3 -51 27025443907436552;30461472675937 -51 27025440237421056;767510611943 -44 270254402374\
    20545;15646159946009 -50 27025440235323904;-32796469152301 -51 27025440235323393;-16266407\
    4333 -47 27025440036098048;5742331010647 -49 27025440036094464;-9498474173167 -50 27025440\
    036093960;-17810280034903 -50 27025440036093953;214241639171 -49 27025440034000896;6262213\
    20565 -51 27025440033997312;-33185499393813 -51 27025440033996864;11964932555079 -51 27025\
    440033996801;-4124681987251 -50 27025440029806592;32612235991517 -52 27025440029803008;-66\
    15522224727 -51 27025440029802504;34126395869149 -52 27025440029802497;16040568008521 -51 \
    27025440027709440;2111675036377 -51 27025440027705408;-150010261629361 -51 270254399668884\
    48;61451199198205 -50 27025439966887937;-1531171556031 -49 27025439960600576;-334448801807\
    1 -49 27025439960596992;2204509092345 -49 27025439960596544;37760567366977 -51 27025439960\
    596488;-2223084342557 -49 27025439960596481;113617422960031 -52 27025439958499840;35183422\
    600013 -51 27025439958499329;-7437051626347 -51 27025439899783168;-97202850146383 -51 2702\
    5439899779584;17581369272929 -51 27025439899779136;13124830598131 -51 27025439899779073;28\
    495860375909 -51 27025439893491712;8575631812765 -51 27025439893488128;-6579540160033 -50 \
    27025439893487680;-6405637768181 -49 27025439893487624;-2628466637925 -51 2702543989348761\
    7;13349433016917 -51 27025439891394560;29525856291341 -49 27025439891390976;-367487212892\
    7 -51 27025439891390472;23515282513447 -50 27025439891390465;2762686166899 -51 27025439889\
    297408;81149800996749 -52 27025439889293824;6410910857443 -51 27025439889293320;1879746860\
    6925 -52 27025439889293313;5573276987367 -51 27025439767662592;52425366643805 -51 27025439\
    767659008;-6705987144961 -50 27025439767658504;192132254832237 -51 27025439767658497"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 1625).take 279) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.rows).drop 89).take 279 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 89
    279 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 12271).take 466) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.rows).drop 495).take 466 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 495 466
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 745
    (certificateNumeral% "119846210330181590907170963298699773236223836917373596262908375165154\
    2923336811030625049707120057388580005682927840125097034181212189474586816413886810274130\
    8547446881522627959623659079379868141719085272827671900721626715630890859700955569053473\
    356710890339563766282388768501102295876211701680315499089864342")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 1625).take 279)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 12271).take 466) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "278422524421 -45 27025439765565440;24\
    08092402943 -51 27025439765561856;-12742323825707 -51 27025439765561408;6617018572917 -50 \
    27025439765561345;1510139519001 -51 27025439761371136;2785138122771 -50 27025439761367552;\
    773704822635 -51 27025439761367104;-2309469648653 -50 27025439761367048;-73856372492645 -5\
    1 27025439761367041;2862871589061 -51 27025439759273984;12667361759983 -50 270254397592704\
    00;1937951799361 -49 27025439759269952;26236213605611 -51 27025439759269889;-998292339584\
    5 -51 27025439757176832;-2991519879127 -48 27025439757173248;8957388360119 -51 27025439757\
    172800;-866323505023 -50 27025439757172744;171219586471527 -51 27025439757172737;-10867852\
    950075 -51 27025439755079680;113888722884561 -51 27025439755076096;-5281075980513 -49 2702\
    5439755075648;7646835825119 -51 27025439755075592;-25124207848873 -50 27025439755075585;40\
    8849526585 -50 27025439752982528;23710375528155 -52 27025439752978944;1276648178359 -49 27\
    025439752978440;95162330371427 -52 27025439752978433;-138628365999 -51 27025439750885376;6\
    793401719809 -51 27025439750881792;769328078417 -51 27025439750881344;22559392325099 -51 2\
    7025439750881281;675889032677 -47 27025439631347712;42067130694243 -51 27025439631344128;-\
    2340359927765 -50 27025439631343680;7222977825567 -50 27025439631343617;3009291716251 -50 \
    27025439625056256;701140829315 -47 27025439625052672;798621015909 -48 27025439625052224;43\
    71966776395 -51 27025439625052168;-2699387594439 -50 27025439625052161;365179253957 -46 27\
    025439622959104;-3110423549211 -51 27025439622955520;23167961707033 -51 27025439622955016;\
    4950411012755 -50 27025439622955009;-10922591879085 -51 27025439620861952;-8143832487987 -\
    50 27025439620858368;3681806436725 -50 27025439620857864;5189941557659 -50 270254396208578\
    57;-27053503936895 -51 27025439616667648;60713317067183 -50 27025439616664064;293971530839\
    7 -51 27025439616663616;-451437021733 -51 27025439616663560;14854373775815 -49 27025439616\
    663553;-16239761667371 -51 27025439612473344;15169962109279 -51 27025439612469760;26628914\
    05875 -50 27025439612469256;40879206193327 -52 27025439612469249;-99470310124849 -51 27025\
    437888610816;-3739935384685 -46 27025437888610305;-29742838551049 -49 27025437886513664;70\
    7384047921 -50 27025437886513153;-27793279843139 -50 27025437882322944;1145558441965 -52 2\
    7025437882319360;32719054107165 -50 27025437882318849;-149735249431527 -52 270254378802257\
    92;861911979845 -49 27025437880222208;-2154948080139 -47 27025437880221697;-19659337987354\
    1 -50 27025437813116928;2643678549781 -52 27025437813113344;-20577977987795 -50 2702543781\
    3112833;986908434277 -49 27025437811016192;105273141294317 -51 27025437746008064;134101952\
    59891 -50 27025437746004480;-26974569954729 -49 27025437746003969;89721813981341 -51 27025\
    437743907328;-2823707239999 -48 27025437743906817;-2080474765141 -50 27025437741810176;-30\
    90729063469 -47 27025437741809665;-95483651967821 -51 27025437613887488;-57284295168857 -5\
    0 27025437613883904;-3740659212139 -46 27025437613883393;-159057344755337 -51 270254376117\
    90336;-198471356163003 -52 27025437611786752;8160429000919 -48 27025437611786241;-58895674\
    7488711 -52 27025437609689600;8966621468697 -51 27025437609689089;75564296815251 -51 27025\
    437607592448;-244783639854651 -51 27025437607591937;-111303955611135 -52 27025437605495296\
    \x3b422052338959 -47 27025437605494785;-60266741793979 -51 27025437603398144;-119894272425\
    57 -49 27025437603397633;-16977470517705 -52 27025427218333696;6255323348363 -51 270254272\
    18300992;-3695290096747 -51 27025427218300936;3870327932005 -48 27025427218300929;-3518934\
    431471 -52 27025427212042240;14079238059227 -52 27025427212009536;11913094486745 -51 27025\
    427212009480;1271311932303 -46 27025427212009473;5704553353209 -52 27025427151224832;-8596\
    275488611 -51 27025427151196160;-5151822537685 -50 27025427151192576;-44032279218539 -52 2\
    7025427151192128;-316576825639 -50 27025427151192072;-15802895189035 -51 27025427151192065\
    \x3b581663715205 -50 27025427149127680;280885522145 -47 27025427149095424;4503938937921 -5\
    2 27025427149094976;2355812957597 -50 27025427144933376;6831755248647 -51 2702542714490470\
    4;191899399341 -48 27025427144901120;-616463573093 -50 27025427144900672;-1132840507255 -4\
    6 27025427144900616;-16758313220567 -51 27025427144900609;340697831075 -49 270254271428362\
    24;-15472332207169 -51 27025427142807552;8104874743827 -51 27025427142803520;1118411620134\
    5 -52 27025427077824512;-12354255029231 -51 27025427077795840;-8093305088147 -51 270254270\
    77792256;24934635465005 -52 27025427077791808;-2671766071325 -51 27025427077791752;-659179\
    4842909 -51 27025427077791745;-3665365754685 -52 27025427075727360;817980882799 -49 270254\
    27075698688;-2422012910119 -51 27025427075695104;-19809123945297 -52 27025427075694656;607\
    2534192953 -51 27025427075694600;20927012715207 -51 27025427075694593;2935646322163 -51 27\
    025427073597952;-37093802463519 -52 27025427010715648;2823111587175 -49 27025427010686976;\
    -7814016392375 -51 27025427010683392;-41810585455913 -51 27025427010682944;-5757499706430\
    1 -51 27025427010682888;-59110419064075 -51 27025427010682881;268864474229 -48 27025427008\
    618496;3738520679045 -51 27025427008589824;-8006754821661 -51 27025427008586240;7397598359\
    2681 -52 27025427008585792;-15426558946381 -50 27025427008585736;1470852230111 -50 2702542\
    7008585729;1723721068367 -51 27025427006521344;-15851054724167 -51 27025427006489088;-4754\
    528266671 -51 27025427006488640;14212238982485 -51 27025427006488584;3919995944325 -51 270\
    25427006488577;6187332470403 -51 27025427004391936;3102585902119 -50 27025427004391488;-15\
    367178540775 -50 27025427004391432;-1337556218375 -51 27025427004391425;-2670573244345 -5\
    2 27025426876497920;10394215911607 -50 27025426876469248;-7667278265707 -50 27025426876465\
    664;34282464026057 -52 27025426876465216;-10970502773669 -49 27025426876465160;29430265363\
    37 -50 27025426876465153;3743226072409 -52 27025426874400768;-2781505780109 -50 2702542687\
    4372096;37143121941 -46 27025426874368512;-19330668524019 -52 27025426874368064;-335732464\
    5807 -52 27025426872303616;9843877089061 -50 27025426872271360;-13875692361757 -51 2702542\
    6872270912;4020607971233 -49 27025426872270856;11546234582255 -51 27025426872270849;592234\
    1864031 -52 27025426870206464;15877789003427 -51 27025426870174208;3842522585509 -51 27025\
    426870173760;-1147231531351 -46 27025426870173704;-3318802129455 -49 27025426870173697;140\
    88171142725 -52 27025426866012160;240040159655 -50 27025426865979904;3282724171811 -52 270\
    25426865979456;-2425126117361 -49 27025426748571648;-26943625619 -43 27025426748542976;224\
    92285042025 -51 27025426748539392;-16929332637921 -50 27025426748538944;840018699323 -49 2\
    7025426748538888;20145326314197 -50 27025426748538881;4467045150747 -50 27025426746474496;\
    1803736477121 -51 27025426746445824;-6455304761741 -51 27025426746442240;-1901793798967 -4\
    9 27025426746441792;-1962771758887 -49 27025426746441736;795081010761 -51 2702542674644172\
    9;-23500500618015 -51 27025426742280192;1144487257053 -50 27025426742251520;2058541615391 \
    -51 27025426742247936;-55258367439713 -52 27025426742247488;-3458805309391 -49 27025426742\
    247432;-9778911259989 -51 27025426742247425;8085248518383 -51 27025426740183040;-132837841\
    85507 -50 27025426740154368;-5948553727979 -51 27025426740150784;46465717575171 -52 270254\
    26740150336;10352914905565 -51 27025426740150280;-17644466042557 -51 27025426740150273;-50\
    18701004003 -51 27025426738085888;-3056939134757 -51 27025426738057216;25240614870783 -51 \
    27025426738053632;39381548334873 -52 27025426738053184;325093190529 -49 27025426738053128;\
    -381917831031 -49 27025426738053121;-14814726762987 -52 27025426735988736;-16469874010733 \
    -51 27025426735960064;18832215979733 -51 27025426735956480;18011692224233 -51 270254267359\
    56032;-26943948341099 -51 27025426735955976;-19113102315999 -50 27025426735955969;-1969116\
    405507 -50 27025426731794432;1118009253979 -51 27025426731765760;2712185323879 -49 2702542\
    6731762176;443756228419 -48 27025426731761728;-3631657398887 -50 27025426731761672;1630277\
    6637689 -51 27025426731761665;-19197739962955 -52 27025426729697280;5263825564839 -50 2702\
    5426729665024;-144635276887 -50 27025426729664576;-20851183928497 -51 27025426729664520;10\
    41703574623 -47 27025426729664513;1440150217285 -51 27025426727600128;747432381887 -51 270\
    25426727571456;-14553862269679 -51 27025426727567872;28321669844961 -52 27025426727567424;\
    -9524650907999 -51 27025426727567368;-2707749455125 -51 27025426727567361;-9695112888687 -\
    51 27025423124692992;28625330448541 -52 27025423124660736;-45100203567843 -51 270254231246\
    60288;21795875662393 -49 27025423124660232;94135925342393 -51 27025423124660225;8704096568\
    8421 -49 27025423124660224;-9528142605639 -49 27025423057584128;-448347154254251 -52 27025\
    423057551872;-27371302956051 -50 27025423057551424;70730725122521 -52 27025423057551368;22\
    930867263113 -51 27025423057551361;-34260756258527 -49 27025423057551360;-11005698190999 -\
    49 27025423055486976;-11902875496473 -51 27025423055454720;-7932772568903 -49 270254230554\
    54272;-6561010842163 -51 27025423055454216;1513317045245 -47 27025423055454209;48976467460\
    893 -51 27025423055454208;-87284450554231 -51 27025422923366400;7585433951721 -49 27025422\
    923334144;3451012857329 -48 27025422923333696;166660083555273 -51 27025422923333640;753699\
    1718295 -51 27025422923333633;333712880207395 -51 27025422923333632;-40273596416447 -51 27\
    025422921269248;-248299849385 -47 27025422921240576;-259492522920561 -52 27025422921236992\
    \x3b-183928629688823 -52 27025422921236544;11481894552333 -50 27025422921236488;-880439072\
    68091 -51 27025422921236481;-246866098438691 -51 27025422921236480;-1090546780441 -51 2702\
    5422917074944;12946138561063 -52 27025422917042688;8483456554595 -52 27025422917042240;317\
    58665060483 -52 27025422917042184;15574601714303 -50 27025422917042177;16400703622929 -52 \
    27025422856257536;96234809742779 -52 27025422856225280;-4735318184465 -51 2702542285622483\
    2;128194194581565 -52 27025422856224776;19029562788513 -50 27025422856224769;-634508227882\
    65 -51 27025422856224768;15148867762757 -49 27025422854160384;-1333147907863 -51 270254228\
    54131712;-18424074563547 -51 27025422854128128;56615498989223 -52 27025422854127680;106650\
    57208207 -50 27025422854127624;5288136263035 -51 27025422854127617;20508514078113 -51 2702\
    5422854127616;1257083775721 -49 27025422849966080;-1342379298673 -51 27025422849937408;510\
    4245591583 -52 27025422849933824;5213150267207 -51 27025422849933376;-14539839646971 -51 2\
    7025422849933320;33229201297209 -51 27025422849933313;330716895297 -52 27025422847868928;-\
    1561012074605 -50 27025422847840256;37153902245 -45 27025422847836224;-9543277690415 -51 2\
    7025422789148672;38496629536457 -49 27025422789116416;5296389301623 -51 27025422789115968;\
    -19531839194755 -52 27025422789115912;-163773076333127 -51 27025422789115905;3027580045817\
    5 -49 27025422789115904;-19820755048991 -51 27025422787051520;41858674313951 -50 270254227\
    87019264;-25987961671687 -51 27025422787018816;-1789479866699 -48 27025422787018760;129477\
    26005575 -48 27025422787018753;-28585611095625 -50 27025422787018752;791755648335 -49 2702\
    5422782857216;2160461615481 -49 27025422782828544;-49369484540897 -52 27025422782824960;94\
    956889032809 -52 27025422782824512;-1692574798403 -48 27025422782824456;-70700445761893 -5\
    1 27025422782824449;270012582531 -52 27025422780760064;-102121580991 -48 27025422780731392\
    \x3b-14329471293219 -50 27025422780727808;-71038548180025 -52 27025422780727360;2762612431\
    2633 -51 27025422780727304;598987875349 -45 27025422780727297;11537710386361 -49 270254227\
    78630656;10699603516839 -52 27025422778630152;24797181943609 -50 27025422778630145;5816638\
    7111065 -49 27025422722039808;298313361950543 -51 27025422722007552;-7618696243265 -52 270\
    25422722007104;91507605862801 -49 27025422722007048;289149959598665 -51 27025422722007041;\
    599097210676575 -51 27025422722007040;-210745078783887 -51 27025422719942656;-289047872895\
    3 -51 27025422719913984;226575440116281 -51 27025422719910400;-16843974252733 -52 27025422\
    719909952;5349673610785 -48 27025422719909896;-17733443765647 -50 27025422719909889;525416\
    3223221 -51 27025422719909888;384214345268281 -52 27025422715748352;265169924067 -49 27025\
    422715719680;-46810953718239 -50 27025422715716096;-2397768840647 -48 27025422715715648;29\
    476813701433 -51 27025422715715592;74458687872623 -51 27025422715715585;264532348811925 -5\
    1 27025422715715584;5908876832605 -51 27025422713651200;-10705883232267 -50 27025422713622\
    528;-38679934077811 -51 27025422713618944;50627640487005 -51 27025422713618496;44044655550\
    773 -50 27025422713618440;-2290789865139 -50 27025422713618433;-16611219793005 -51 2702542\
    2713618432;477739062877 -47 27025422711554048;3259209782857 -49 27025422711525376;38470671\
    195703 -50 27025422711521792;-27819529853537 -50 27025422711521344;30690591369465 -50 2702\
    5422711521288;-22206105827 -40 27025422711521281;-368415204835 -51 27025422711521280;12347\
    34850975 -47 27025422709456896;-2237927957223 -50 27025422709428224;8914287959137 -50 2702\
    5422709424640;-439137816673 -47 27025422709424192;-131474973152565 -51 27025422709424136;2\
    02417920866507 -51 27025422709424129;437814754422793 -51 27025422709424128;-10755980955272\
    3 -52 27025422587822080;-124062578711059 -52 27025422587789824;-60165698522609 -50 2702542\
    2587789376;49625931829725 -51 27025422587789320;10884264296383 -51 27025422587789313;-7326\
    1660234113 -50 27025422587789312;-159916199879739 -52 27025422585724928;7498691123623 -51 \
    27025422585696256;-34569039751893 -49 27025422585692672;-132518529440043 -52 2702542258569\
    2224;2165229402813 -48 27025422585692168;5940620650531 -50 27025422585692161;-227150716518\
    57 -49 27025422585692160;42702134254901 -52 27025422581530624;-714757232971 -51 2702542258\
    1501952;-152207429667951 -52 27025422581498368;-36507654136879 -52 27025422581497920;86296\
    59652029 -52 27025422581497864;9802633472893 -49 27025422581497857;-141223747025691 -51 27\
    025422581497856;3889204890197 -51 27025422579433472;-10886662127803 -51 27025422579404800;\
    216182433907 -48 27025422579401216;-12169089693789 -51 27025422579400768;2627968268989 -5\
    1 27025422579400712;-27210654248505 -51 27025422579400705;5022969042979 -49 27025422579400\
    704;124718624720039 -52 27025422577336320;89902206819 -48 27025422577307648;2435398855794\
    1 -50 27025422577304064;36246924621733 -51 27025422577303616;-1131390188169 -47 2702542257\
    7303560;101075143849335 -51 27025422577303553;31630232858767 -51 27025422577303552;-239446\
    41697889 -48 27025422575239168;-1048787634013 -49 27025422575210496;-48953093706845 -51 27\
    025422575206912;-103543799722407 -51 27025422575206464;-55112251472965 -51 270254225752064\
    08;-28430940920307 -51 27025422575206401;-218812888558249 -51 27025422575206400;-328262979\
    84233 -52 27025422571044864;-2055571184309 -50 27025422571016192;-7910015551527 -51 270254\
    22571012608;-3857205616713 -48 27025422571012160;3852937082207 -50 27025422571012104;28275\
    389145725 -50 27025422571012097;14789612047591 -51 27025422571012096;53883962952005 -52 27\
    025422453604352;-2584928474025 -48 27025422453572096;-15445101895387 -52 27025422453571648\
    \x3b-11479236514435 -49 27025422453571592;-28128952960301 -49 27025422453571585;-272925986\
    07835 -48 27025422453571584;65454621565133 -51 27025422451507200;2465687173953 -51 2702542\
    2451478528;120433051698581 -51 27025422451474944;119289753626529 -52 27025422451474496;-10\
    722048342113 -51 27025422451474440;-4687704321811 -48 27025422451474433;171412012363057 -5\
    1 27025422451474432;-1367382159811 -49 27025422447312896;-5568178549543 -50 27025422447284\
    224;806646397521 -48 27025422447280640;-9408554200965 -52 27025422447280192;-3531957409917\
    7 -52 27025422447280136;836983622605 -51 27025422447280129;2852370973289 -50 2702542244521\
    5744;3923045212589 -50 27025422445187072;-1494743742283 -48 27025422445183488;-3291123822\
    1 -49 27025422445183040;-933761828359 -52 27025422445182984;7055120186045 -49 270254224451\
    82977;-2670135427409 -51 27025422443118592;-6820359193201 -51 27025422443089920;-166684081\
    015 -52 27025422443086336;211453566197 -50 27025422443085888;25475123951597 -52 2702542244\
    3085832;5144992059903 -50 27025422443085825;-111992830087587 -52 27025422441021440;-196119\
    7661639 -51 27025422440992768;4262919175009 -49 27025422440989184;-56247604898331 -52 2702\
    5422440988736;-104134662617299 -51 27025422440988680;-30245899796653 -49 27025422440988673\
    \x3b-133783091956719 -51 27025422440988672;29139426352349 -52 27025422436827136;-497569029\
    5703 -51 27025422436798464;87596082658705 -52 27025422436794880;30302749596749 -52 2702542\
    2436794432;-22420801726667 -50 27025422436794376;266952447277 -49 27025422436794369;118189\
    27754693 -49 27025422436794368;-9158465041607 -52 27025422432632832;8984971226041 -51 2702\
    5422432604160;12532991778807 -52 27025422432600576;-6636372170147 -52 27025422432600128;-4\
    512366075771 -49 27025422432600072;13977908662637 -50 27025422432600065;-118788048665791 -\
    51 27025420775882752;-226534496140053 -51 27025420775850496;-16314754732577 -51 2702542077\
    5850048;-109169954063841 -49 27025420775849992;16963054265199 -51 27025420775849985;-58942\
    1828960531 -51 27025420775849984;-32861496370981 -48 27025420769591296;-47939551425983 -4\
    8 27025420769562624;37259611848339 -50 27025420769558592"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-152150731456391 -50 270254207695\
    58536;-109615310317693 -51 27025420769558529;-148953759231473 -51 27025420769558528;-45418\
    65031143 -46 27025420708773888;66104329376911 -51 27025420708745216;-33265913509197 -51 27\
    025420708741632;28908556307245 -51 27025420708741184;-22613306242645 -48 27025420708741128\
    \x3b14592495259479 -48 27025420708741121;165582609817767 -51 27025420708741120;-6392017078\
    737 -50 27025420706676736;-84552334477219 -51 27025420706644480;-45976554947089 -50 270254\
    20706644032;12038730002243 -51 27025420706643976;14222913077919 -49 27025420706643969;-320\
    75091137929 -51 27025420706643968;-104086178444767 -51 27025420702482432;-298293926415653 \
    -51 27025420702453760;4091559330383 -51 27025420702450176;-78293299201547 -50 270254207024\
    49728;-1836968402891 -48 27025420702449672;-46348148859689 -51 27025420702449665;-12183952\
    326625 -47 27025420702449664;-87006538392581 -51 27025420700385280;403781307403 -47 270254\
    20700356608;-2722667770053 -49 27025420700353024;-17373547921689 -50 27025420700352576;270\
    4414822445 -49 27025420700352520;56506597370283 -51 27025420700352513;27347419635267 -51 2\
    7025420700352512;-32504666302023 -50 27025420635373568;280895683748215 -51 270254206353448\
    96;3699980066685 -51 27025420635341312;33261438167441 -51 27025420635340864;-3421653758661\
    9 -50 27025420635340808;20475904211565 -49 27025420635340801;-192955798648863 -51 27025420\
    635340800;17734212242115 -51 27025420633276416;76497783913459 -50 27025420633247744;-70227\
    9982489 -46 27025420633244160;-220044741207 -49 27025420633243712;-1883141355595 -48 27025\
    420633243656;7274890670455 -51 27025420633243649;23515071328101 -51 27025420633243648;9487\
    311568211 -51 27025420631147008;-169043037248273 -51 27025420568264704;87222647439819 -51 \
    27025420568236032;337802327575997 -52 27025420568232448;-159871103140837 -51 2702542056823\
    2000;277231574992747 -51 27025420568231944"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 1904).take 257) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.rows).drop 368).take 257 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 368 257
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 12737).take 414) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.rows).drop 449).take 414 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 449 414 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 671
    (certificateNumeral% "105746655149485349112526522039247586071593299188694939260143219617872\
    2712024940756754505999022501147131425857808682684670991650511889646302527820854321343350\
    8020920634221071617733424758581413486514307172238869545418480598603739210122523050282727\
    2204057135531272864020039963435098899073732009820804086117978385")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 1904).take 257)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 12737).take 414) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "119359935405921 -50 27025420568231937\
    \x3b-1389173474986691 -50 27025420568231936;-38779337026643 -49 27025420566167552;40378318\
    2380569 -52 27025420566138880;81350541373057 -51 27025420566135296;1208177938159 -47 27025\
    420566134848;165033651699675 -51 27025420566134792;-69193772811485 -51 27025420566134785;-\
    373810428374669 -51 27025420566134784;-139732536271171 -51 27025420564070400;-154130381099\
    87 -50 27025420564038144;1524305783113 -51 27025420564037696;-4539025659431 -47 2702542056\
    4037640;-27432424888369 -51 27025420564037633;-78900599001429 -49 27025420564037632;-31367\
    8913249303 -51 27025420561973248;-184264811685735 -51 27025420561940992;-3055010584265 -4\
    9 27025420561940544;-183299306387777 -51 27025420561940488;-29995318280229 -48 27025420561\
    940481;-6952384833851 -47 27025420561940480;152487768327985 -51 27025420434046976;77753301\
    373937 -50 27025420434018304;40775709763235 -51 27025420434014720;6428290701101 -46 270254\
    20434014272;-114596145675483 -50 27025420434014216;-103006824043475 -51 27025420434014209;\
    148690882641159 -50 27025420434014208;-1138228511085 -44 27025420431949824;18638936276955\
    1 -51 27025420431921152;24861820883739 -50 27025420431917568;-732669812557 -51 27025420431\
    917120;-4057299358851 -51 27025420431917064;-4516182481515 -51 27025420431917057;500285579\
    04321 -49 27025420431917056;-5113891660927 -49 27025420429852672;108007667567967 -51 27025\
    420429820416;10048913774653 -48 27025420429819968;19443655604507 -50 27025420429819912;477\
    9868281853 -50 27025420429819905;44999651505619 -50 27025420429819904;-311520981665755 -5\
    0 27025420427755520;-8345371038327 -49 27025420427723264;-133236663420541 -51 270254204277\
    22816;28197100769091 -51 27025420427722760;-41207676804017 -50 27025420427722753;-23208892\
    1178157 -51 27025420427722752;-213160275200867 -51 27025420423561216;63273358777179 -51 27\
    025420423528960;-36813307479417 -51 27025420423528512;31626664128099 -51 27025420423528456\
    \x3b-93824799427607 -51 27025420423528449;39383349341433 -51 27025420423528448;87698611177\
    3 -51 27025375611584520;11909167168163 -51 27025375605297152;113053513507 -46 270253756052\
    93064;12464998544805 -51 27025375603195968;-28689909354343 -51 27025375468978240;-90657118\
    33601 -50 27025375468978184;31032512334765 -51 27025375464783880;930301364625 -50 27025375\
    206838272;-1023054132721 -51 27025375206834688;455046796901 -49 27025375206834240;71970504\
    11627 -50 27025375206834184;-12689371004155 -50 27025375200546816;24275208537119 -51 27025\
    375200542784;22234688306551 -51 27025375200542728;14451758888471 -51 27025375196352512;-13\
    70553232751 -48 27025375196348928;-2898491771423 -50 27025375196348424;14856934480645 -51 \
    27025375192154176;15105652000541 -51 27025375192154120;-6575686366363 -51 2702537519005747\
    2;-1221429077667 -51 27025375190056968;4262221510001 -51 27025375187963904;6877219820109 -\
    50 27025375187959816;-3486273671161 -52 27025358498856960;50503125861 -44 2702535849882425\
    6;-7772629220249 -50 27025358498824200;-5231462659261 -51 27025358498824193;6960474048447 \
    -51 27025358492565504;-7636822413547 -52 27025358492532800;-8192456761255 -49 270253584925\
    32744;-77884627697663 -51 27025358492532737;7624543051567 -52 27025358431748096;-152750362\
    30097 -51 27025358431715840;3314921876095 -50 27025358431715392;-40562960585249 -51 270253\
    58431715336;-23741180047957 -51 27025358431715329;-1786857041915 -52 27025358429650944;-12\
    46542803737 -51 27025358429618688;-20956864420085 -52 27025358429618240;12037491421029 -5\
    2 27025358425456640;-8534587885123 -51 27025358425427968;2739136406673 -49 270253584254239\
    36;-69738488983659 -51 27025358425423880;4143819860123 -51 27025358425423873;1070893034967\
    3 -52 27025358423359488;4501827350883 -50 27025358423330816;-3339480513561 -49 27025358423\
    326784;-3836475883779 -52 27025358291238912;-2714498073059 -50 27025358291210240;-14762487\
    739823 -50 27025358291206208;-51613779241587 -50 27025358291206152;-118049514526179 -51 27\
    025358291206145;13832464626307 -52 27025358289141760;-8917978074569 -50 27025358289113088;\
    -12424528925235 -51 27025358289109504;-4386275483389 -51 27025358289109056;3826264013759 -\
    50 27025358289109000;-43867160203959 -51 27025358289108993;-2840535790447 -51 270253582849\
    15200;15298735481493 -51 27025358284914752;-42834264382325 -50 27025358284914696;-41981391\
    39501 -51 27025358284914689;-1476918490651 -49 27025358157021184;-669092872759 -51 2702535\
    8156992512;22249735603975 -52 27025358156988480;-74784203178333 -51 27025358156988424;-172\
    71322693851 -51 27025358156988417;-6899168852853 -51 27025358154924032;4998107846935 -50 2\
    7025358154895360;5884219396959 -49 27025358154891776;-20070361596025 -51 27025358154891328\
    \x3b4272623502265 -51 27025358150729728;895863958453 -48 27025358150697472;-2034479720405 \
    -49 27025358150697024;35881138393495 -51 27025358150696968;-29448128909373 -51 27025358150\
    696961;-11114456891163 -52 27025358146535424;117916075403 -44 27025358146503168;3379476401\
    941 -52 27025358146502720;-15974608460709 -51 27025358029094912;-227814916105 -51 27025358\
    029062656;-14830578018783 -51 27025358029062208;-5581018160707 -47 27025358029062152;46886\
    993413209 -51 27025358029062145;-20388732564037 -52 27025358026997760;-5866399956147 -50 2\
    7025358026969088;-4263764126847 -51 27025358026965504;24570046333033 -52 27025358026965056\
    \x3b-79632831862583 -51 27025358026965000;-3580809408951 -48 27025358026964993;-3453396350\
    35 -49 27025358022803456;-2127989450797 -50 27025358022774784;10385197097117 -51 270253580\
    22770752;-118950689632193 -51 27025358022770696;-227920594351 -50 27025358022770689;451348\
    0513993 -51 27025358020706304;-8827725380755 -51 27025358020677632;-11652273791135 -52 270\
    25358020673600;-8296776481301 -48 27025358020673544;5899711043109 -51 27025358020673537;15\
    46451480615 -51 27025358016512000;-33796306637081 -51 27025358016483328;-73584066311 -47 2\
    7025358016479744;-45784597093771 -52 27025358016479296;-17105875690479 -48 270253580164792\
    40;-15164675417387 -49 27025358016479233;551337800661 -49 27025358012317696;2114707306972\
    9 -51 27025358012289024;-49473225389 -45 27025358012285440;-18368542844543 -51 27025358012\
    284992;-15693097360733 -48 27025358012284936;5570132588163 -51 27025358012284929;-74179119\
    1643 -51 27025358010220544;-6448069286983 -51 27025358010188288;-3040074374013 -51 2702535\
    8010187840;-79894102260439 -51 27025358010187784;-12473777148131 -51 27025358010187777;-12\
    5984396647 -52 27025358008123392;-4164159798635 -50 27025358008094720;36743502513917 -52 2\
    7025358008090688;-26380083865571 -50 27025358008090632;-28102884400379 -51 270253580080906\
    25;-20601189306895 -50 27025354405216256;-28653628335649 -51 27025354405183552;29733406439\
    6303 -51 27025354405183496;129086650700865 -51 27025354405183489;579947527902145 -51 27025\
    354405183488;123501836906521 -52 27025354203889664;-46847901386517 -50 27025354203860992;1\
    6656373910043 -48 27025354203857408;23998125572531 -52 27025354203856960;-37000128064511 -\
    49 27025354203856904;37484136468449 -48 27025354203856897;-526154827426121 -51 27025354203\
    856896;-38778400626109 -51 27025354201792512;6170398770181 -49 27025354201759808;301532554\
    42607 -50 27025354201759752;-2301836133843 -50 27025354201759745;23838201259883 -51 270253\
    54201759744;-80965012066271 -52 27025354197598208;32196140359903 -50 27025354197569536;-15\
    459696917979 -50 27025354197565952;5535970525113 -52 27025354197565504;227613142213631 -5\
    1 27025354197565448;-11172767550573 -51 27025354197565441;26880235402079 -48 2702535419756\
    5440;91574012130463 -52 27025354136780800;-22710369641593 -51 27025354136748096;-694582068\
    15535 -51 27025354136748040;-123803046991531 -51 27025354136748033;-118240114884895 -50 27\
    025354136748032;138712122840631 -52 27025354130489344;-56906478883477 -52 2702535413046067\
    2;-19856469876899 -51 27025354130457088;23300278625603 -52 27025354130456640;1633089599602\
    17 -51 27025354130456584;-59262340325691 -51 27025354130456577;70859468409273 -50 27025354\
    130456576;-3479325322221 -52 27025354128392192;-8989538717251 -50 27025354128359488;178217\
    035800807 -50 27025354002563072;-68039343383947 -51 27025354002530368;515522504082037 -51 \
    27025354002530312;518034091189943 -51 27025354002530305;846931365296031 -51 27025354002530\
    304;-149459719607571 -50 27025353996271616;-177744753620423 -52 27025353996242944;48230280\
    591613 -50 27025353996239360;-134794599816005 -52 27025353996238912;-17238103530749 -50 27\
    025353996238856;34001765011803 -51 27025353996238849;93887012205901 -49 27025353996238848;\
    220713844054515 -52 27025353994174464;36176750967851 -52 27025353994141760;36273410791491 \
    -49 27025353994141704;-122430689850713 -51 27025353994141697;-35306393874565 -49 270253539\
    94141696;-44215773281361 -50 27025353989980160;-15452263995007 -51 27025353989947456;-8325\
    1249778369 -51 27025353989947400;138752066253493 -51 27025353989947393;348185270672879 -5\
    1 27025353989947392;-147451741762945 -52 27025353734127616;-86253995666651 -51 27025353734\
    098944;-76945265912177 -51 27025353734095360;-24448980035751 -50 27025353734094912;-179984\
    3794295 -50 27025353734094856;30805907635801 -51 27025353734094849;-34832140089991 -47 270\
    25353734094848;-97435330827045 -50 27025353732030464;-102168275451657 -52 2702535373200179\
    2;-2006635792863 -47 27025353731998208;-73435980828695 -51 27025353731997760;2525440578298\
    3 -50 27025353731997704;10380449525187 -50 27025353731997697;-147885542181813 -50 27025353\
    731997696;-142397797465387 -50 27025353727836160;11873321402223 -52 27025353727807488;-159\
    24331487047 -51 27025353727803904;1472851424119 -52 27025353727803456;242144336564559 -51 \
    27025353727803400;-26223123971181 -50 27025353727803393;86216180862865 -50 270253537278033\
    92;346877071938501 -52 27025353725739008;-1298731608249 -47 27025353725710336;475646015061\
    9 -51 27025353725706752;-20923288093983 -52 27025353725706304;39015859143061 -51 270253537\
    25706248;-120520870477349 -51 27025353725706241;50288256256855 -49 27025353725706240;-6865\
    00070337673 -52 27025353721544704;-58500150925175 -50 27025353721516032;-46156773248157 -4\
    9 27025353721512448;-18913513834659 -52 27025353721512000;-18878549715049 -49 270253537215\
    11944;-35326025879329 -51 27025353721511937;-20156515482389 -47 27025353721511936;15480744\
    629143 -50 27025353717350400;-69428290012991 -51 27025353717317696;-25426062811297 -49 270\
    25353717317640;-6656259218437 -49 27025353717317633;-64984392757939 -50 27025353717317632;\
    -8455094989875 -48 27025353713156096;16221006992217 -51 27025353713127424;139702173999 -5\
    1 27025353713123840;-5466730799017 -51 27025353713123392;30449741600375 -50 27025353713123\
    336;-41230633402671 -50 27025353713123329;13354033675777 -49 27025353713123328;-3844944561\
    43 -51 27023795262849088;-8380156449829 -51 27023794860195904;-14691932801867 -52 27023794\
    858098752;-421939142291 -51 27023794856001600;-335158294261 -47 27023794849710144;-5275770\
    17755 -48 27023794847612992;-2463347410107 -50 27023794725978624;-15290567333307 -52 27023\
    794725978176;-18185214194831 -52 27023794721784320;15547074069639 -51 27023794721783872;-1\
    528883526431 -51 27023794719686720;-2917352685199 -52 27023794717590016;-15401392070391 -5\
    2 27023794717589568;1580270780651 -50 27023794713395712;-2631375186599 -51 270237947133952\
    64;9530613548513 -51 27023794711298112;-11422939408283 -52 27023794709201408;-269368579616\
    7 -50 27023794709200960;-1041490401877 -50 27023794658869312;-8077006974309 -52 2702379464\
    6286400;1758418570895 -51 27023794642092544;-4246719667323 -52 27023794642092096;901581687\
    2839 -51 27023793115365440;14350656174035 -51 27023792712712256;-3421111342105 -52 2702379\
    2710615104;-2966814643537 -51 27023792708517952;1169696824431 -52 27023792702226496;119254\
    3635825 -52 27023792700129344;-2381784462855 -50 27023792578494976;-15401086618507 -52 270\
    23792578494528;-2322293203081 -52 27023792574300672;5928002360171 -52 27023792574300224;-1\
    1698461817373 -52 27023792572203072;-15145883602933 -52 27023792570106368;-1068750531795 -\
    50 27023792570105920;3776337957111 -52 27023792565912064;9194004142297 -52 270237925659116\
    16;337918366585 -48 27023792563814464;-129969756569 -46 27023792561717760;10010412032743 -\
    52 27023792561717312;-7006187533513 -52 27023657823896064;126593544282575 -52 270236578238\
    95616;-1259656310841 -46 27023657823895553;-696322647201 -51 27023657689681920;-2796156561\
    131 -51 27023657689678336;20427703176399 -51 27023657689677888;137047163561061 -52 2702365\
    7689677832;-30290165479591 -52 27023657689677825;-5490208965591 -52 27023657687584768;-318\
    38304183129 -51 27023657687580736;-227074610139665 -52 27023657687580673;-657805921535 -5\
    1 27023657685487616;-12393309950209 -50 27023657685483584;-288248152861907 -52 27023657685\
    483528;387489072547 -49 27023657555460608;-18849165999305 -51 27023657555460160;3922199867\
    6429 -50 27023657555460097;623769924457 -50 27023657551269888;-24957432856745 -51 27023657\
    551265856;162577155571321 -52 27023657551265800;-20530279097381 -51 27023657551265793;-993\
    944239183 -48 27023657547071552;21862951579035 -51 27023657547071489;-1471365064889 -48 27\
    023657421246464;-4067903792311 -52 27023657421242880;15093680147795 -52 27023657421242432;\
    -13935383915135 -51 27023657421242376;-1016146226231 -50 27023657421242369;25573241135899 \
    -52 27023657419149312;-6943718818407 -51 27023657419145728;6004896655157 -52 2702365741914\
    5280;-4843164602429 -51 27023657419145224;-305812192487 -49 27023657419145217;-1236541670\
    3 -48 27023657417052160;-476475864445 -51 27023657417048576;-55987372294661 -52 2702365741\
    7048128;-446118484079 -45 27023657417048072;1312396324101 -51 27023657412857856;-772111222\
    937 -51 27023657412854272;84830196572573 -52 27023657412853824;40823205263065 -51 27023657\
    412853768;-11251907966261 -52 27023657412853761;5908217359303 -52 27023657410760704;-69608\
    23747757 -52 27023657410757120;-3581520553261 -50 27023657410756672;-2645001518731 -51 270\
    23657410756609;-51023358423 -48 27023657408663552;-4346709135297 -52 27023657408659968;294\
    1608207077 -51 27023657408659520;1381956370211 -49 27023657408659464;-349420314455 -52 270\
    23657354137600;-14854573818969 -52 27023657354134016;37022592316279 -52 27023657354133568;\
    -47797688087823 -52 27023657354133505;-11688815130765 -52 27023657349943296;-873762462931\
    1 -51 27023657349939712;5508247354611 -50 27023657349939264;13698567002267 -52 27023657349\
    939208;10151204158907 -52 27023657349939201;-16799694489803 -52 27023657345748992;32325448\
    70119 -49 27023657345745408;43611604660117 -52 27023657345744960;-5823048989603 -50 270236\
    57345744897;-10120221424399 -52 27023657341554688;-1852717828811 -48 27023657341551104;-27\
    587236561861 -52 27023657341550656;-6651430729679 -52 27023657341550600;217943854307 -50 2\
    7023657341550593;14368030172037 -52 27023657339457536;-12231726475115 -52 2702365733945395\
    2;10571741457997 -51 27023657339453504;1960928044463 -51 27023657339453441;-946863854145 -\
    50 27023657287025152;-5723939842189 -52 27023657287024704;-205170065535 -51 27023657287024\
    641;796960018007 -52 27023657282834432;-7508939077277 -51 27023657282830848;-1519216692587\
    9 -52 27023657282830400;-104841152632261 -52 27023657282830344;-90563588536273 -52 2702365\
    7282830337;-2658929346617 -51 27023657278636544;74650374781769 -52 27023657278636096;19684\
    571767463 -50 27023657278636033;2882963663595 -51 27023657274445824;-5047611503697 -52 270\
    23657274442240;4579062044853 -52 27023657274441792;10338131161269 -52 27023657274441736;15\
    92376375491 -52 27023657274441729;6220738911905 -52 27023657272348672;4944017066319 -52 27\
    023657272345088;8361067639345 -52 27023657272344640;-3773648219923 -51 27023657272344577;-\
    10221941621605 -52 27023657270247936;-17761493191567 -52 27023657270247488;747413466633 -5\
    2 27023657219919872;7705448349429 -52 27023657219916288;24008763563643 -51 270236572199158\
    40;-25844062013499 -50 27023657219915777;-10651040676917 -52 27023657215725568;-3285174296\
    71 -49 27023657215721536;23123595756041 -52 27023657215721480;28052981852929 -52 270236572\
    15721473;-1093253718229 -50 27023657211531264;-8901740132453 -51 27023657211527232;-138957\
    68917577 -52 27023657211527169;-7623110769829 -52 27023657207336960;-1238219651269 -51 270\
    23657207333376;16857380470143 -52 27023657207332928;2641692922489 -50 27023657207332872;21\
    6068568757 -50 27023657207332865;148224858189 -49 27023657205239808;-4375072587953 -51 270\
    23657205236224;-3597726880257 -51 27023657205235776;-16877731100067 -52 27023657205235713;\
    30367849857 -48 27023657203142656;-5487011367553 -51 27023657203139072;492205011151 -49 27\
    023657203138624;3976043496279 -52 27023657203138561;-1658880948699 -52 27023657201045504;3\
    0858598173 -46 27023657201041409;-4418482657301 -52 27023655676412416;-26722606801597 -51 \
    27023655676411968;-40532221871449 -51 27023655676411905;-122391138324695 -51 2702365554219\
    8272;-7755212917033 -52 27023655542194688;-66370878678501 -51 27023655542194240;4598950551\
    3447 -49 27023655542194184;24723912474201 -50 27023655542194177;34394671840181 -49 2702365\
    5540101120;-2954467817761 -51 27023655540097088;-16337169068301 -49 27023655540097025;4960\
    8246658007 -49 27023655538003968;7367344745097 -48 27023655537999936;-102848995248469 -51 \
    27023655537999880;2903049422225 -50 27023655407976960;-12115547363509 -48 2702365540797651\
    2;432096869173 -45 27023655407976449;-1247287465115 -51 27023655403786240"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-855460462969 -4\
    9 27023655403782208;-9545456948957 -50 27023655403782152;-559231178409 -51 270236554037821\
    45;-5389190399171 -51 27023655399587904;-70102493683969 -51 27023655399587841;-27489828405\
    199 -50 27023655273762816;-10383505818331 -52 27023655273759232;-31039923109825 -52 270236\
    55273758784;-981450704507 -47 27023655273758728;246254371874699 -51 27023655271665664;1646\
    201307993 -51 27023655271662080;91672070280817 -51 27023655271661632;26868649407427 -50 27\
    023655271661576;291204669644755 -51 27023655269568512;-1795570721721 -51 27023655269564928\
    \x3b-232945126903153 -52 27023655269564480;16518688243897 -51 27023655269564424;-129329971\
    15847 -49 27023655265374208;2768377048019 -50 27023655265370624;-1611245222531 -50 2702365\
    5265370176;-42574290405075 -51 27023655265370120;51129596803311 -51 27023655263277056;-582\
    2204488927 -50 27023655263273472;12234711328265 -49 27023655263273024;9843524700533 -48 27\
    023655261179904;-43270302889 -46 27023655261176320;3524440376907 -48 27023655261175872;253\
    06573868057 -51 27023655206653952;-9575646188257 -52 27023655206650368;5208881665029 -52 2\
    7023655206649920;-29348776988665 -50 27023655206649857;-66922952039885 -50 270236552024596\
    48;-17159213667387 -52 27023655202456064;21218855409901 -50 27023655202455616;349553783322\
    39 -51 27023655202455560;8952539509743 -49 27023655202455553;34203881171 -45 2702365519826\
    5344;5349127544133 -51 27023655198261760;5187896751329 -48 27023655198261312;3095774762333\
    3 -51 27023655198261249;-65760499256101 -51 27023655194071040;-16488941666057 -52 27023655\
    194067456;1290638000005 -52 27023655194067008;59102276868875 -51 27023655191973888;4071771\
    85233 -49 27023655191970304;28482700086341 -52 27023655191969856;7142017117511 -51 2702365\
    5139541504;-48443923352607 -51 27023655139541056;6747594552089 -49 27023655139540993;14700\
    0862902623 -50 27023655135350784;-4066882345675 -51 27023655135347200;33883653195247 -51 2\
    7023655135346752"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 2161).take 224) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.rows).drop 113).take 224 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 113 224
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 13151).take 429) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.rows).drop 351).take 429 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 351 429 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 653
    (certificateNumeral% "101540314578652885291114058687958929265784375380707194778684066288536\
    2953080512996536987712351881393245008796408991373852538837903677450613887882889557208045\
    7564388771848837259403259704274082934363255718495106686250185929271846543743136371200407\
    3255039959718912255122856819249565715569940127732757123876628134")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 2161).take 224)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 13151).take 429) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-46258967540409 -51 27023655135346696\
    \x3b-28926627089301 -51 27023655135346689;-11757189319935 -52 27023655131152896;1958824313\
    1463 -52 27023655131152448;-38589747783383 -51 27023655131152385;99003632700431 -50 270236\
    55126962176;-9356401137997 -52 27023655126958592;67711296607 -43 27023655126958144;-308465\
    07800385 -50 27023655124865024;8560064727461 -51 27023655124861440;8433870756903 -50 27023\
    655124860992;-17893284577647 -52 27023655122764288;-3683587760103 -51 27023655122763840;-1\
    5084870187189 -51 27023653528928320;-14032657808205 -50 27023653528928257;-4533714643009 -\
    51 27023653126307840;-3799449972411 -52 27023653126279168;-12930243686555 -50 270236531262\
    75584;-2308721231919 -50 27023653126275136;163552136913073 -52 27023653126275080;978700479\
    075 -46 27023653126275073;-1555153827763 -51 27023653124182016;11679701342761 -51 27023653\
    124177984;65024121778401 -52 27023653124177921;-11699703142861 -52 27023653122084864;-1759\
    2027356519 -51 27023653122080832;86968078622417 -52 27023653122080776;3293314894409 -51 27\
    023653115822080;179310463795 -47 27023653115793408;-5519124119283 -49 27023653115789824;-1\
    46486084004865 -52 27023653115789313;-282478692045 -49 27023653113724928;-1633641215123 -5\
    2 27023653113696256;7688829807837 -51 27023653113692672;-1888855767367 -47 270236531136921\
    68;24327598397 -52 27023653059170304;-87147902945767 -51 27023653059166720;5570399968123 -\
    49 27023653059166272;163480281456391 -52 27023653059166209;618931166051 -52 27023653055004\
    672;-4130506487405 -50 27023653054976000;10948802060761 -51 27023653054972416;301166822187\
    71 -51 27023653054971968;24612550482839 -52 27023653054971912;4158685103891 -51 2702365305\
    4971905;16366680810725 -52 27023653050781696;23895023843791 -51 27023653050777664;-7657240\
    171327 -52 27023653050777601;-2834036924609 -50 27023653046616064;-1977352134605 -49 27023\
    653046587392;-6584738861765 -51 27023653046583808;154885937067305 -52 27023653046583304;77\
    449152473663 -51 27023653046583297;608260439719 -49 27023653044490240;-376624992877 -49 27\
    023653044486656;-153568436153117 -52 27023653044486145;3779814409093 -52 27023652924952576\
    \x3b-15775736805769 -51 27023652924948544;-10784039933515 -52 27023652924948481;3101293388\
    861 -52 27023652912398336;4921623220981 -49 27023652912369664;-21633142150991 -51 27023652\
    912366080;138429072766251 -52 27023652912365576;1578411777485 -46 27023652912365569;-82565\
    2349115 -51 27023652910301184;1944404165119 -51 27023652910272512;-12609635722713 -51 2702\
    3652910268928;-6696188884653 -50 27023652910268417;7748243881851 -51 27023652906078208;-11\
    34539921231 -52 27023652906074113;381675418211707 -52 27023651381448704;218383380897933 -5\
    0 27023651381444672;-53631266403259 -50 27023651381444609;-36137179995789 -48 270236509788\
    24192;-514932859891479 -50 27023650978795520;120824137067157 -50 27023650978791936;-428286\
    61491649 -51 27023650978791488;-426711041982061 -51 27023650978791432;12333770197197 -47 2\
    7023650978791425;51878543100289 -47 27023650976698368;11354138751173 -48 27023650976694336\
    \x3b63761680702741 -50 27023650976694273;-1049899557789993 -51 27023650974601216;-25657579\
    0470829 -51 27023650974597184;-160915651438155 -50 27023650974597128;853906437146043 -51 2\
    7023650968338432;839850487862667 -52 27023650968309760;9825070086281 -48 27023650968306176\
    \x3b-28365981675837 -51 27023650968305728;-13303697496149 -51 27023650968305665;-442959479\
    918175 -51 27023650966241280;-213484934653347 -50 27023650966212608;41601654567767 -50 270\
    23650966209024;-20056646726079 -48 27023650966208576;-312914559599333 -51 2702365096620852\
    0;109541166286315 -49 27023650911715328;-79029746176851 -51 27023650911686656;509574421048\
    575 -51 27023650911683072;65323295565589 -49 27023650911682624;-244392180118835 -50 270236\
    50911682561;-18074275620959 -45 27023650907521024;-36143465916377 -48 27023650907492352;26\
    992115405793 -51 27023650907488768;-135620026952947 -51 27023650907488320;-42492998063894\
    1 -51 27023650907488264;38680942827911 -50 27023650907488257;311696008637523 -51 270236509\
    03298048;124468378349731 -51 27023650903294016;-239177339404927 -51 27023650903293953;-717\
    606494812849 -51 27023650899132416;-106613173588541 -49 27023650899103744;-85285461353001 \
    -51 27023650899100160;-476665824365347 -51 27023650899099712;-30793256163813 -48 270236508\
    99099656;916610815137 -47 27023650899099649;876883131278893 -52 27023650897035264;75969454\
    9141491 -52 27023650897006592;106576936966089 -50 27023650897003008;-245161853825493 -51 2\
    7023650897002560;17678847742837 -51 27023650897002497;46133731011119 -52 27023649233965056\
    \x3b4477942288679 -50 27023649233961024;4471386812935 -49 27023649233960961;495847506931 -\
    51 27023648831340544;-4022132052727 -49 27023648831311872;-98764753852407 -50 270236488313\
    07840;9915920243789 -51 27023648831307784;-68998674966185 -51 27023648831307777;-423824447\
    7123 -51 27023648829214720;-68098544204929 -50 27023648829210688;4537600904571 -49 2702364\
    8829210625;11131131897625 -50 27023648827113536;69544703469697 -51 27023648827113480;22960\
    37490959 -48 27023648820854784;21020090088255 -51 27023648820826112;-33495098351595 -50 27\
    023648820822080;-60767276284123 -50 27023648820822017;-4966656369699 -51 27023648818724928\
    \x3b-160313767659757 -51 27023648818724872;1404349749941 -49 27023648697122816;26998199207\
    99 -51 27023648697094144;-94232755298639 -51 27023648697090112;35355276731431 -50 27023648\
    697090049;-668061801693 -50 27023648692928512;-8955560819269 -51 27023648692899840;-138344\
    4983359 -46 27023648692895808;17065774169891 -51 27023648692895752;-58240195905671 -51 270\
    23648692895745;-1475328503147 -50 27023648688705536;35440753384139 -51 27023648688701504;3\
    6603171868415 -50 27023648688701441;-16595355521095 -51 27023648684539904;2821067541221 -5\
    1 27023648684511232;-3076586949587 -48 27023648684507200;103237084973821 -51 2702364868450\
    7144;6498705032891 -49 27023648684507137;38762986265183 -52 27023648680345600;27989449447\
    5 -45 27023648680316928;-4679416093133 -49 27023648680312896;5246948786429 -50 27023648680\
    312833;17503969791153 -51 27023648629985280;18282835882601 -51 27023648629981248;-22262404\
    155935 -51 27023648629981185;-408116213027 -48 27023648617431040;-11735778344877 -51 27023\
    648617402368;29805697512653 -51 27023648617398336;18319186410373 -50 27023648617398280;114\
    21597134475 -49 27023648617398273;-1943918569687 -51 27023648613236736;-9359733502773 -51 \
    27023648613208064;-8771202722237 -50 27023648613204032;-12816930828587 -51 270236486132039\
    69;34349887169299 -52 27023648611110912;-25753471523139 -49 27023647086477376;937302896166\
    7 -47 27023647086477313;-16395112255927 -47 27023646683824192;556848832871341 -51 27023646\
    683824136;4703279551439 -46 27023646683824129;-45093499802961 -49 27023646681727040;-76605\
    168112657 -51 27023646681726977;39581806988295 -51 27023646679629888;-2072905989405 -49 27\
    023646679629832;94503069931839 -51 27023646673338432;-57965353159453 -50 27023646673338369\
    \x3b-11673395023347 -50 27023646671241280;-28761243916307 -50 27023646671241224;-168426362\
    947713 -50 27023646549606464;135446734693971 -50 27023646549606401;-240265823040483 -51 27\
    023646545412160;-6287563833205 -51 27023646545412104;-32711641326481 -49 27023646545412097\
    \x3b4568137954667 -50 27023646541217856;76795739491421 -51 27023646541217793;-745346606546\
    03 -51 27023646537023552;2817003332179 -51 27023646537023496;-6700957222605 -48 2702364653\
    7023489;-45873578257171 -50 27023646532829248;15164134151567 -50 27023646532829185;2057430\
    281731 -52 27023589104418880;6532833865801 -51 27023588970205184;38838057751 -52 270235889\
    70201152;-2292056836697 -50 27023588970201096;-29495610551623 -52 27023588970201089;757041\
    228795 -50 27023588968108032;169371433751 -45 27023588968103937;8064836380579 -51 27023588\
    966010880;15876204744435 -52 27023588966006792;-8846592674487 -52 27023588701769728;105290\
    1383959 -48 27023588701765696;-22737102400677 -52 27023588701765640;-3340561013707 -52 270\
    23588701765633;2134351776569 -52 27023588699672576;-2164409290217 -51 27023588699668544;51\
    81091999543 -52 27023588699668488;-32725902755 -51 27023588699668481;399097228599 -47 2702\
    3588697575424;12026143892109 -52 27023588697571392;5651790544663 -52 27023588697571336;-60\
    53658281223 -51 27023588691283968;-2764790037431 -52 27023588691279936;-6843129001325 -52 \
    27023588691279873;-2756642279507 -50 27023588689186816;-2057481331071 -52 2702358868918278\
    4;-6243044071451 -52 27023588689182728;2540898146921 -51 27023588567552000;4063929693335 -\
    50 27023588567548416;10202789734683 -52 27023588567547968;236236100079 -52 270235885675479\
    05;-29612669405343 -52 27023588563357696;-4004628790365 -52 27023588563354112;-31509857716\
    37 -51 27023588563353664;-5810230888265 -52 27023588563353608;4303058501187 -52 2702358856\
    3353601;53319261581965 -52 27023588554969088;-2697290543055 -51 27023588554965504;-2997834\
    526979 -51 27023588554965056;14792293997599 -52 27023588554965000;9764734364373 -51 270235\
    88554964993;-11278026684209 -52 27023588552871936;-8205185644769 -52 27023588552867904;-61\
    47734605797 -50 27023588552867841;-5704950533997 -51 27023588550774784;-330963326275 -49 2\
    7023588550771200;-15414820070003 -51 27023588550770752;-6394078159669 -50 2702358855077068\
    9;205447054839 -48 27023588500443136;5908397080765 -52 27023588500439104;-7814508829055 -5\
    2 27023588500439041;1453149655945 -49 27023588496248832;13653919003343 -52 270235884962447\
    44;-12560075503371 -51 27023588496244737;-2251279320961 -52 27023588487860224;393204419667\
    9 -49 27023588487856192;-34975992475601 -52 27023588487856136;-3571291769519 -51 270235884\
    87856129;-2960255859065 -52 27023588483665920;-4095565002395 -51 27023588483662336;3353376\
    301029 -51 27023588483661888;-309204941037 -47 27023588483661825;-28466035528229 -52 27023\
    588481568768;-514090632005 -50 27023588481564673;9875958555267 -51 27023586956935232;20340\
    7533398517 -51 27023586822721536;93555243202149 -52 27023586822717504;-91545868296393 -50 \
    27023586820624384;-380637656085 -49 27023586820620352;-198679172285189 -51 270235868185272\
    32;-6987208110651 -50 27023586818523200;113203638701327 -51 27023586554286080;-10901644297\
    861 -50 27023586554282048;-278817221806391 -51 27023586552188928;-39723389431817 -52 27023\
    586552184896;-322579364925419 -51 27023586550091776;18633745845963 -49 27023586550087744;-\
    134503854558865 -51 27023586543800320;531023940711 -46 27023586543796288;-95659487191749 -\
    51 27023586541703168;-690979180183 -45 27023586541699136;-59461182097469 -51 2702358642006\
    8352;-454758932605 -48 27023586420064768;3779738297317 -49 27023586420064320;-313118930256\
    49 -51 27023586415874048;18008007750491 -52 27023586415870464;-1619156864837 -48 270235864\
    15870016;-55729550679313 -51 27023586407485440;-25203893269469 -51 27023586407481856;-3459\
    148471177 -50 27023586407481408;-66115022640825 -50 27023586405388288;21370087145855 -51 2\
    7023586405384256;22070719333937 -50 27023586403291136;27924901879097 -51 27023586403287552\
    \x3b-20911406715765 -51 27023586403287104;46316671994075 -52 27023580514488320;45416035897\
    4199 -52 27023580514484288;28266735642981 -51 27023580514484225;-38014607577769 -52 270235\
    80380270592;-2740261607877 -49 27023580380266560;-29802101401495 -51 27023580380266504;-13\
    966602371657 -51 27023580380266497;115370697083373 -52 27023580378173440;51934772341675 -5\
    2 27023580378169408;10473869535457 -50 27023580378169345;6023247221023 -51 270235803760762\
    88;5127137048213 -50 27023580376072200;-13837846528217 -52 27023580111835136;459805085273\
    5 -46 27023580111831104;-996147601055 -51 27023580111831048;-13549741055821 -51 2702358011\
    1831041;53264003393111 -51 27023580109737984;27466563528011 -51 27023580109733952;-1819739\
    468351 -51 27023580109733896;71065148501075 -51 27023580109733889;-8382288628693 -51 27023\
    580107640832;12801831368885 -51 27023580107636800;24966501796385 -50 27023580107636744;439\
    71738925353 -52 27023580101349376;55860623554807 -52 27023580101345344;-26373394161181 -4\
    9 27023580101345281;-665979113583 -51 27023580099252224;5340152732399 -51 2702358009924819\
    2;-3985251889559 -47 27023580099248136;1732596866285 -50 27023579977617408;79808128014891 \
    -51 27023579977613376;-91879830369277 -52 27023579977613313;4370242516823 -51 270235799734\
    23104;-371412107173 -46 27023579973419072;-1235521179685 -47 27023579973419016;-1115702554\
    881 -51 27023579973419009;7564321911963 -50 27023579965034496;16157337956163 -49 270235799\
    65030464;58266465278511 -50 27023579965030408;-3265567094941 -51 27023579965030401;5654459\
    8719149 -52 27023579960840192;167005524428303 -52 27023579960836160;17053175811403 -49 270\
    23579960836097;169975348577 -46 27023579910508544;3082326701189 -48 27023579910504512;-409\
    16369879775 -51 27023579910504449;10174326090341 -50 27023579906314240;-15192786014563 -5\
    1 27023579906310208;-53162775735 -49 27023579906310152;-8226069213473 -51 2702357990631014\
    5;-27138473334641 -51 27023579897925632;34659369166769 -50 27023579897921600;1654560009844\
    7 -51 27023579897921544;78141920564337 -51 27023579897921537;14082529050487 -50 2702357989\
    3731328;5195055900899 -49 27023579893727296;-2758359175403 -47 27023579893727233;147816871\
    247847 -52 27023579891634176;10349007018575 -49 27023579891630144;-1796891309727 -51 27023\
    579891630081;61652621134047 -50 27023578367033344;-7830797128407 -46 27023578367004672;-47\
    8533804732649 -51 27023578367001088;-36667628719985 -48 27023578367000640;-16082330674553 \
    -49 27023578367000577;-1000888899774861 -51 27023578367000576;248471311010017 -51 27023578\
    232815616;-358627847166505 -51 27023578232786944;30063596459297 -51 27023578232783360;-134\
    05499796147 -50 27023578232782912;-105027370824767 -50 27023578232782856;16399710857481 -5\
    0 27023578232782849;-359954431289101 -49 27023578232782848;-457703633185 -46 2702357823071\
    8464;-146224168283857 -49 27023578230689792;216438307884241 -51 27023578230686208;-4189716\
    2011275 -49 27023578230685760;26556592371631 -50 27023578230685697;-1485872655860271 -51 2\
    7023578230685696;141800756439331 -51 27023578228621312;76748995576377 -50 2702357822859264\
    0;-44928772426967 -49 27023578228589056;74614081675555 -51 27023578228588608;2283129295693\
    01 -50 27023578228588552;683359190726113 -51 27023578228588544;11123205826449 -47 27023577\
    964380160;81096184765087 -51 27023577964351488;50232532046833 -50 27023577964347904;-56404\
    425483821 -48 27023577964347456;864167814674133 -51 27023577964347400;160223432773761 -51 \
    27023577964347393;9034030641857 -51 27023577964347392;518567580271077 -51 2702357796228300\
    8;-304783474874157 -51 27023577962254336;213284684336437 -51 27023577962250752;-9977610500\
    0969 -51 27023577962250304;431952498745049 -50 27023577962250248;58352532939847 -49 270235\
    77962250241;363815750611955 -51 27023577962250240;247653677269119 -51 27023577960185856;-2\
    4877070415039 -49 27023577960157184;96015441288093 -51 27023577960153600;55846394425207 -5\
    1 27023577960153152;465662662494535 -50 27023577960153096;-121068633204897 -51 27023577960\
    153088;98021155647183 -51 27023577953894400;49316535294565 -50 27023577953865728;232240960\
    450865 -51 27023577953862144;-74856418080957 -51 27023577953861696;157350376053059 -50 270\
    23577953861633;435686090913519 -51 27023577953861632;298958140828747 -51 27023577951797248\
    \x3b6800722836427 -51 27023577951768576;21406006722269 -50 27023577951764992;1454743388066\
    21 -51 27023577951764544;801436092823693 -51 27023577951764488;522269035112811 -51 2702357\
    7951764480;-46491236492341 -51 27023577830162432;-462635079640909 -50 27023577830133760;75\
    571847204949 -51 27023577830130176;-179186438139261 -50 27023577830129728;206605829918633 \
    -50 27023577830129665;-1487781679579 -45 27023577830129664;446835729441089 -51 27023577825\
    968128;14668699680537 -49 27023577825939456;260117462949963 -51 27023577825935872;-2339686\
    61077493 -50 27023577825935424;165116047593107 -50 27023577825935368;177497457416891 -51 2\
    7023577825935361;-97830691745783 -50 27023577825935360;469973498156925 -51 270235778175795\
    20;-299375168896501 -51 27023577817550848;350641587156999 -51 27023577817547264;-707283015\
    72381 -51 27023577817546816;459903531066495 -50 27023577817546760;310771300482001 -51 2702\
    3577817546753;469298242012511 -50 27023577817546752;26723210422505 -51 27023577813385216;-\
    68178883031251 -51 27023577813356544;333940339332499 -51 27023577813352960;-9632133422881\
    7 -51 27023577813352512;27623793004239 -48 27023577813352449;147486370155905 -51 270235778\
    13352448;-171794424799 -50 27023245507035200;-4310306453147 -51 27023245372821504;-4104592\
    5498289 -52 27023245372817472;33340300242629 -52 27023245368627200;30976139709105 -51 2702\
    3245368623112;-6620619820697 -51 27023245238603776;-34663273243775 -52 27023245238600192;1\
    595395203389 -49 27023245238599744;3032502526101 -51 27023245234409472;12129927095581 -51 \
    27023245234405888;9322533676163 -50 27023245234405440;35062085258661 -51 27023245234405384\
    \x3b37569833371371 -52 27023245232312320;9141931617565 -51 27023245232308288;2268967787018\
    1 -50 27023245232308232;-332612800893 -49 27023245230215168;10837145100017 -51 27023245230\
    211584;-6169639590747 -51 27023245171494912;36932044136277 -52 27023245171490880;-34344562\
    01045 -50 27023245167300608;-34134535314649 -52 27023245167296576;-326785652255 -45 270232\
    45167296520;727872396711 -50 27023245163106304;726367534015 -50 27023245163102720"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-1392519\
    3884441 -52 27023245163102272;-19266841993667 -51 27023245163102216;38406543576925 -52 270\
    23245161009152;6136223531383 -51 27023245161005120;60200372723311 -52 27023245161005064;11\
    797806674317 -51 27023245104386048;-19634488084979 -51 27023245104382016;-1117446430007 -5\
    1 27023245100191744;-421939142291 -51 27023245100187712;7133541505347 -50 2702324510018765\
    6;-5719069186363 -51 27023245095997440;-2382062927941 -49 27023245095993856;6315477947135 \
    -50 27023245095993408;48125311355691 -51 27023245095993352;-278463920979 -45 2702324509390\
    0288;-4224062288155 -51 27023245093896256;-1610204712519 -48 27023245093896200;33033615822\
    247 -52 27023245091803136;-527577017755 -48 27023245091799104;30310766184389 -51 270232450\
    91799048;990176392645 -48 27023244970168320;-51321228534655 -52 27023244970164736;-2314456\
    6004823 -52 27023244970164288;-1255042237113 -47 27023244965974016;-18021415629185 -52 270\
    23244965970432;-80184149537167 -52 27023244965969984;500113260543 -46 27023244965969928;13\
    551352972885 -51 27023244963876864;13709777689753 -51 27023244963873280;-3651578002859 -4\
    9 27023244963872832;4620739801535 -50 27023244963872776;-317382238765 -50 2702324496177971\
    2;11242552572155 -52 27023244961776128;-17723371190185 -52 27023244961775680;472142631154\
    7 -49 27023244959682560;-2575107058205 -49 27023244959678976;111998701769 -47 270232449596\
    78528;-16694789142455 -51 27023244959678472;-3558398538179 -50 27023244957585408;460703755\
    0143 -51 27023244957581824;338672489311 -50 27023244957581376;8734479614237 -50 2702324495\
    7581320;5653668869163 -49 27023244955488256;-27364960562347 -51 27023244955484224;70145116\
    75993 -50 27023244955484168;1201578328683 -51 27023244953391104;-10842379501363 -52 270232\
    44953387520;-5528593523019 -50 27023244953387072;7764278253161 -51 27023244903059456;-8991\
    93272089 -50 27023244903055424;-66828564125 -45 27023244898865152;-2973918371543 -50 27023\
    244898861120;10690384402325 -50 27023244898861064"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 2385).take 275) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows).drop 337).take 275 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 337 275 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 13580).take 348) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.rows).drop 268).take 348 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 268
    348 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 623
    (certificateNumeral% "130963110168986941194565969027384116831331221280640555689024281039862\
    5144387137554995692658192875773611882535359830022352625372600879549933176456977152586519\
    9660351252230643429465072607516891620557879692989123996941459400034983408821122144070809\
    36155559252758672")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 2385).take 275)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 13580).take 348) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-279156200631 -46 27023244894670848;-\
    9141784176791 -51 27023244894667264;3914772970711 -51 27023244894666816;30349685477263 -5\
    1 27023244894666760;-2173306755569 -49 27023244892573696;12589364137983 -50 27023244892569\
    664;-9244612363047 -51 27023244892569608;1917687590351 -51 27023244890476544;-442847600700\
    77 -52 27023244890472512;15511924105135 -51 27023244890472456;4998499157751 -51 2702324488\
    6282240;-19528750013281 -51 27023244886278656;2051449530345 -52 27023244886278208;48262954\
    14229 -51 27023244886278152;1542567801459 -48 27023244884185088;6658027942563 -51 27023244\
    884181056;34812058630571 -52 27023244884181000;1028128647317 -47 27023243359551552;2663656\
    3373877 -51 27023243225337856;2053202152481 -51 27023243225333824;-1318820319205 -48 27023\
    243225333761;430001320231411 -51 27023243221143552;94662725168355 -51 27023243221139457;62\
    6221320565 -51 27023243091120128;7715964211465 -52 27023243091116544;3762101721289 -52 270\
    23243091116096;11964932555079 -51 27023243091116033;556987848976801 -51 27023243086925824;\
    120380823261349 -51 27023243086921729;336630894538215 -52 27023243084828672;16897191202164\
    9 -52 27023243084824577;15646159946009 -50 27023243082731520;-32796469152301 -51 270232430\
    82727425;4620987158503 -49 27023243024011264;24465653619527 -51 27023243024007232;-1869529\
    6999419 -51 27023243024007169;-70052730637765 -51 27023243019816960;-3421111342105 -52 270\
    23243019812928;6304224144935 -51 27023243019812865;-32230822022897 -51 27023243015622656;2\
    115159625249 -51 27023243015619072;1694215455961 -50 27023243015618624;181077587537213 -5\
    1 27023243015618561;543143886014287 -52 27023243013525504;10682379701945 -51 2702324301352\
    1472;32763570310237 -50 27023243013521409;607448504669 -49 27023242956902400;1051459613614\
    3 -51 27023242956898368;-52492002156255 -51 27023242956898305;154013241499419 -49 27023242\
    952708096;-2966814643537 -51 27023242952704064;-35629565655211 -50 27023242952704001;65001\
    611681205 -48 27023242948513792;-25656067787409 -52 27023242948510208;8780163841899 -52 27\
    023242948509760;129344184178471 -50 27023242948509697;195700465877617 -51 2702324294641664\
    0;-10705637087755 -52 27023242946412608;-2967085125279 -48 27023242946412545;6254770360723\
    37 -52 27023242944319488;1192543635825 -52 27023242944315456;139890221539273 -52 270232429\
    44315393;12667361759983 -50 27023242822684672;-41221705868015 -52 27023242822681088;-16861\
    323832791 -51 27023242822680640;26236213605611 -51 27023242822680577;82648722930413 -48 27\
    023242818490368;-269165562981 -51 27023242818486784;-202525873729 -47 27023242818486336;11\
    649807011209 -50 27023242818486273;57400463192789 -48 27023242816393216;34559604382297 -5\
    2 27023242816389632;-12263506399259 -51 27023242816389184;86460868198881 -51 2702324281638\
    9121;2408092402943 -51 27023242814296064;-2992285675847 -52 27023242814292480;983740524269\
    3 -50 27023242814292032;6617018572917 -50 27023242814291969;132161557738911 -51 2702324281\
    2198912;-65486898492809 -52 27023242812195328;14919086646419 -51 27023242812194880;4429739\
    956613 -46 27023242812194817;76760104976451 -48 27023242810101760;162610597473 -46 2702324\
    2810098176;-5413410182035 -52 27023242810097728;30720813401259 -50 27023242810097665;46063\
    239269979 -48 27023242808004608;11536721074901 -51 27023242808000576;859775440843 -44 2702\
    3242808000513;6793401719809 -51 27023242805907456;-18180528537915 -51 27023242805903872;-3\
    15669432433 -52 27023242805903424;22559392325099 -51 27023242805903361;107544259064089 -5\
    1 27023236917100608;-1259656310841 -46 27023236917100552;-40639659189803 -50 2702323691710\
    0545;-6167170027757 -52 27023236782915584;-162664074333 -47 27023236782886912;-94984741731\
    67 -50 27023236782883328;-848744500197 -48 27023236782882880;-33376906636737 -52 270232367\
    82882824;-15802895189035 -51 27023236782882817;-272653194755 -48 27023236778721280;4496980\
    731081 -51 27023236778692608;-25725086873059 -52 27023236778688520;-6537883391471 -52 2702\
    3236715806720;-6561217903635 -50 27023236715774016;-34004503137193 -52 27023236715773960;-\
    318831537597 -49 27023236715773953;-3521821101181 -50 27023236711612416;3381251321415 -50 \
    27023236711583744;37760567366977 -51 27023236711580160;-1132840507255 -46 2702323671157971\
    2;14445702724471 -50 27023236711579656;-16758313220567 -51 27023236711579649;-167056032936\
    5 -49 27023236709515264;11913094486745 -51 27023236709482560;34426001843 -43 2702323670948\
    2504;1271311932303 -46 27023236709482497;214241639171 -49 27023236648669184;-3318549939381\
    3 -51 27023236648665600;-7868864396311 -49 27023236648665152;-205170065535 -51 27023236648\
    665096;20089952825015 -50 27023236648665089;-4972996107127 -52 27023236644503552;-41295526\
    483 -47 27023236644474880;-6615522224727 -51 27023236644471296;6072534192953 -51 270232366\
    44470848;-5562053860317 -48 27023236644470792;20927012715207 -51 27023236644470785;7769800\
    039441 -52 27023236642406400;113139082117 -47 27023236642377728;2204509092345 -49 27023236\
    642374144;-2671766071325 -51 27023236642373696;75681291314483 -51 27023236642373640;-65917\
    94842909 -51 27023236642373633;16040568008521 -51 27023236640280576;2111675036377 -51 2702\
    3236640276992;88923866349 -51 27023236581588992;-7437051626347 -51 27023236581560320;17581\
    369272929 -51 27023236581556736;-7758511895157 -50 27023236581556288;-39891839695113 -52 2\
    7023236581556232;57848878969841 -50 27023236581556225;1576609959715 -51 27023236577394688;\
    -1233109661759 -51 27023236577366016;-6405637768181 -49 27023236577362432;-15210257541107 \
    -51 27023236577361984;3802495522841 -50 27023236577361928;1470852230111 -50 27023236577361\
    921;-1415338472945 -51 27023236575297536;18914758903399 -51 27023236575268864;-36748721289\
    27 -51 27023236575265280;-6154722058425 -49 27023236575264832;-66553221630611 -52 27023236\
    575264776;37514506000719 -49 27023236575264769;707044531737 -51 27023236573200384;46718828\
    09929 -48 27023236573171712;-6579540160033 -50 27023236573168128;7831220940193 -49 2702323\
    6573167680;-80586980510049 -51 27023236573167624;-2304562156771 -47 27023236573167617;7476\
    025824113 -51 27023236571074560;6410910857443 -51 27023236571070976;-51458391246829 -51 27\
    023236571070528;6731068530519 -51 27023236571070472;-34894159741699 -50 27023236571070465;\
    -4099160633265 -51 27023236514480128;5573276987367 -51 27023236514451456;-6705987144961 -5\
    0 27023236514447872;-1247435520157 -47 27023236514447424;10615933526763 -48 27023236514447\
    368;54319677528843 -51 27023236514447361;-8910585653721 -52 27023236510285824;338290509406\
    5 -51 27023236510257152;-31582865361213 -51 27023236510253120;-203935088928825 -52 2702323\
    6510253064;-23623659377439 -52 27023236508188672;-424874031709 -48 27023236508160000;-8663\
    23505023 -50 27023236508156416;-58639094625269 -51 27023236508155968;87619971470217 -51 27\
    023236508155912;97166333063541 -51 27023236508155905;-176741553565 -52 27023236506091520;-\
    6562834159421 -50 27023236506062848;-2309469648653 -50 27023236506059264;-14461263892383 -\
    51 27023236506058816;-27437195133781 -50 27023236506058760;-3224740401791 -51 270232365060\
    58753;-89319871271 -51 27023236503994368;-10382148980205 -51 27023236503965696;76468358251\
    19 -51 27023236503962112;-21676226371761 -49 27023236503961664;-263968392419505 -52 270232\
    36503961608;-67827085234577 -51 27023236503961601;-468442795921 -52 27023236501897216;7129\
    224472485 -51 27023236501868544;-12393309950209 -50 27023236501864512;-318882091862019 -5\
    2 27023236501864456;278422524421 -45 27023236380233728;-12742323825707 -51 270232363802301\
    44;-26787704443945 -50 27023236380229696;39221998676429 -50 27023236380229640;126508933622\
    65 -51 27023236380229633;789187635005 -49 27023236376068096;7937226504971 -51 270232363760\
    39424;773704822635 -51 27023236376035840;15806363269331 -50 27023236376035392;107557443540\
    41 -50 27023236376035336;795081010761 -51 27023236376035329;-406445855081 -48 270232363739\
    70944;510347995067 -50 27023236373942272;8957388360119 -51 27023236373938688;1897220154017\
    7 -51 27023236373938240;-2175521056849 -52 27023236373938184;-262789516699 -48 27023236373\
    938177;2862871589061 -51 27023236371845120;1937951799361 -49 27023236371841536;28940236646\
    721 -51 27023236371841088;19684571767463 -50 27023236371841032;-792077760165 -51 270232363\
    71841025;-1251292371829 -49 27023236369776640;149351558319 -47 27023236369747968;-52810759\
    80513 -49 27023236369744384;-27559638088715 -50 27023236369743936;-19176705280299 -51 2702\
    3236369743880;56640878301483 -51 27023236369743873;-187155908495 -48 27023236367679488;-72\
    7706375341 -48 27023236367650816;1276648178359 -49 27023236367647232;-17769704902019 -51 2\
    7023236367646784;6905587006497 -48 27023236367646728;50123646158025 -51 27023236367646721;\
    -138628365999 -51 27023236363456512;769328078417 -51 27023236363452928;-4148984374203 -49 \
    27023236363452480;21862951579035 -51 27023236363452424;-8275322881571 -49 2702323636345241\
    7;-2669255266707 -52 27023236313153536;675889032677 -47 27023236313124864;-2340359927765 -\
    50 27023236313121280;-22293288112143 -51 27023236313120832;-46605552354011 -51 27023236313\
    120776;-42575102283731 -50 27023236313120769;-8150877757413 -51 27023236308959232;14230260\
    890085 -51 27023236308930560;4371966776395 -51 27023236308926976;10352914905565 -51 270232\
    36308926528;4093842133537 -50 27023236308926472;-17644466042557 -51 27023236308926465;-407\
    1138723467 -52 27023236306862080;9262505704165 -51 27023236306833408;23167961707033 -51 27\
    023236306829824;-3458805309391 -49 27023236306829376;30421518132587 -51 27023236306829320;\
    -9778911259989 -51 27023236306829313;-2315033457993 -50 27023236304764928;1992568005209 -4\
    8 27023236304736256;798621015909 -48 27023236304732672;325093190529 -49 27023236304732224;\
    53084881711785 -52 27023236304732168;-381917831031 -49 27023236304732161;340440181179 -49 \
    27023236302667776;-17334036984355 -51 27023236302639104;3681806436725 -50 2702323630263552\
    0;-3826310781769 -49 27023236302635072;-96848957319675 -52 27023236302635016;758984765174\
    3 -48 27023236302635009;3773413308163 -52 27023236300570624;-6292899282143 -51 27023236300\
    541952;-451437021733 -51 27023236300538368;-24601233908553 -51 27023236300537920;792819812\
    20747 -52 27023236300537864;92569271364315 -51 27023236300537857;962565992645 -49 27023236\
    296376320;-2834166465577 -47 27023236296347648;2939715308397 -51 27023236296344064;-625849\
    32475591 -51 27023236296343616;3046061282145 -50 27023236296343560;-37465218443861 -51 270\
    23236296343553;-5822321696869 -51 27023236294279168;-34980500713413 -51 27023236294250496;\
    2662891405875 -50 27023236294246912;-9524650907999 -51 27023236294246464;19058445094749 -5\
    2 27023236294246408;-2707749455125 -51 27023236294246401;-8704898528579 -52 27023234769620\
    992;13939313974671 -50 27023234769616960;-40532221871449 -51 27023234769616904;-4453752961\
    783 -47 27023234769616897;4376362242289 -48 27023234635431936;-271008463010719 -52 2702323\
    4635403264;-15220119484765 -52 27023234635399232;-3717001782471 -51 27023234635399176;-106\
    28181034049 -47 27023234635399169;-82376173903901 -51 27023234635399168;-72178877767009 -5\
    1 27023234631237632;-201742739521421 -51 27023234631208960;-17806735362243 -51 27023234631\
    204928;52564827773677 -50 27023234631204872;-13445637431009 -48 27023234631204865;53810532\
    793341 -48 27023234631204864;-38116902281991 -51 27023234568323072;-34656838487491 -52 270\
    23234568294400;73206264881081 -50 27023234568290368;-40748566964913 -51 27023234568290312;\
    -8242250747409 -51 27023234568290305;-167037981551991 -51 27023234568290304;-1261339069856\
    3 -51 27023234564128768;-610961712720205 -50 27023234564100096;103385729647543 -52 2702323\
    4564096064;-21160264164549 -48 27023234564096008;3319004155625 -47 27023234564096001;-4791\
    42763727599 -50 27023234564096000;252113080735 -50 27023234562031616;264560584174161 -52 2\
    7023234562002944;574240671695543 -52 27023234561998912;-1236672011039 -48 2702323456199885\
    6;157535939383097 -51 27023234561998849;692565147522793 -51 27023234561998848;-27604082580\
    3053 -52 27023234501185536;18594042298331 -51 27023234501181504;6747594552089 -49 27023234\
    501181448;95187597906823 -51 27023234501181441;-196364525653841 -51 27023234497019904;-103\
    9680795779691 -52 27023234496991232;170221720025509 -52 27023234496987200;-29127158739281 \
    -49 27023234496987144;167690329051447 -51 27023234496987137;-82090317393119 -51 2702323449\
    6987136;-29045823080621 -50 27023234494922752;-495017815383033 -50 27023234494894080;42234\
    527710995 -50 27023234494890048;-66405979337123 -51 27023234494889992;-169542958087521 -5\
    1 27023234494889985;-2244502473519 -45 27023234494889984;-139056427266999 -52 270232344927\
    96928;2340607982421 -52 27023234492792896;-2154948080139 -47 27023234492792833;11652295715\
    4275 -51 27023234434105344;-29239325249875 -49 27023234434076672;-36908832432745 -49 27023\
    234434072640;69562438360063 -51 27023234434072584;15302435646099 -48 27023234434072577;-30\
    545928426703 -51 27023234434072576;-261878818837613 -50 27023234429911040;50128795415893 -\
    49 27023234429882368;-256840182352445 -51 27023234429878336;-6448485106429 -49 27023234429\
    878280;-291168935616135 -51 27023234429878273;-551648533362341 -51 27023234429878272;39974\
    9821659347 -51 27023234427813888;953235850129857 -51 27023234427785216;530475095777551 -5\
    1 27023234427781184;-15543699878851 -50 27023234427781128;-1865703252561 -48 2702323442778\
    1121;2029203585186825 -51 27023234427781120;-22627505356533 -47 27023234425716736;39930080\
    493079 -51 27023234425688064;-42982377036043 -50 27023234425684032;-36967284795559 -51 270\
    23234425683976;21770932096635 -51 27023234425683969;29653456566193 -50 27023234425683968;5\
    08701565849131 -51 27023234423619584;75172936058371 -51 27023234423590912;3700940574763 -4\
    9 27023234423586880;3413285424321 -51 27023234423586824;17511841276589 -49 270232344235868\
    17;1176517489487933 -51 27023234423586816;62066354622559 -51 27023234366996480;-7637160315\
    0383 -50 27023234366967808;74354869878267 -51 27023234366963776;43884050231397 -49 2702323\
    4366963720;-63605345023047 -51 27023234366963713;-3134654524171 -51 27023234366963712;-440\
    748325801869 -51 27023234362802176;-724548402456207 -51 27023234362773504;-6567894943947 -\
    49 27023234362769472;-104362506253461 -51 27023234362769416;-14796659430639 -51 2702323436\
    2769409;-123752912026641 -51 27023234362769408;-59612165375019 -51 27023234360705024;-9687\
    2073467643 -48 27023234360676352;292381409417483 -52 27023234360672320;-34342427331011 -4\
    9 27023234360672264;237436833430057 -51 27023234360672257;-167313306757517 -51 27023234360\
    672256;-350049252397387 -51 27023234358607872;-586198338374849 -52 27023234358579200;89948\
    848474873 -52 27023234358575168;-13305191659685 -48 27023234358575112;7837759886209 -48 27\
    023234358575105;-53136286346203 -50 27023234358575104;-25071341323 -40 27023234356510720;9\
    4532671409695 -51 27023234356482048;-36578761386437 -51 27023234356478016;-19097156479537\
    5 -51 27023234356477960;-32971562935967 -51 27023234356477953;-40273195827143 -51 27023234\
    356477952;-133829524228555 -50 27023234354413568;-230500767985291 -51 27023234354384896;16\
    043802768387 -51 27023234354380864;-153525745767711 -51 27023234354380808;22123577266977 -\
    50 27023234354380801;-38477250961897 -51 27023234354380800;-46377943882509 -50 27023234232\
    750080;-118908518366855 -51 27023234232746048;432096869173 -45 27023234232745992;-25972082\
    393393 -51 27023234232745985;-1307172707303 -48 27023234228584448;-559241693374427 -52 270\
    23234228555776;-95508456782185 -52 27023234228551744;-8195403290147 -48 27023234228551688;\
    -85033916864581 -51 27023234228551681;47116529540875 -50 27023234228551680;84315286005657 \
    -51 27023234226487296;-1236821507631597 -52 27023234226458624;133673972668655 -52 27023234\
    226454592;29294779707865 -50 27023234226454536;-83639358802207 -49 27023234226454529;15229\
    224152555 -49 27023234226454528;-300144111460193 -52 27023234224361472;67095146440665 -52 \
    27023234224357440;-38589747783383 -51 27023234224357384;2149040439397 -50 2702323422435737\
    7;19110124138953 -50 27023234222292992;150108221529169 -51 27023234222264320;-433703767502\
    65 -49 27023234222260288;-74763961063841 -51 27023234222260232;58868856880391 -51 27023234\
    222260225;109071183036001 -51 27023234222260224;85034540065823 -51 27023234220195840;-5016\
    08109383343 -52 27023234220167168;57530088511 -44 27023234220163136;-60504744251935 -51 27\
    023234220163080;116525625156873 -51 27023234220163073;59753051202427 -50 27023234220163072\
    \x3b-55427152729781 -51 27023234215972864;8779273075225 -52 27023234215968832;-70102493683\
    969 -51 27023234215968776;-96078336372519 -51 27023234215968769;3541923892685 -50 27023232\
    622133312;-12381938778557 -52 27023232487948288;33254132078663 -51 27023232487915584;30192\
    6962391 -50 27023232487915528;4350280693097 -51 27023232487915521;-20182211295079 -52 2702\
    3232483753984;42358889649931 -52 27023232483725312;30032168586067 -51 27023232483721224;97\
    0214161833 -51 27023232353730560;582075390831 -49 27023232353698304;-2299600487025 -51 270\
    23232353697856;4583942367867 -51 27023232353697800;1031597316165 -48 27023232353697793;-78\
    45042375349 -51 27023232349536256;8361826294973 -51 27023232349507584;-15271446916567 -51 \
    27023232349504000;46556914828561 -52 27023232349503552;-31242341071041 -50 270232323495034\
    96;18884014322997 -50 27023232349503489;-5010973824817 -52 27023232347439104"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "1526580949822\
    3 -51 27023232347410432;-9362776133265 -51 27023232347406400;12755751904373 -49 2702323234\
    7406344;-18831342491287 -51 27023232347406337;-40600221787 -52 27023232345341952;840569566\
    9477 -51 27023232345309696;8194742870383 -52 27023232345309248;22138129228065 -52 27023232\
    345309192;15574601714303 -50 27023232345309185;10726347172475 -52 27023232286621696;-71379\
    8541753 -48 27023232286588992;-4084123524505 -50 27023232286588936;-5976970849865 -51 2702\
    3232286588929;1339899152113 -51 27023232282427392;22867350529043 -51 27023232282398720;-24\
    26222361351 -49 27023232282394688;57091440598295 -52 27023232282394632;1530471182057 -47 2\
    7023232282394625;12143143584481 -52 27023232278233088;21076876376217 -51 27023232278204416\
    \x3b-20539161320741 -50 27023232278200832;2620455944325 -49 27023232278200384;-57130398791\
    423 -52 27023232278200328;-59105649411803 -51 27023232278200321;44716795232429 -52 2702323\
    2276107264;-1128872468545 -49 27023232276103232;25474748825795 -51 27023232276103176;92784\
    65269553 -50 27023232276103169;518964638707 -49 27023232219512832;6695822913803 -50 270232\
    32219480128;-756483558701 -52 27023232219480072;-3039203150811 -50 27023232219480065;20569\
    090437041 -52 27023232215318528;8652193642453 -51 27023232215289856;12862594212395 -52 270\
    23232215285768;3590050527489 -51 27023232211124224;-11004877378111 -51 27023232211095552;-\
    1517474507545 -48 27023232211091968;27503116550381 -52 27023232211091520;-502569667185 -5\
    2 27023232211091464;20276320252387 -51 27023232211091457;455553574465 -50 2702323220902707\
    2;2926452804811 -51 27023232208998400;4849257679669 -51 27023232208994368;-16070489952199 \
    -51 27023232208994312;-5573939608125 -50 27023232208994305;1007661003907 -50 2702323220692\
    9920;46817199515459 -52 27023232206901248;43398589891613 -52 27023232206897160;15152302611\
    439 -52 27023232018186240;6003836015581 -50 27023232018153536"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 2660).take 286) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows).drop 100).take 286 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 100 286 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 13928).take 366) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.rows).drop 104).take 366 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 104
    366 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 652
    (certificateNumeral% "104818761300349829791629041235335413992244239265910460101237389054229\
    5683308627388730467546773392122821012571211185540598097264307662007934790877498457067455\
    7350187203122746655271123994254601678182728371421065036137152477353281781864016557078698\
    1275213007759420999083022444831502656876390097064607289636640085")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 2660).take 286)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 13928).take 366) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-2131071905963 -52 27023232018153480;2229\
    624781555 -50 27023232018153473;-2812875292955 -52 27023232013991936;12559504000949 -51 270232\
    32013963264;288939553623 -49 27023232013959232;-90616924362281 -52 27023232013959176;713772774\
    1795 -49 27023232013959169;1336006403599 -52 27023232009797632;21379737389717 -51 270232320097\
    68960;-3603480154621 -49 27023232009765376;84923065303 -46 27023232009764928;39918377631853 -5\
    1 27023232009764872;34656028151189 -51 27023232009764865;-4840095894945 -52 27023232007700480;\
    7229593338675 -51 27023232007671808;-26124257231071 -51 27023232007667776;-16074602863467 -51 \
    27023232007667720;-3491641524073 -50 27023232007667713;3936461366419 -50 27023232005603328;-37\
    9484619765 -47 27023232005574656;-16407765685089 -51 27023232005570624;-5524074947979 -51 2702\
    3232005570568;11271542681321 -50 27023232005570561;-6305455476313 -51 27023231999311872;638490\
    84648109 -52 27023231999283200;-32926311293041 -52 27023231999279168;16413702231521 -50 270232\
    31999279112;36866736217591 -51 27023231999279105;-7377316269135 -49 27023230340464640;10074715\
    6093401 -51 27023230340435968;-15604315148849 -51 27023230340431936;61874805709383 -51 2702323\
    0340431880;21019303432343 -50 27023230340431873;38692556863463 -50 27023230340431872;-21130300\
    322917 -51 27023230336270336;-219005569037043 -52 27023230336241664;11331555999275 -50 2702323\
    0336237632;-59427892852681 -50 27023230336237576;122243244098203 -51 27023230336237569;-653272\
    1731449 -46 27023230336237568;-87795900365077 -51 27023230206246912;-118520754721 -47 27023230\
    206218240;-12666434451127 -49 27023230206214656;25805846247027 -50 27023230206214152;-47241557\
    96487 -51 27023230206214145;-130833138370371 -50 27023230206214144;-5836932858809 -51 27023230\
    202052608;63602808934199 -50 27023230202023936;-32032228796085 -51 27023230202020352;302774126\
    6203 -47 27023230202019904;-191800911357789 -51 27023230202019848;21179869750135 -51 270232302\
    02019841;1919606654687 -50 27023230202019840;-132380384985431 -50 27023230199955456;1046025566\
    41969 -50 27023230199926784;-327130508822701 -51 27023230199922752;30089763420061 -51 27023230\
    199922696;467905188595285 -51 27023230199922689;-646294039756091 -50 27023230199922688;-387197\
    04208553 -51 27023230197858304;-331455292769081 -51 27023230197829632;-293904947115751 -51 270\
    23230197826048;48855645057517 -51 27023230197825544;-669402684951 -45 27023230197825537;-37198\
    140401921 -51 27023230197825536;-301945707701167 -51 27023230139138048;-2678493280761 -47 2702\
    3230139109376;-255724216750261 -51 27023230139105344;8195123427487 -50 27023230139105288;12593\
    385769897 -51 27023230139105281;-170361556045155 -51 27023230139105280;2267004144365 -49 27023\
    230134943744;41504652670089 -49 27023230134915072;106864169532543 -50 27023230134911040;333025\
    16434955 -49 27023230134910984;19591499659763 -51 27023230134910977;-20921565178875 -51 270232\
    30134910976;-459036198069115 -51 27023230130749440;174233323104259 -51 27023230130720768;56880\
    20900943 -46 27023230130717184;46429370309481 -50 27023230130716736;8520284433225 -51 27023230\
    130716680;-10853429217755 -47 27023230130716673;-2701437177825183 -51 27023230130716672;-65765\
    939840997 -49 27023230128652288;-27935151719983 -51 27023230128623616;-118447705128287 -51 270\
    23230128619584;17480561452123 -50 27023230128619528;33972255403425 -49 27023230128619521;-4316\
    9382103187 -48 27023230128619520;-186030987948005 -51 27023230072029184;70870153191795 -51 270\
    23230072000512;-3746729641757 -48 27023230071996480;62602526512737 -51 27023230071996424;12413\
    278628739 -51 27023230071996417;-7073423118911 -51 27023230071996416;799106873087 -49 27023230\
    067834880;-146136395485745 -51 27023230067806208;168947032264239 -51 27023230067802176;-113693\
    285252937 -51 27023230067802120;14102734718713 -50 27023230067802113;-179721614407535 -51 2702\
    3230067802112;328984136282617 -51 27023230063640576;208253643061655 -51 27023230063611904;-207\
    58667554883 -49 27023230063608320;-26241757180897 -51 27023230063607872;126097366921137 -50 27\
    023230063607816;12828011415953 -49 27023230063607809;544963785232639 -51 27023230063607808;-21\
    6833748384263 -50 27023230061543424;19371909194773 -49 27023230061514752;165353116259233 -50 2\
    7023230061510720;39559620751539 -50 27023230061510664;-1649867458427 -46 27023230061510657;-15\
    8641460132337 -49 27023230061510656;-8735961478899 -49 27023230059446272;16511890427941 -50 27\
    023230059417600;85122317042185 -51 27023230059413568;-540569558223 -46 27023230059413512;12843\
    4718532915 -52 27023230059413505;227839991146275 -51 27023230059413504;-751605789227 -50 27023\
    227991654400;4816838781205 -51 27023227991625728;-2112664559281 -48 27023227991621696;-2105060\
    56925 -49 27023227987431424;-18529972307759 -51 27023227987427392;14654204735387 -51 270232279\
    87427329;3384496902181 -51 27023227981139968;3102585902119 -50 27023227981135936;9427335935602\
    9 -52 27023227981135880;19715555415757 -51 27023227981135873;280885522145 -47 2702322779032780\
    8;37143121941 -46 27023227790299136;13079001843113 -51 27023227790295552;-22861149011901 -51 2\
    7023227786133504;20138825790905 -51 27023227786104832;3187962186913 -48 27023227786101248;-359\
    93993837499 -51 27023227786100800;-6348567216709 -51 27023227786100744;3778462366143 -48 27023\
    227786100737;12363887732227 -51 27023227784007680;-3383505395109 -51 27023227784003648;3060941\
    434371 -48 27023227784003585;-2781505780109 -50 27023227781910528;-17529320692643 -51 27023227\
    781906944;-5592035595931 -51 27023227779842048;11134364163173 -51 27023227779813376;2842272412\
    123 -51 27023227779809792;15878437098687 -50 27023227779809344;-1805751631179 -51 270232277798\
    09288;-791266919013 -49 27023227779809281;-2747524200231 -51 27023227775647744;10434137079425 \
    -51 27023227775619072;-2934421738653 -50 27023227775615040;21760526084167 -50 2702322777561498\
    4;23725724260489 -51 27023227775614977;-15472332207169 -51 27023227773550592;240040159655 -50 \
    27023227773521920;2564053635777 -49 27023227773518336;-3424183035529 -50 27023227723190272;-17\
    35566599065 -50 27023227723186240;-1442455597815 -50 27023227712733184;-11892466949667 -51 270\
    23227712704512;-14254163476611 -51 27023227712700480;4301196386035 -48 27023227712700424;-1020\
    7490987 -50 27023227712700417;-16017440085911 -51 27023227706441728;24394242056745 -51 2702322\
    7706413056;11033315448213 -51 27023227706409472;4483762270427 -50 27023227706409024;4742983205\
    43 -51 27023227706408968;3612076990661 -49 27023227706408961;-1639906837011 -50 27023227704315\
    904;11125207807219 -51 27023227704311872;8045379378943 -49 27023227704311809;748136078711 -49 \
    27023225844170752;-20450369822287 -50 27023225844142080;1055557013933 -49 27023225844138048;76\
    31675645315 -51 27023225844137992;-8552010489459 -48 27023225844137985;-80728239923181 -50 270\
    23225844137984;13392704868747 -49 27023225839947776;-14135977253313 -51 27023225839943744;1068\
    7708893351 -47 27023225839943681;108118347224553 -49 27023225839943680;10484414060287 -47 2702\
    3225833684992;43509732990869 -51 27023225833656320;-5589175746893 -50 27023225833652288;989645\
    18961305 -51 27023225833652232;30680126026211 -51 27023225833652225;253256584486103 -51 270232\
    25833652224;13043827712021 -50 27023225642844160;7689652471065 -49 27023225642815488;254645820\
    9565 -47 27023225642811904;13166865150443 -50 27023225642811400;-22333724808267 -51 2702322564\
    2811393;21032388129721 -51 27023225642811392;-35004730005687 -51 27023225638649856;-4439837241\
    0073 -51 27023225638621184;-86149138219063 -50 27023225638617600;-14385139887057 -51 270232256\
    38617152;178147141682757 -51 27023225638617096;513652741765 -47 27023225638617089;161420032399\
    365 -51 27023225638617088;1542996611367 -46 27023225636524032;-38509155483473 -51 270232256365\
    20000;20409326799503 -51 27023225636519937;78323772670271 -51 27023225636519936;-3845378329925\
    91 -51 27023225634426880;-178405542886287 -51 27023225634423296;120715181061559 -51 2702322563\
    4422785;-224185514270529 -51 27023225634422784;115834422044353 -51 27023225632358400;182524751\
    69075 -50 27023225632329728;-100228651473333 -51 27023225632326144;-408576416407 -44 270232256\
    32325696;-52876637522559 -51 27023225632325640;35855914612133 -49 27023225632325633;7881898501\
    5405 -49 27023225632325632;25749670824989 -50 27023225628164096;2024442370227 -49 270232256281\
    35424;-21615612550761 -51 27023225628131392;22507249172823 -51 27023225628131336;-169692932272\
    35 -50 27023225628131329;9850964581611 -50 27023225628131328;-259255550862141 -51 270232256260\
    66944;-129176705764479 -51 27023225626038272;-94207877130753 -50 27023225626034688;15100729565\
    499 -50 27023225626034184;79678654877723 -51 27023225626034177;-91953241484587 -50 27023225626\
    034176;-959585224679 -50 27023107933864448;-951187172379 -51 27023107933863944;12993513462657 \
    -52 27023107929673728;-13246606220311 -52 27023107929669640;2523586264583 -48 2702310779545600\
    0;113053513507 -46 27023107795452416;5261537774245 -51 27023107795451912;12464998544805 -51 27\
    023107791258112;63435510088491 -52 27023107728347136;-25075142485609 -51 27023107728343552;-25\
    280824048153 -52 27023107728343104;-994661188129 -50 27023107728343048;-31690908732437 -51 270\
    23107724149248;-8537374433799 -51 27023107724148744;10217142495797 -49 27023107722052096;-1558\
    85562353 -50 27023107722051592;-476475864445 -51 27023107598323712;-10591343317849 -52 2702310\
    7598320128;-2875502441661 -52 27023107598319680;7178358427765 -52 27023107598319624;3481440004\
    875 -51 27023107594129408;5656476193943 -51 27023107594125824;-1926551086485 -50 2702310759412\
    5376;45809260968651 -52 27023107594125320;1796739281263 -51 27023107589935104;4271641917261 -5\
    1 27023107589931520;53517387805555 -52 27023107589931072;36595440877627 -52 27023107589931016;\
    -48500239580893 -52 27023107587837952;-11870685128303 -51 27023107587834368;595115828729 -52 2\
    7023107587833920;-16109049356915 -50 27023107587833864;305263552885 -50 27023107585737216;-496\
    041318051 -51 27023107585736712;-4346709135297 -52 27023107583643648;9223295358571 -52 2702310\
    7583640064;18733811585131 -51 27023107583639616;2941608207077 -51 27023107583639560;-564833634\
    8027 -51 27023107464105984;28695554357303 -52 27023107464102400;145889222651 -47 2702310746410\
    1952;-1455293030437 -52 27023107464101896;-14887466696943 -50 27023107459911680;2223468830655\
    1 -51 27023107459908096;-11570515706873 -52 27023107459907592;-3086285152255 -49 2702310745571\
    7376;24275208537119 -51 27023107455713792;75859945966537 -52 27023107455713288;32397586177535 \
    -52 27023107453620224;-42305031267237 -52 27023107453616640;-4419636151807 -51 270231074536161\
    92;383574579527 -48 27023107453616136;76775402374519 -52 27023107451523072;20579655358145 -52 \
    27023107451519488;19207964328435 -52 27023107451519040;90712725384555 -52 27023107451518984;-2\
    7397446333957 -51 27023107449425920;-4776585257269 -50 27023107449422336;-11489668334311 -51 2\
    7023107449421888;26948300795821 -52 27023107449421832;-9989313084521 -51 27023107447325184;137\
    462194231 -51 27023107447324680;-4171741524811 -52 27023107445231616;6877219820109 -50 2702310\
    7445228032;5477553527341 -52 27023107445227528;-60801472223421 -49 27023103773114880;-14032657\
    808205 -50 27023103773114376;3118898105727 -46 27023103773114369;-3869872574569 -50 2702310363\
    8929408;-7755212917033 -52 27023103638900736;-45180403049087 -51 27023103638897152;-4185356446\
    3013 -51 27023103638896648;-23741180047957 -51 27023103638896641;9835905642525 -52 27023103634\
    735104;18024477778005 -52 27023103634706432;-19244617798303 -51 27023103634702344;-92059276272\
    7 -52 27023103504711680;-76989108846469 -50 27023103504679424;46054618789995 -52 2702310350467\
    8920;13240924318465 -50 27023103504678913;-7470620659489 -51 27023103500517376;14491985776201 \
    -51 27023103500488704;-69738488983659 -51 27023103500485120;1348387694485 -51 2702310350048461\
    6;4143819860123 -51 27023103500484609;-5179986318257 -50 27023103496323072;-8192456761255 -49 \
    27023103496290816;20313208208505 -52 27023103496290312;-77884627697663 -51 27023103496290305;8\
    822480472877 -52 27023103437602816;1646201307993 -51 27023103437574144;-137187020236699 -51 27\
    023103437570560;42558009265361 -52 27023103437570056;-10611166091057 -48 27023103437570049;-51\
    89632149677 -51 27023103433408512;15117346092789 -52 27023103433379840;19332229370279 -51 2702\
    3103433376256;16074854277119 -50 27023103433375752;-43867160203959 -51 27023103433375745;-1054\
    3627446629 -52 27023103429214208;7242071940667 -51 27023103429185536;-3296359782553 -48 270231\
    03429181952;12611059205 -51 27023103429181448;167320060961991 -51 27023103429181441;-202639764\
    4427 -51 27023103427088384;-45488673531017 -51 27023103427084800;4124490893973 -49 27023103427\
    084296;68725703852495 -51 27023103427084289;204129333419 -47 27023103370493952;-1715921366738\
    7 -52 27023103370465280;-297668022492509 -51 27023103370461696;257301340937583 -52 27023103370\
    461192;-10250806577437 -49 27023103370461185;-5246617596505 -52 27023103366299648;-33968369686\
    629 -52 27023103366270976;-17592027356519 -51 27023103366267392;10785325381453 -51 27023103366\
    266888;-13121931043 -50 27023103362105344;-1304203761037 -50 27023103362076672;-13461018569545\
    7 -50 27023103362073088;146655339716965 -52 27023103362072584;12658867070529 -48 2702310336207\
    2577;8502426342499 -52 27023103360008192;-272757526635 -46 27023103359979520;-36274765839357 -\
    50 27023103359975936;-24902610509809 -49 27023103359975432;-78536123192861 -51 270231033599754\
    25;969873223923 -51 27023103357911040;17950169312757 -50 27023103357882368;7688829807837 -51 2\
    7023103357878784;-19539221407801 -51 27023103357878280;-1795570721721 -51 27023103303356416;-5\
    90392263721921 -51 27023103303352832;114655321578497 -52 27023103303352328;5219328574041 -46 2\
    7023103303352321;52336821093 -45 27023103299190784;7407156447257 -51 27023103299162112;-343420\
    14900911 -50 27023103299158528;-55773100801567 -52 27023103299158024;-3580809408951 -48 270231\
    03299158017;-3692346029105 -51 27023103294996480;8199781705029 -50 27023103294967808;-11519157\
    704225 -47 27023103294964224;2749578265709 -52 27023103294963720;8203501073677 -51 27023103294\
    963713;-2633901007099 -51 27023103292899328;-2617916888405 -51 27023103292870656;-122534225677\
    681 -51 27023103292867072;118510752336651 -52 27023103292866568;70501099432637 -51 27023103292\
    866561;-11531514573341 -52 27023103290802176;-20371651647515 -52 27023103290773504;-8766481937\
    2411 -49 27023103290769920;23955862826131 -49 27023103290769416;-6168305578841 -51 27023103290\
    769409;-43270302889 -46 27023103288676352;-142053523118737 -50 27023103288672768;-411554908403\
    07 -50 27023103288672264;-3278172318139 -49 27023103288672257;-2032784062913 -52 2702310316916\
    7360;-4066882345675 -51 27023103169138688;-84564072491441 -49 27023103169135104;-1005934580827\
    1 -51 27023103169134600;-180101718527487 -51 27023103169134593;-14667977216425 -52 27023103164\
    973056;9607345379631 -50 27023103164944384;-8296776481301 -48 27023103164940800;-120639925530\
    5 -50 27023103164940296;5899711043109 -51 27023103164940289;-4693501221621 -51 270231031607787\
    52;-3997260614485 -52 27023103160750080;-118950689632193 -51 27023103160746496;89372073109435 \
    -52 27023103160745992;-227920594351 -50 27023103160745985;-967357436963 -50 27023103158681600;\
    10111048540835 -50 27023103158652928;-33790617672087 -50 27023103158649344;71582931959805 -52 \
    27023103158648840;197788514774057 -51 27023103158648833;-2468705665431 -51 27023103156584448;7\
    573282922365 -50 27023103156555776;-327140210954529 -51 27023103156552192;103604129061413 -51 \
    27023103156551688;122362404464497 -51 27023103156551681;-23450166206129 -52 27023103154487296;\
    22015500355587 -52 27023103154458624;-92005225890151 -49 27023103154455040;-34125450824589 -5\
    2 27023103154454536;-3277658083157 -49 27023103154454529;-8186668525647 -51 27023103150292992;\
    -13948712700431 -52 27023103150264320;-26380083865571 -50 27023103150260736;-12759851313493 -5\
    1 27023103150260232;-28102884400379 -51 27023103150260225;-200360505278205 -51 270231014914457\
    60;-393671562126223 -50 27023101491413504;-632201592300279 -51 27023101491413000;248842847189\
    9 -47 27023101491412993;-4468371173171 -43 27023101491412992;53446409777713 -51 27023101487251\
    456;-661953345913203 -51 27023101487222784;66433727809785 -50 27023101487219200;-5363126640325\
    9 -50 27023101487218752;-65612108781931 -49 27023101487218696;141630242314377 -51 270231014872\
    18689;-1090319543427499 -51 27023101487218688;-229488098232519 -51 27023101353033728;213203032\
    238945 -51 27023101353005056;-111742989755969 -51 27023101353001472;-63884889158829 -48 270231\
    01353001024;-57114316749909 -49 27023101353000968;482644232516421 -51 27023101353000961;-12384\
    45961687441 -51 27023101353000960;-508019532482167 -51 27023101348839424;276657308475167 -50 2\
    7023101348807168;23869830011173 -51 27023101348806664;53709924052317 -49 27023101348806657;779\
    592336266735 -50 27023101348806656;-8094820172579 -50 27023101285924864;-349872559469181 -51 2\
    7023101285896192;139046048085897 -50 27023101285892608;142432341273627 -50 27023101285892160;-\
    168962101860021 -51 27023101285892104;13083088717137 -49 27023101285892097;-270522158622649 -5\
    0 27023101285892096;152049321336849 -49 27023101281730560;282899683891255 -50 2702310128169830\
    4;13277191044765 -47 27023101281697800;20319960169429 -49 27023101281697793;30537422679887 -4\
    7 27023101281697792;-30695516288869 -49 27023101279633408;165723620782025 -50 2702310127960115\
    2;-18821272282643 -48 27023101279600648;199834583776195 -51 27023101279600641;-77712937133211 \
    -51 27023101279600640;283435466580219 -51 27023101155901440;139103718019369 -51 27023101155872\
    768;-180941983267939 -50 27023101155869184;-245918303953649 -51 27023101155868736;-26483702808\
    5373 -51 27023101155868680;12251117759193 -49 27023101155868673;-443566522724223 -50 270231011\
    55868672;-11648039317517 -50 27023101151707136;-107746056257719 -51 27023101151678464;-1214716\
    1177795 -46 27023101151674880;-320407526542235 -50 27023101151674432;-11059046093579 -49 27023\
    101151674376;245950867121047 -51 27023101151674369;-158699042769181 -49 27023101151674368"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "7760\
    990094689 -48 27023101147512832;274986597530721 -51 27023101147484160;18623444138329 -48 27023\
    101147480576;-514930978246585 -51 27023101147480128;-170006422637263 -50 27023101147480072;-14\
    3122998550585 -51 27023101147480065;-2170686019558011 -51 27023101147480064;47976048283951 -5\
    0 27023101145415680;185003894440463 -51 27023101145387008;-10625999476503 -47 2702310114538342\
    4;63908081415461 -50 27023101145382976;1802206172751 -45 27023101145382920;-425663736001813 -5\
    1 27023101145382913;-140796069511445 -49 27023101145382912;661332576817481 -51 270231011433185\
    28;268537629959125 -51 27023101143286272;-96288638583165 -51 27023101143285768;-17166144037282\
    5 -51 27023101143285761;643655063489177 -51 27023101143285760;-58459866247745 -51 270231011412\
    21376;4857143476867 -47 27023101141192704;102326390640665 -51 27023101141189120;-3153301624708\
    07 -51 27023101141188672;17678847742837 -51 27023101141188616;156976655277123 -51 270231011411\
    88609;-351164751993551 -51 27023101141188608;-2890478728953 -51 27023090754027520;-15275036230\
    097 -51 27023090753998848;1613022417159 -49 27023090753995264;-21448866869775 -51 270230907539\
    94816;-65798189331045 -50 27023090753994760;-2237927957223 -50 27023090749833216"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 2946).take 246) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows).drop 386).take 246 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 386 246 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 14294).take 432) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.rows).drop 470).take 432 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 470 432
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 678
    (certificateNumeral% "938583722422537208938937349988684448797560350424876244039866134280389\
    5599235579464938225415001359050083234047891499190003462844606859593388751657284641273488\
    2573713878575769030978674289401278654880389007716051441219799855983023698118002226346007\
    1197479114802926802658884204888158461702464853711203869476433")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 2946).take 246)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 14294).take 432) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "5507773812471 -49 27023090749800960;4\
    471386812935 -49 27023090749800512;11627842188409 -49 27023090749800456;-128323179660005 -\
    51 27023090749800449;7498691123623 -51 27023090619809792;-1246542803737 -51 27023090619781\
    120;9895800162607 -51 27023090619777536;-1048787634013 -49 27023090615615488;-853458788512\
    3 -51 27023090615586816;7987614762703 -50 27023090615583232;-95551266701 -47 2702309061558\
    2784;410052118635 -47 27023090615582728;48267993466169 -51 27023090615582721;-205557118430\
    9 -50 27023090611421184;4501827350883 -50 27023090611392512;-5289902851931 -51 27023090611\
    388928;-248299849385 -47 27023090552700928;-12424528925235 -51 27023090552672256;-15534054\
    287325 -50 27023090552668672;4537600904571 -49 27023090552668224;-68098544204929 -50 27023\
    090552668168;265169924067 -49 27023090548506624;-2714498073059 -50 27023090548477952;-2939\
    6955994311 -51 27023090548474368;-68998674966185 -51 27023090548473920;-5324231769345 -50 \
    27023090548473864;20352452068901 -51 27023090548473857;-714757232971 -51 27023090544312320\
    \x3b-8917978074569 -50 27023090544283648;35646911578469 -51 27023090544280064;-58240195905\
    671 -51 27023090544279616;5456075083069 -51 27023090544279560;5529504658139 -51 2702309054\
    4279553;-2840535790447 -51 27023090542186496;15298735481493 -51 27023090542182912;11006095\
    01649 -48 27023090542182408;-12935255206933 -49 27023090542182401;69544703469697 -51 27023\
    090418450496;11131131897625 -50 27023090418450440;3259209782857 -49 27023090414288896;-227\
    814916105 -51 27023090414260224;-28011003050017 -51 27023090414256640;7841196778391 -49 27\
    023090414256192;-17158268854979 -49 27023090414256136;51786263955861 -50 27023090414256129\
    \x3b89902206819 -48 27023090410094592;-4263764126847 -51 27023090410065920;14984661888533 \
    -51 27023090410062336;-19386723949951 -51 27023090410061888;10632821743719 -49 27023090410\
    061832;40918062789971 -51 27023090410061825;2160461615481 -49 27023090407997440;-735840663\
    11 -47 27023090407968768;43377055511435 -51 27023090407965184;-60767276284123 -50 27023090\
    407964736;-95157307914751 -51 27023090407964680;-53423424762655 -51 27023090407964673;-160\
    313767659757 -51 27023090403770432;-4966656369699 -51 27023090403770376;-1333147907863 -5\
    1 27023090351374336;5884219396959 -49 27023090351345664;4201906835649 -50 2702309035134208\
    0;-10705883232267 -50 27023090347180032;-669092872759 -51 27023090347151360;3369439040483\
    1 -51 27023090347147776;-22262404155935 -51 27023090347147328;11625325612465 -49 270230903\
    47147272;-10047794344007 -49 27023090347147265;-10886662127803 -51 27023090342985728;49981\
    07846935 -50 27023090342957056;-3335801509555 -48 27023090342953472;-1342379298673 -51 270\
    23090340888576;895863958453 -48 27023090340859904;-3469687638029 -49 27023090340856320;114\
    21597134475 -49 27023090340855872;51192485976301 -51 27023090340855816;41872936937203 -51 \
    27023090340855809;-102121580991 -48 27023090336694272;-49473225389 -45 27023090336665600;-\
    41768212479737 -51 27023090336662016;18319186410373 -50 27023090336661568;61670161529351 -\
    51 27023090336661512;21210257212957 -49 27023090336661505;-1561012074605 -50 2702309033459\
    7120;117916075403 -44 27023090334568448;4983408712283 -51 27023090334564864;2465687173953 \
    -51 27023090284265472;-5866399956147 -50 27023090284236800;1313307702081 -51 2702309028423\
    3216;18226249059921 -50 27023090284232768;-43398222781613 -51 27023090284232712;-196119766\
    1639 -51 27023090280071168;-2127989450797 -50 27023090280042496;2595716867979 -51 27023090\
    280038912;36119686865039 -50 27023090280038464;-3462907622297 -49 27023090280038408;-12181\
    0011414345 -51 27023090280038401;-4975690295703 -51 27023090275876864;-8827725380755 -51 2\
    7023090275848192;-7381176628355 -51 27023090275844608;36603171868415 -50 27023090275844160\
    \x3b16669236687307 -49 27023090275844104;-45194567412771 -51 27023090275844097;-5568178549\
    543 -50 27023090273779712;-33796306637081 -51 27023090273751040;-27844900936553 -51 270230\
    90273747456;6498705032891 -49 27023090273747008;14413089692721 -50 27023090273746952;46248\
    891052295 -51 27023090273746945;-6820359193201 -51 27023090269585408;-6448069286983 -51 27\
    023090269556736;-837852154811 -50 27023090269553152;103237084973821 -51 27023090269552704;\
    1723159411549 -46 27023090269552648;37874094813075 -50 27023090269552641;3923045212589 -5\
    0 27023090267488256;21147073069729 -51 27023090267459584;17518107786253 -51 27023090267456\
    000;-12816930828587 -51 27023090267455552;998303714847 -50 27023090267455496;-247188363541\
    19 -50 27023090267455489;8984971226041 -51 27023090265391104;-4164159798635 -50 2702309026\
    5362432;1461061910761 -49 27023090265358848;5246948786429 -50 27023090265358400;2601184179\
    4421 -51 27023090265358344;-46186088000353 -51 27023090265358337;-5172806174485 -50 270230\
    88740761600;763756972059 -51 27023088740728896;-19130618568099 -50 27023088606543872;11722\
    747184161 -49 27023088606515200;-38086922184733 -51 27023088606511616;-23971489056589 -51 \
    27023088606511168;-4125151421171 -48 27023088606511112;-26709819098887 -50 270230886065111\
    05;-65422484410565 -50 27023088606511104;-33371790121435 -51 27023088602349568;-3467184453\
    1459 -48 27023088602320896;-43377961652833 -50 27023088602317312;-6972670788823 -47 270230\
    88602316808;113437685857 -42 27023088602316801;-346988773840205 -51 27023088602316800;2896\
    5337772167 -51 27023088472326144;-27463196650623 -51 27023088472297472;-12815968276847 -5\
    0 27023088472293888;34732779912647 -51 27023088472293440;6711322285773 -50 270230884722933\
    84;672229515985 -47 27023088472293377;-64855003228709 -51 27023088472293376;-4427057444165\
    01 -52 27023088468131840;-96804872033671 -49 27023088468103168;-122934108991145 -51 270230\
    88468099584;34668722134617 -52 27023088468099136;-93857820377739 -51 27023088468099080;732\
    44321373307 -51 27023088468099073;-14725297205707 -49 27023088468099072;-13884725914317 -5\
    0 27023088463937536;-64856323141849 -51 27023088463908864;-104084257700121 -51 27023088463\
    905280;-7512039413917 -50 27023088463904832;-53098515519925 -51 27023088463904776;-1132951\
    8070641 -51 27023088463904769;3614222366629 -50 27023088463904768;141223783116849 -51 2702\
    3088405217280;-42376857841933 -50 27023088405188608;-18877219870167 -51 27023088405185024;\
    2445512117355 -50 27023088405184576;88716465782699 -50 27023088405184520;23424056123329 -5\
    1 27023088405184513;-28189170273475 -51 27023088405184512;-568266484428485 -52 27023088401\
    022976;-50392502101653 -51 27023088400994304;-32705791516727 -50 27023088400990720;-377236\
    60112825 -52 27023088400990272;214556916005735 -51 27023088400990216;148544577193921 -50 2\
    7023088400990209;-142160513068363 -49 27023088400990208;-83885264227351 -51 27023088396828\
    672;3808460302739 -49 27023088396800000;-74632556604949 -50 27023088396796416;-21477227412\
    13 -50 27023088396795968;-96312456366645 -51 27023088396795912;122767899227901 -51 2702308\
    8396795905;-56778422902347 -51 27023088396795904;-12928339822461 -47 27023088394731520;203\
    683628281 -51 27023088394702848;-95325861156817 -51 27023088394699264;8297696147645 -51 27\
    023088394698760;85795842753899 -51 27023088394698753;-5934004040665 -51 27023088394698752;\
    4132048937647 -49 27023088270999552;-14372067258857 -51 27023088270966848;-85717761566347 \
    -51 27023088266805248;-14553019013779 -51 27023088266776576;-6333309500527 -49 27023088266\
    772992;859577273035 -49 27023088266772544;21101233772453 -50 27023088266772488;-4104494504\
    0239 -50 27023088266772481;-169351878546931 -50 27023088266772480;48481424075239 -51 27023\
    088262610944;-10798968581789 -50 27023088262582272;38877078737117 -51 27023088262578688;-2\
    119582366669 -50 27023088262578240;49092428217819 -51 27023088262578184;18811834092187 -5\
    0 27023088262578177;68904730345983 -51 27023088262578176;201283040910117 -51 2702308826051\
    3792;-130550558396081 -51 27023088260485120;35633213730051 -51 27023088260481536;143260613\
    9763 -47 27023088260481088;97334834246459 -51 27023088260481032;4190974662607 -49 27023088\
    260481025;-41949132391621 -49 27023088260481024;8252153700415 -51 27023088256319488;-42906\
    11291919 -49 27023088256286784;-16682933123671 -49 27023088203890688;-45048546481433 -51 2\
    7023088203862016;-14198856174697 -49 27023088203858432;29667703252469 -51 2702308820385798\
    4;73287432016851 -51 27023088203857928;-26097965655859 -50 27023088203857921;-654774849792\
    37 -50 27023088203857920;-263562705066681 -51 27023088199696384;-108083705651343 -51 27023\
    088199667712;-45624567680143 -49 27023088199664128;38370886008475 -52 27023088199663680;-5\
    366272395393 -47 27023088199663624;115492816922267 -50 27023088199663617;45441389644869 -5\
    1 27023088199663616;-237731115391101 -51 27023088195502080;-8409953008935 -47 270230881954\
    73408;-108272964842857 -50 27023088195469824;-18803685038795 -50 27023088195469376;6735888\
    5052669 -51 27023088195469320;594252126071 -51 27023088195469313;-889022769619 -44 2702308\
    8195469312;-114321657433609 -49 27023088193404928;-46302975695183 -50 27023088193376256;-9\
    9437555956861 -50 27023088193372672;-254930681039 -47 27023088193372224;-185533067299225 -\
    51 27023088193372168;32092297088805 -49 27023088193372161;12648594751605 -50 2702308819337\
    2160;-23964132513 -44 27023088189210624;-43798701022455 -51 27023088189181952;-41345251087\
    77 -47 27023088189178368;2340939902797 -50 27023088189177920;16176024032299 -51 2702308818\
    9177864;-7893842952561 -51 27023088189177857;-62656669536871 -50 27023088189177856;-364189\
    588449871 -51 27023088187113472;-115923362073741 -51 27023088187084800;-199239974397019 -5\
    1 27023088187081216;7320351596565 -51 27023088187080768;97767367381297 -51 270230881870807\
    12;-1371411930203 -51 27023088187080705;-71329649558017 -49 27023088187080704;729090999603\
    63 -51 27023086257701376;-76605168112657 -51 27023086257700928;-45093499802961 -49 2702308\
    6257700872;-194857411480489 -51 27023086257700865;4703279551439 -46 27023086253506624;-779\
    70634123889 -51 27023086253506561;9373028961667 -47 27023086247215616;29649758123133 -51 2\
    7023086247215112;-327679784078059 -51 27023086247215105;-2072905989405 -49 270230861234832\
    00;39581806988295 -51 27023086123483144;-32711641326481 -49 27023086119289344;241969866455\
    489 -50 27023086119288896;-32298992315697 -49 27023086119288840;-73299050932053 -51 270230\
    86119288833;10692171770061 -49 27023086115094592;-3848966114947 -50 27023086115094529;1171\
    68483486331 -51 27023086112997888;-57965353159453 -50 27023086112997440;133965009592637 -5\
    1 27023086112997384;-200277482390331 -51 27023086112997377;-28761243916307 -50 27023086108\
    803136;-11673395023347 -50 27023086108803080;-49056250913449 -51 27023085989265472;-118080\
    448708897 -51 27023085989265409;153724985901611 -51 27023085978780160;-6700957222605 -48 2\
    7023085978779712;-246936312249651 -51 27023085978779656;-235348660480609 -51 2702308597877\
    9649;76795739491421 -51 27023085974585856;2817003332179 -51 27023085974585408;737289072029\
    3 -51 27023085974585352;9421907998923 -48 27023085974585345;15164134151567 -50 27023085970\
    391104;-45760992600853 -49 27023085970391041;13061405906451 -50 27023084445765632;23015575\
    8014675 -51 27023084445761600;139306787569 -46 27023084445761537;87367362865533 -51 270230\
    84445761536;125571702960503 -51 27023084110249984;-10720131142919 -47 27023084110221312;25\
    2568437991835 -51 27023084110217728;203634366867723 -51 27023084110217280;9780339163571 -4\
    9 27023084110217224;106700888327511 -51 27023084110217217;-68456686478983 -50 270230841102\
    17216;-1716368620001569 -51 27023084106027008;-385090068046567 -51 27023084106022976;91479\
    361720075 -51 27023084106022913;428467727276257 -50 27023084106022912;-5646374241723 -51 2\
    7023084099764224;99762745306693 -51 27023084099735552;-140125006192027 -51 270230840997319\
    68;42619320390571 -50 27023084099731520;36550824951639 -50 27023084099731457;1713842943615\
    77 -50 27023084099731456;-23998294431149 -50 27023083976032256;-36555902440539 -50 2702308\
    3976003584;144118426418311 -51 27023083976000000;435836085634735 -51 27023083975999552;124\
    61356735155 -47 27023083975999496;45332846628287 -51 27023083975999489;409519209062701 -5\
    1 27023083975999488;-838456872834493 -51 27023083971837952;82644266753865 -51 270230839718\
    09280;-49888784050947 -49 27023083971805696;141362292445461 -50 27023083971805248;39194807\
    253925 -50 27023083971805192;-6962129296031 -51 27023083971805185;-277495990500105 -49 270\
    23083971805184;-149425914691135 -51 27023083967614976;176538540614903 -50 2702308396761094\
    4;35052415035527 -50 27023083967610881;47305701998379 -49 27023083967610880;19416323306067\
    7 -50 27023083965546496;96979896772447 -51 27023083965517824;-6543385765339 -48 2702308396\
    5514240;42533284654133 -48 27023083965513792;-1892206116349 -46 27023083965513736;-4801445\
    6210211 -51 27023083965513729;-1128461035466207 -51 27023083965513728;-82388766713997 -50 \
    27023083961352192;-481679735635 -44 27023083961323520;259270650782387 -51 2702308396131993\
    6;-43213390645409 -51 27023083961319488;-56723830222963 -51 27023083961319432;743267013031\
    55 -51 27023083961319425;-116630383197203 -51 27023083961319424;-5042866217071 -51 2702308\
    1958543360;-13634773368847 -51 27023081958539776;2611344020947 -51 27023081952248320;84879\
    73949061 -51 27023081694302208;2482376157967 -49 27023081694298624;-19187995383479 -51 270\
    23081683845120;-3284002014337 -50 27023081683816448;-363432255761 -48 27023081683812864;-4\
    0793587000793 -51 27023081677553664;32997039751031 -51 27023081677521408;-10481443208881 -\
    50 27023081675427840;-1546898269547 -51 27023081675424256;38838057751 -52 2702303921438720\
    8;9785287748471 -50 27023039210192904;-2164409290217 -51 27023039008866368;200027957421 -4\
    5 27023039008866312;4160177782197 -49 27023039002574856;-4004628790365 -52 270230387446292\
    48;55862993113317 -52 27023038744625216;-3150985771637 -51 27023038744625160;-14388287116\
    9 -48 27023038740434944;12026143892109 -52 27023038740430912;19352490959527 -52 2702303874\
    0430856;4936435089683 -52 27023038734143488;2936626107743 -51 27023038734139456;1890662605\
    7995 -52 27023038734139400;16786254462537 -50 27023038732042304;-14202585726089 -52 270230\
    38732042248;-32720909085591 -52 27023038727848448;-8119423431341 -52 27023038727847944;121\
    0979854799 -47 27023038725754880;-2057481331071 -52 27023038725750848;8546148442691 -50 27\
    023038725750792;9875958555267 -51 27023022168735808;-71495346212987 -52 27023022034518080;\
    676088479835 -50 27023022034518024;28266735642981 -51 27023022030323776;546479047598485 -5\
    2 27023022030323720;156077685319573 -51 27023022030323713;41710905247353 -50 2702302183319\
    1488;-9852673819 -49 27023021833191432;2832257603627 -52 27023021828997184;12819716247875\
    5 -51 27023021828997128;-65387316987829 -50 27023021828997121;63163100562889 -52 270230218\
    22705672;115741962427285 -50 27023021822705665;29180445886581 -50 27023021631865344;377973\
    8297317 -49 27023021631864896;12801831368885 -51 27023021631864840;-19073266049119 -52 270\
    23021627671040;-26483568431273 -50 27023021627670592;195537350712939 -51 27023021627670536\
    \x3b-72248319415131 -50 27023021627670529;-118911799308851 -51 27023021621379584;898753999\
    95343 -51 27023021621379136;1196304539 -38 27023021621379080;294675860349881 -51 270230216\
    21379073;45833991772491 -50 27023021617184832;144432061152339 -51 27023021617184776;381163\
    218990379 -52 27023021617184769;-35770565273817 -50 27023021615088128;-20911406715765 -51 \
    27023021615087680;5340152732399 -51 27023021615087624;15157084415301 -50 27023021564756032\
    \x3b-394288431197 -51 27023021564755976;-29370564428563 -51 27023021560561728;421234702456\
    25 -49 27023021560561672;19966658406403 -50 27023021560561665;-5058625304495 -49 270230215\
    54270272;-3972268566015 -50 27023021554270216;-25660618945677 -49 27023021554270209;133401\
    162231983 -51 27023021547979264;-8096906906913 -50 27023021547978816;64899791212779 -50 27\
    023021547978760;-84065114563953 -50 27023021547978753;2977707697849 -47 27023021545881664;\
    316071127389633 -52 27023021545881608;246457111867433 -52 27023021545881601;-1181847550458\
    71 -51 27023013444616192;-537857719960237 -51 27023013444583936;-178141195707713 -51 27023\
    013444583432;-1215032471433191 -51 27023013444583424;12973335917579 -50 27023013440421888;\
    -180401009494267 -50 27023013440393216;-38257743070147 -51 27023013440389632;4171205368274\
    7 -51 27023013440389184;-190472998471033 -50 27023013440389128;-1003536693018265 -51 27023\
    013440389120;-45317121298853 -51 27023013239095296;132027463639139 -51 27023013239066624;-\
    29288489611743 -51 27023013239063040;37294757412757 -50 27023013239062592;-75020867151805 \
    -49 27023013239062536;-120830176981613 -49 27023013239062528;-147330572064773 -51 27023012\
    974854144;-30121849029191 -49 27023012974825472;-132374074035439 -51 27023012974821888;-17\
    653024207219 -51 27023012974821440;36701058395639 -51 27023012974821384;38980212998729 -5\
    1 27023012974821376;8885462194845 -51 27023012970659840;461838274767851 -51 27023012970631\
    168;-11102906471577 -47 27023012970627584;3540612271823 -51 27023012970627136;-10859110520\
    4467 -50 27023012970627080;181706968971033 -50 27023012970627072;-31219827652781 -50 27023\
    012964368384;94395048751915 -51 27023012964339712;27460196850931 -50 27023012964336128;-32\
    480853765535 -50 27023012964335680;-47436565657175 -50 27023012964335624;10493935156275 -4\
    7 27023012964335616;-125662360072351 -51 27023012958076928"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-42658222704979 -49 27023012958\
    044672;39531630820879 -51 27023012958044168;-43080297923687 -49 27023012958044160;-3026932\
    6902895 -51 27023012955979776;35092559063051 -50 27023012955951104;-40410969097061 -51 270\
    23012955947520;12313978292309 -51 27023012955947072;-125965318367291 -51 27023012955947016\
    \x3b64972472090219 -51 27023012955947008;-1189518414729 -48 27022970354405376;371983450083\
    5 -51 27022970354401344;40905606545 -51 27022970352304640;-4770047681843 -51 2702297021808\
    6912;351365161803 -51 27022970218086464;6504283884277 -51 27022970215989312;3811270570743 \
    -51 27022970213892160;-2333706165555 -50 27022970025152512;9971904443043 -51 2702297002514\
    8480;-11689370953711 -50 27022970016763904;-1265253023037 -51 27022970016760320;-116098955\
    9897 -51 27022970016759872;2199433176347 -51 27022970012569600;23854929095191 -51 27022970\
    012565568;-37005530754537 -51 27022970008371712;1702377235735 -48 27022970008371264;-88012\
    2899815 -50 27022970006278144;-708726931713 -48 27022970006274112;-31641069085577 -51 2702\
    2961837867072;-8059487401607 -49 27022961837867009;25464662664759 -50 27022961831575616;-4\
    0639659189803 -50 27022961831575553;3820702304451 -51 27022961764470784;2382081222999 -51 \
    27022961764467200;-22975349623759 -51 27022961764466752;20089952825015 -50 270229617644666\
    89;7434241484233 -51 27022961762370048;-1227611653737 -48 27022961630253056;787048836561 -\
    50 27022961630249472;-13381363510947 -49 27022961630249024;324866201006633 -51 27022961630\
    248968;72799978759855 -50 27022961630248961;5670698933529 -49 27022961628152320;-656261405\
    1307 -51 27022961628151872;-40792990452661 -51 27022961628151816;-7385487492023 -50 270229\
    61628151809;-5937666956093 -51 27022961626055168;-18155192300683 -51 27022961626054720;-54\
    551876716757 -51 27022961626054657;10682379701945 -51 27022961623958016;-20724034165279 -5\
    1 27022961623957568;-68450763265023 -51 27022961623957512;1707351370579 -48 27022961435217\
    920;-349160533007 -48 27022961435214336;-17741232940777 -50 27022961435213888"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 3192).take 259) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows).drop 120).take 259 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 120 259 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 14726).take 376) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows).drop 390).take 376 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 390 376 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 635
    (certificateNumeral% "140890550666890224249315685117487106283812904563535125352416523660335\
    0336708841524106759621712896177467644763679563899471940997455205980652049748758171292040\
    3278150289660373738198640372898878844462349932863810383019126687846686805487144290026650\
    299305753271000896035924404705957540729588952370194429960869121")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 3192).take 259)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 14726).take 376) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15942896666181 -48 27022961435213825\
    \x3b6076798963543 -51 27022961428926464;1363269471811 -47 27022961428922880;-3557500578914\
    3 -51 27022961428922432;12650893362265 -51 27022961428922369;-1976250525877 -48 2702296142\
    6829312;-2415452721473 -49 27022961426825728;-632173309379 -49 27022961426825280;-79207776\
    0165 -51 27022961426825217;-919627472057 -46 27022961422635008;7615379484253 -51 270229614\
    22631424;-6539586550097 -48 27022961422630976;155585864147425 -51 27022961422630920;126390\
    140884651 -51 27022961422630913;8833374142221 -51 27022961418437120;-32832008414641 -51 27\
    022961418436672;-54132475637829 -51 27022961418436609;-14021496327707 -51 2702296141634355\
    2;-1290760183147 -49 27022961416339968;-2161095895837 -49 27022961416339520;-827532288157\
    1 -49 27022961416339457;25323800580631 -52 27022957744226368;3977491341793 -47 27022957475\
    791360;254416276407 -51 27022957475790912;28443016038889 -51 27022957475790849;21754716906\
    903 -51 27022957469499456;93772829810981 -51 27022957469499393;192874945215233 -52 2702295\
    7467402752;48309295842637 -52 27022957467402304;-4453752961783 -47 27022957467402241;56272\
    256784847 -51 27022957341573184;-60283123872165 -51 27022957341573128;-8455949445907 -50 2\
    7022957341573121;-3231921647843 -50 27022957333185024;99926706366801 -52 27022957333184576\
    \x3b9705747651103 -50 27022957333184520;7464125003741 -49 27022957333184513;-490101250307 \
    -49 27022957331087424;-14226625677613 -48 27022957331087361;-8572459454437 -51 27022957328\
    990272;-180343611790251 -51 27022957328990216;12951650186469 -50 27022957140246592;-283728\
    02756369 -51 27022957140246529;-8374836994447 -50 27022957131858432;33623268563319 -51 270\
    22957131857984;-86957433521951 -51 27022957131857921;-41178218942605 -51 27022957127663680\
    \x3b1954799017667 -45 27022957127663624;86334670113941 -51 27022957127663617;3111339628594\
    5 -51 27022957121372224;-48120627402291 -51 27022957121372161;46231543055599 -52 270221457\
    20684544;35062085258661 -51 27022145720680512;22689677870181 -50 27022145720680456;3334030\
    0242629 -52 27022145718587392;30976139709105 -51 27022145718583808;-5362448095883 -50 2702\
    2145651478528;-326785652255 -45 27022145651474944;-19266841993667 -51 27022145651474440;36\
    606761645643 -52 27022145649381376;60200372723311 -52 27022145649377288;-1296524566859 -5\
    1 27022145452249088;48125311355691 -51 27022145452245504;500113260543 -46 2702214545224505\
    6;4620739801535 -50 27022145452245000;-1117446430007 -51 27022145450151936;7133541505347 -\
    50 27022145450148352;-801536306117 -51 27022145448054784;-1610204712519 -48 27022145448051\
    200;-16694789142455 -51 27022145448050696;29410562973971 -51 27022145443860480;87344796142\
    37 -50 27022145443856448;7014511675993 -50 27022145443856392;33033615822247 -52 2702214544\
    1763328;30310766184389 -51 27022145441759744;-857926203595 -47 27022145383043072;106903844\
    02325 -50 27022145383039488;30349685477263 -51 27022145383038984;12126286450619 -51 270221\
    45380945920;-9244612363047 -51 27022145380941832;24896727571055 -51 27022145374654464;1551\
    1924105135 -51 27022145374650880;4826295414229 -51 27022145374650376;7593615712811 -49 270\
    22145372557312;34812058630571 -52 27022145372553224;1717694579007579 -52 27022143573200896\
    \x3b178512474337147 -52 27022143573196801;430001320231411 -51 27022143571103744;9466272516\
    8355 -51 27022143571099649;-65883339255687 -51 27022143503994880;5503256646891 -47 2702214\
    3503990785;522853469243703 -52 27022143501897728;75319842635895 -51 27022143501893633;4927\
    3804324947 -46 27022143304765440;52235511883025 -50 27022143304761345;154013241499419 -49 \
    27022143302668288;-35629565655211 -50 27022143302664193;240365114329731 -51 27022143300571\
    136;131026179610083 -51 27022143300567041;884688083781503 -51 27022143296376832;2382370151\
    3033 -49 27022143296372737;625477036072337 -52 27022143294279680;139890221539273 -52 27022\
    143294275585;2782662943241 -50 27022128475803648;-8002801324875 -49 27022128475799616;1465\
    4204735387 -51 27022128475799553;2356669828607 -50 27022128469512192;6731068530519 -51 270\
    22128469508160;94273359356029 -52 27022128469508104;19715555415757 -51 27022128469508097;1\
    911523110441 -49 27022128274505728;7604627132307 -51 27022128274477056;67055165761821 -51 \
    27022128274473472;-18546372544531 -51 27022128274473024;-6348567216709 -51 270221282744729\
    68;3778462366143 -48 27022128274472961;-837322666609 -48 27022128272379904;-7494635002075 \
    -51 27022128272375872;3060941434371 -48 27022128272375809;3382905094065 -51 27022128270282\
    752;-6290763950011 -48 27022128270279168;7348707090413 -50 27022128268214272;143766445148\
    7 -50 27022128268185600;23637797759829 -51 27022128268182016;68126226981603 -51 2702212826\
    8181568;-1805751631179 -51 27022128268181512;-791266919013 -49 27022128268181505;379431777\
    5387 -50 27022128264019968;-3319675027949 -50 27022128263991296;-20355581737563 -50 270221\
    28263987264;21760526084167 -50 27022128263987208;23725724260489 -51 27022128263987201;4496\
    980731081 -51 27022128261922816;7129224472485 -51 27022128261894144;-14443396523491 -50 27\
    022128261890560;-2423230422459 -51 27022128201105408;-3205722552635 -50 27022128201076736;\
    -26900597522099 -51 27022128201072704;4301196386035 -48 27022128201072648;-10207490987 -5\
    0 27022128201072641;24152221499255 -51 27022128194813952;-1536628674655 -47 27022128194785\
    280;34491264764453 -51 27022128194781696;28971599082137 -51 27022128194781248;47429832054\
    3 -51 27022128194781192;3612076990661 -49 27022128194781185;-9370369523021 -50 27022128192\
    688128;6361037139617 -51 27022128192684096;8045379378943 -49 27022128192684033;17912360741\
    4657 -49 27022126328320000;-150149699627427 -51 27022126328315968;-16270493749575 -45 2702\
    2126328315905;212198095366711 -50 27022126328315904;196061679460607 -49 27022126322057216;\
    132972689064309 -50 27022126322028544;41598736840983 -48 27022126322024512;84736812600095 \
    -51 27022126322024456;-233140796265519 -51 27022126322024449;9094903198085 -51 27022126322\
    024448;661337206507639 -51 27022126127022080;-468676790676169 -51 27022126126993408;174236\
    939867565 -51 27022126126989824;85558121316151 -50 27022126126989376;-935659569216281 -51 \
    27022126126989320;-200398110519985 -49 27022126126989313;-1534599607612269 -51 27022126126\
    989312;170247251822095 -51 27022126124896256;17197875320683 -47 27022126124892224;-1508431\
    84560227 -50 27022126124892161;171329203714891 -49 27022126124892160;257129040828211 -51 2\
    7022126122799104;227838803875151 -51 27022126122795520;-177592682482265 -50 27022126122795\
    009;279265440154935 -50 27022126122795008;-256405813738883 -50 27022126120730624;556865667\
    941169 -51 27022126120701952;109614773392575 -49 27022126120698368;-13643048450905 -50 270\
    22126120697920;-470823530510631 -50 27022126120697864;-181126868754421 -49 270221261206978\
    57;-731566424950935 -51 27022126120697856;139142169952053 -51 27022126116536320;4569376092\
    7227 -50 27022126116507648;140478204361751 -50 27022126116503616;-5001385003663 -49 270221\
    26116503560;-15195642791097 -48 27022126116503553;531415007862343 -51 27022126116503552;52\
    368889179939 -50 27022126114439168;16573861837123 -49 27022126114410496;395859702551445 -5\
    1 27022126114406912;-138825981231567 -51 27022126114406408;-69146894079635 -51 27022126114\
    406401;776092661402665 -51 27022126114406400;6729566658313 -51 27021870842777600;611030067\
    4803 -51 27021870842773568;9999850498085 -51 27021870840680448;-1663142689609 -48 27021870\
    840676864;37824052204103 -51 27021870706462720;225364552621 -46 27021870706459136;34045306\
    46469 -50 27021870706458688;-306415064205 -46 27021870704365568;-6263764401827 -49 2702187\
    0704361536;9836057648423 -51 27021870702268416;-155885562353 -50 27021870702264384;8164126\
    559 -50 27021870574342144;19150826875583 -51 27021870574338560;-7071166791795 -51 27021870\
    574338112;16653244145 -44 27021870572244992;566218999021 -49 27021870572241408;-1537155215\
    3017 -51 27021870568050688;3398783719311 -49 27021870568047104;-3244344222661 -51 27021870\
    568046656;-1978334424459 -50 27021870565953536;-3945970727027 -50 27021870565949504;107275\
    10916843 -51 27021870563856384;4081035063567 -50 27021870563852800;-12188674939689 -51 270\
    21870505136128;-11423395893827 -51 27021870505132544;32073715476621 -51 27021870505132096;\
    -16550920015449 -51 27021870500941824;3563304002925 -49 27021870500937792;16556456456487 -\
    51 27021870496747520;41175828872605 -51 27021870496743936;-1831357850373 -51 2702187049674\
    3488;-309280365401 -49 27021870494650368;5809761679727 -50 27021870494646336;-401786397812\
    33 -49 27021868695293952;31713311296191 -51 27021868695289857;-228121018706495 -51 2702186\
    8693196800;3118898105727 -46 27021868693192705;-139172681391175 -49 27021868558979072;1002\
    40123379857 -50 27021868558974984;77539032948335 -51 27021868558974977;-86354173595077 -5\
    1 27021868556881920;-1533999821359 -46 27021868556877825;40179855233633 -51 27021868554784\
    768;18230960747999 -49 27021868554780680;-220692904850037 -50 27021868426858496;-218785210\
    867019 -51 27021868426854401;-251622180388077 -50 27021868424761344;5219328574041 -46 2702\
    1868424757249;-72163160505447 -48 27021868420567040;164474157938121 -50 27021868420562952;\
    110623966297493 -51 27021868420562945;-68879291394363 -49 27021868418469888;-636855184497 \
    -51 27021868418465793;-141300273132983 -50 27021868416372736;-3278172318139 -49 2702186841\
    6368641;44716795232429 -52 27021862319980544;25474748825795 -51 27021862319948288;18777742\
    088139 -50 27021862319947840;-128323179660005 -51 27021862319947777;2926452804811 -51 2702\
    1862252871680;8685886931751 -51 27021862252843008;-4642399262101 -49 27021862252839424;758\
    2195013745 -49 27021862252838976;48267993466169 -51 27021862252838913;46817199515459 -52 2\
    7021862250774528;11221480217653 -51 27021862250745856;38972442251103 -52 27021862250742272\
    \x3b21076876376217 -51 27021862118653952;18104881254687 -51 27021862118625280;-12284585842\
    537 -51 27021862118621696;-6674204957941 -50 27021862118621248;20352452068901 -51 27021862\
    118621192;51786263955861 -50 27021862118621185;-11004877378111 -51 27021862116556800;20157\
    582402817 -51 27021862116528128;-23494375368579 -51 27021862116524544;12214844685955 -49 2\
    7021862116524096;5529504658139 -51 27021862116524040;40918062789971 -51 27021862116524033;\
    15265809498223 -51 27021862114459648;9026492089449 -51 27021862114430976;74736589550959 -5\
    2 27021862114427392;-28167111211561 -51 27021862114426944;-53423424762655 -51 270218621144\
    26881;-2026397644427 -51 27021862112333824;4124490893973 -49 27021862112330240;11006095016\
    49 -48 27021862112329792;-12935255206933 -49 27021862112329736;22867350529043 -51 27021861\
    984436224;-7957535066207 -51 27021861984407552;53583118455385 -51 27021861984403968;282184\
    66567259 -51 27021861984403520;-10047794344007 -49 27021861984403457;8652193642453 -51 270\
    21861982339072;-6098180874593 -50 27021861982310400;-24268164205885 -51 27021861982306816;\
    8361826294973 -51 27021861978144768;-10669595843049 -51 27021861978116096;-11249082671841\
    3 -51 27021861978112512;83056949992999 -51 27021861978112064;41872936937203 -51 2702186197\
    8112008;21210257212957 -49 27021861978112001;42358889649931 -52 27021861973950464;17135814\
    942291 -50 27021861973921792;95689619401591 -52 27021861973918208;7229593338675 -51 270218\
    61917327360;3879964352725 -51 27021861917298688;8537288264289 -49 27021861917295104;566131\
    78652631 -51 27021861917294656;-121810011414345 -51 27021861917294593;-379484619765 -47 27\
    021861915230208;12072673641751 -51 27021861915201536;-23358169420795 -50 27021861915197952\
    \x3b31236193365089 -51 27021861915197504;-45194567412771 -51 27021861915197441;21379737389\
    717 -51 27021861911035904;17954023914231 -50 27021861911007232;37150203216989 -51 27021861\
    911003648;54289988075853 -50 27021861911003200;46248891052295 -51 27021861911003144;378740\
    94813075 -50 27021861911003137;12559504000949 -51 27021861906841600;6586501117269 -51 2702\
    1861906812928;-29919700254033 -51 27021861906809344;2442376609271 -48 27021861906808896;-2\
    4718836354119 -50 27021861906808833;63849084648109 -52 27021861904744448;123267871163 -47 \
    27021861904715776;65526963415949 -52 27021861904712192;44729506166953 -51 2702186190471174\
    4;-46186088000353 -51 27021861904711681;107326096439187 -50 27021860172496896;-10488552456\
    2413 -50 27021860172468224;-88766469565703 -51 27021860172464640;17646891935395 -49 270218\
    60172464192;39041699828631 -51 27021860172464129;-706653686468553 -51 27021860172464128;-7\
    972305767927 -48 27021860105388032;-43032575776985 -51 27021860105359360;47743282490889 -5\
    1 27021860105355776;88139283607905 -51 27021860105355328;125376259823571 -50 2702186010535\
    5265;364797757862097 -51 27021860105355264;-60365579608619 -50 27021860103290880;112108992\
    862297 -51 27021860103262208;-38599354586045 -49 27021860103258624;128293632109313 -52 270\
    21860103258176;-2861327409603 -49 27021860103258113;-98356878157377 -51 27021860103258112;\
    -770171268335381 -51 27021859971170304;17754642132119 -49 27021859971141632;7907334502299 \
    -46 27021859971138048;13456937030585 -50 27021859971137600;-785214418090999 -51 2702185997\
    1137544;-426656841444885 -51 27021859971137537;-138374646153421 -49 27021859971137536;5602\
    3011449953 -50 27021859969073152;-24554064369853 -50 27021859969044480;-163570244334445 -5\
    1 27021859969040896;11106255416895 -51 27021859969040448;134846988372973 -49 2702185996904\
    0392;32298399653091 -51 27021859969040385;294359154632845 -50 27021859969040384;1391273501\
    38123 -49 27021859966976000;-382086818964199 -51 27021859966947328;-42478433841819 -51 270\
    21859966943744;208906602231113 -50 27021859966943296;82765440507643 -51 27021859966943233;\
    -759954618963223 -51 27021859966943232;26101934233599 -51 27021859964878848;26701896960904\
    3 -51 27021859964850176;-147503331514881 -51 27021859964846592;2844381660151 -51 270218599\
    64846144;337312349571917 -51 27021859964846088;4875994651953 -51 27021859964846080;-138982\
    675153421 -50 27021859836952576;22257444707511 -51 27021859836923904;33580158748105 -51 27\
    021859836920320;-18058078605299 -49 27021859836919872;94967221011709 -49 27021859836919809\
    \x3b146698079662201 -51 27021859836919808;-125118291365597 -50 27021859834855424;-65056151\
    921167 -51 27021859834826752;-217605969466717 -51 27021859834823168;19819533602165 -51 270\
    21859834822720;312608285961423 -51 27021859834822657;-141385409043857 -50 2702185983482265\
    6;74794493889257 -50 27021859830661120;19566175134187 -50 27021859830632448;-5378493537502\
    9 -49 27021859830628864;-208337190551819 -51 27021859830628416;22235070782721 -47 27021859\
    830628360;-8207349823371 -50 27021859830628353;-335998812432879 -51 27021859830628352;-701\
    303610901481 -52 27021859826466816;46277648097937 -51 27021859826438144;-207231873433413 -\
    51 27021859826434560;22836241771987 -50 27021859826434112;9867532619493 -47 27021859826434\
    049;-258926471638981 -50 27021859826434048;-69851109386167 -50 27021857821556744;411883911\
    69639 -51 27021857821556737;19730969830399 -50 27021857819459648;-76281333042029 -51 27021\
    857819459585;29649758123133 -51 27021857817362496;-224665897985503 -51 27021857817362440;-\
    165028760874755 -51 27021857616035904;-22492083933485 -51 27021857616035848;3311949404102\
    5 -50 27021857616035841;-45648406944535 -50 27021857609744385;37083720712153 -52 270217334\
    01723392;7338969054887 -49 27021733200396800;44326706529633 -52 27021733196202496;41601777\
    82197 -49 27021733194105344;-4639461178011 -50 27021733066182656;2287425306211 -50 2702173\
    3066179072;-887422681563 -48 27021733059891200;5038059539277 -51 27021733059887616;-749675\
    010165 -49 27021733057790464;5174882745471 -49 27021733055696896;32507116955385 -51 270217\
    33055693312;270365130920439 -52 27021729106756096;156077685319573 -51 27021729106755585;16\
    7009587029593 -51 27021728905429504;-65387316987829 -50 27021728905429056;-72248319415131 \
    -50 27021728905428993;6040945234679 -47 27021728901235200;294675860349881 -51 270217289012\
    34696;381163218990379 -52 27021728901234689;63163100562889 -52 27021728899138048;115741962\
    427285 -50 27021728899137600;27131293182985 -49 27021728771211776;19966658406403 -50 27021\
    728771211265;6816194366645 -48 27021728764920320;-25660618945677 -49 27021728764919872;-84\
    065114563953 -50 27021728764919809;203607321328725 -52 27021728760726016;246457111867433 -\
    52 27021728760725505;7918916116737 -51 22520195027304968;-87103555960681 -51 2252019502730\
    4520;2815721596667 -51 22520195027304457;19989376791233 -50 22520195014725696;195938485327\
    85 -51 22520195014725633;-2481531444153 -50 22520195014722112;-5396315348691 -51 225201950\
    14721601;24294446019849 -50 22520195014721545;151928869807961 -52 22520195012628992;910475\
    3079255 -49 22520195012624897;22036430068373 -51 22519095647801856;7438100561221 -50 22519\
    095647797824;701913834045 -51 22519095647797768;-136821647148269 -51 22519095647797761;-15\
    210066308961 -51 22519095647797313;1752743671471 -48 22519095647797249;-830597027643 -47 2\
    2519095645704704;15531644270233 -50 22519095645700672;-3298864755651 -51 22519095645700616\
    \x3b920878667879 -50 22519095645700168;83884647752307 -52 22519095645700104;1402942537941\
    3 -49 22519095645700097;55801316260159 -51 22519095641509952;4701424013799 -51 22519095641\
    509889;24294446019849 -50 22519095641506368;-3247674005125 -48 22519095641505857;756251752\
    4087 -50 22519095641505793;8079019609635 -50 22519095639412800"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "34826672056149 -49 22519095\
    639412744;-7834274859917 -51 22519095639408712;27400629276125 -52 22519095639408648;342991\
    59653661 -51 22519095639408641;-166943980584347 -51 22519095515681280;23449183278419 -51 2\
    2519095515677248;337642628751 -51 22519095515677192;-12698221335705 -51 22519095515677185;\
    -41025535686487 -50 22519095515676744;-5926249152821 -50 22519095515676737;27457428927563 \
    -51 22519095515676680;-42648357356057 -51 22519095515676673;20110994869913 -51 22519095505\
    195520;-26484079424519 -51 22519095505195072;-11186132127269 -51 22519095505195016;-283058\
    2066983 -51 22519095505195009;-5396315348691 -51 22519095505191488;-20755826329059 -51 225\
    19095505191432;-3045849146835 -50 22519095505191425;6273628940999 -49 22519095505190984;83\
    75650044959 -48 22519095505190977;-6502088034897 -51 22519095505190920;-1472950112887 -48 \
    22519095505190913;3329913275407 -49 22519095503097920;6185011333711 -51 22519095503097857;\
    -2481531444153 -50 22519095503094336;-3072898894597 -51 22519095503093825;14941926633163 -\
    50 22519095503093761;363961549199541 -52 22519095501001216;9104753079255 -49 2251909550099\
    7184;-6799711385141 -50 22519095500997121;9306770437261 -51 22519061493583873;-13721924010\
    53 -51 22519061493579848;19018644617297 -51 22519061493579777;4260961402955 -50 2251906148\
    9390080;466242974717 -48 22519061489389569;-3279833743795 -51 22519061489385985;8892116994\
    5309 -52 22519061489385984;8900266307581 -51 22519061489385536;-15785348151077 -51 2251906\
    1489385473;8926214130029 -50 22519061487292424;17485470381651 -50 22519061487288840;-12274\
    950339369 -51 22519061487288328;1360066892735 -48 22519061487288321;-24760866190763 -49 22\
    519061155942912;-10849557860519 -50 22519061155942464;-12625618051823 -50 2251906115594240\
    8;-9891305934689 -51 22519061155942401;14206893500325 -51 22519061155938824;284853300001 -\
    43 22519061155938816;-69024318204105 -51 22519061155938376;-2898940898541 -50 225190611559\
    38369;-53072536862795 -51 22519061155938368"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 3451).take 237) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows).drop 379).take 237 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 379 237
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 15102).take 353) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows).drop 254).take 353 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 254 353 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 590
    (certificateNumeral% "142783370621901596233151587333777206507603024363780056238803829375805\
    1032651973294949387186477731391928046497621697946391598759025577795545928868164807778204\
    1943864454881612727651892174509208183671186560173506372687441291586001543498347178592208\
    937821768070192070942343370451931322742018526331966231120450580")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 3451).take 237)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 15102).take 353) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033
end
end
