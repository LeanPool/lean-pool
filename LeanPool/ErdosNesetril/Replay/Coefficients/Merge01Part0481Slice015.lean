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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0961
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0238Slice002
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge01Part0481Slice015 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice015.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 7680).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice016.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 8192).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice017.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 8704).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 9216).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 9728).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 10240).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 10752).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 11264).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 11776).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 11776).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 12288).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 12288).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 12800).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 12800).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 13312).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 13312).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "17446749117599 -50 2996296;4803096641\
    6295 -51 2996294;4353945027129 -51 2996293;12654653141473 -51 2996291;795744570669 -50 299\
    6290;-704558736593 -49 2996267;-2452924410001 -51 2996265;-1637896898083 -51 2996264;-1360\
    4224564431 -51 2996262;26958604439813 -51 2996261;-7463826639231 -49 2996259;-13749568424\
    1 -45 2996258;1616518388895 -51 2996257;25711763014829 -50 2995371;37239252212817 -51 2995\
    369;128847644538047 -51 2995365;-51376790726009 -51 2995307;-41483400194913 -51 2995305;20\
    74691131031 -51 2995304;869906754055 -51 2995301;-2200501501323 -50 2995299;4624609386276\
    7 -51 2995275;-19287435096267 -51 2995273;37916073965111 -51 2995272;352109634939 -47 2995\
    270;-7642543113441 -47 2995269;-18309617674563 -50 2995267;93389179776033 -51 2995266;8378\
    63555897 -50 2995211;-100776107883961 -51 2995205;-48822289852589 -51 2995203;751201886185\
    07 -51 2995202;4626411775957 -49 2995200;2410127958293 -50 2993515;3473924693473 -50 29933\
    23;-212375019824295 -51 2993321;24573690181687 -48 2993317;78869237512943 -50 2993259;5578\
    1815541203 -51 2993257;136191368050047 -50 2993253;72200019935551 -51 2993195;-43202652601\
    393 -50 2993193;15136124494637 -50 2993192;-15987114459235 -51 2993190;112418216430667 -5\
    1 2993189;51222165529465 -51 2993187;10572234877913 -50 2993185;9181638923279 -49 2993163;\
    -118548481075543 -51 2993157;26503435960891 -51 2993155;-1880021904053 -47 2993153;-167889\
    8476587 -49 2993152;-4924124556091 -50 2932011;196900574955699 -52 2932009;-108985735659 -\
    49 2931979;1622498789105 -50 2931977;55929058213941 -51 2931976;-3683772264011 -50 2931883\
    \x3b-1854936838025 -50 2931881;-12442843127013 -50 2931880;47855019292467 -50 2931877;2055\
    1821973071 -51 2931819;-33044617314229 -51 2931817;14085024690123 -50 2931816;108506808964\
    65 -51 2931813;88886113295719 -52 2931811;-30243940429 -42 2931755;-3439686810409 -47 2931\
    753;-32930411475801 -51 2931752;-99550567395 -45 2931749;-6688807271367 -49 2931747;595609\
    28588401 -52 2931746;-3839810881715 -50 2931745;-6291165993379 -51 2931723;-3259872389465\
    3 -51 2931721;-91071101057 -46 2931720;-5668993952615 -51 2931717;-12577891971157 -51 2931\
    715;1165531562703 -48 2931713;62295662911275 -52 2931712;1283506787809 -49 2927915;5642619\
    636963 -48 2927913;11429652643397 -51 2927883;-4711978143035 -50 2927881;-12615826450053 -\
    50 2927880;-15772238369323 -51 2927787;-26574115549541 -51 2927785;-10664208883559 -51 292\
    7784;-22283872413473 -51 2927723;70088379386251 -51 2927721;3473272839129 -51 2927720;1260\
    9728942891 -50 2927717;2194483451847 -50 2927715;-5888180570553 -49 2927659;1418617307198\
    9 -51 2927657;-22766649785649 -51 2927656;6896834379679 -50 2927653;3819153716165 -48 2927\
    651;27692939911261 -51 2927649;14848100209689 -51 2927627;35107208510281 -51 2927625;-2729\
    5027623435 -51 2927624;2057897235861 -50 2927621;-43152166301649 -51 2927619;-368600653263\
    97 -51 2927617;-4387565590919 -49 2927616;-3214044970607 -50 2616587;-2410473242767 -51 26\
    16584;-11969519586063 -51 2616555;-6737159472891 -50 2616552;4891578826975 -51 2616551;-52\
    07128182667 -51 2616520;9670276977387 -51 2616519;-2991863815203 -50 2616459;-240076795247\
    3 -48 2616456;-3232457006887 -50 2616455;-5107692183829 -51 2616454;21280601230057 -51 261\
    6453;-21304455854349 -51 2616452;3346713345011 -51 2616427;3955379047037 -50 2616424;-1578\
    0479683083 -50 2616423;164380077951 -45 2616422;-44436809119583 -51 2616420;-883268803485 \
    -50 2616419;12963375405809 -51 2616360;3886770600331 -50 2616359;1308455156001 -47 2616356\
    \x3b-7578371057857 -51 2616355;-35347406785303 -51 2616331;-4026234752201 -51 2616328;-126\
    3602930943 -51 2616327;4485173192721 -51 2616326;-5494370390413 -49 2616324;-225415800579 \
    -47 2616323;99327522237 -51 2616321;3132242528083 -50 2616320;-3427996268795 -49 2614539;-\
    11148524004053 -51 2614536;1486157665225 -49 2614475;-7022825347121 -49 2614472;2269741460\
    2847 -51 2614471;20260133046381 -51 2614470;-6002248494359 -51 2614411;-1025597938103 -50 \
    2614408;2137406460071 -51 2614406;-46371747075375 -51 2614405;-18692974516577 -50 2614404;\
    -8309495658847 -51 2614379;-14044332371483 -51 2614376;-9453034096545 -50 2614374;54280411\
    72923 -50 2614372;-365996868831 -46 2614371;634905705295 -50 2614283;10824020339229 -51 26\
    14280;-14807019985397 -51 2614278;-53190984853059 -51 2614276;-3610390270409 -50 2614275;3\
    50054773441 -50 2614272;8445347509909 -51 2612491;-38723432448981 -51 2612488;-31237236894\
    155 -51 2612427;30428136191861 -50 2612424;-11295644305393 -51 2612423;-952240473723 -50 2\
    612422;18918388635113 -51 2612363;56640871536855 -51 2612360;-2672305751653 -51 2612358;68\
    25965720947 -50 2612357;-43862799682621 -51 2612356;8411621934583 -51 2612267;-4060456281\
    9 -50 2612264;-8921312295601 -50 2612263;653446753739 -47 2612262;32878625354169 -51 26122\
    60;-141940666935 -45 2612258;-6541791012197 -51 2612257;-23105099793343 -51 2612235;355779\
    8344109 -50 2612232;-1208613658877 -51 2612230;20346411513151 -51 2612228;14967698285 -47 \
    2612225;-3233566091145 -50 2612224;-33300904988825 -51 2608395;-6467352698565 -49 2608392;\
    6719840710659 -50 2608360;15283604034981 -51 2608331;44907524036033 -51 2608328;-270371065\
    88907 -51 2608327;-6954898251307 -51 2608326;-2164447232383 -50 2608267;-9357992132949 -5\
    0 2608264;30130530118387 -50 2608263;-22322691172349 -50 2608262;17600257440711 -51 260826\
    1;34429339845653 -51 2608260;22974094388859 -51 2608171;6603915599873 -51 2608168;-2374875\
    1889665 -51 2608167;3029686360157 -50 2608166;50765540296947 -51 2608164;-10987007388599 -\
    51 2608161;-17759362297925 -51 2608139;-22363621225747 -51 2608136;-10720978155747 -51 260\
    8135;-5536230065507 -51 2608134;-7316182322307 -51 2608132;-17027597559981 -51 2608129;942\
    7197213679 -50 2608128;5610512673639 -48 2607467;50880284471457 -51 2607371;1598606399552\
    9 -49 2607368;-7362895532107 -51 2607339;14917439391805 -50 2607336;49641715596329 -51 260\
    7335;-3667431559235 -51 2607307;-10722042115383 -50 2607304;-4256964996791 -51 2607303;320\
    24867129855 -51 2607302;-6253378789973 -51 2607243;-1509617052025 -50 2607240;-80408357913\
    57 -51 2607239;6763226795887 -50 2607238;51058948664019 -51 2607237;-1555828198583 -51 260\
    7147;-3392384589053 -50 2607144;678606677303 -47 2607143;834008281143 -49 2607142;-3463915\
    8253437 -51 2607140;79221368192709 -52 2607137;-4705449975003 -50 2487563;-15423205661 -4\
    6 2487560;11393237166705 -49 2487499;-6691237006483 -48 2487496;-15738519085409 -50 248749\
    4;45449785815059 -50 2487435;-6793592154221 -51 2487432;134940188590031 -51 2487430;-33807\
    44325205 -51 2487429;-61052658856277 -51 2487428;-1309872813101 -48 2487403;-448960066375\
    1 -51 2487400;-50098339808659 -51 2487398;50765549525803 -51 2487396;-4607231522147 -49 24\
    87395;-16095059871965 -51 2487368;4793578330529 -50 2487366;25972464663673 -51 2487364;-16\
    50941802037 -48 2487363;-3025715791347 -50 2487307;1350042707533 -50 2487304;6620281228380\
    9 -51 2487302;-47085737258151 -51 2487300;-36982167077743 -51 2487299;-1579870864541 -48 2\
    487298;14625848610405 -51 2487296;-39749569797987 -51 2481419;78956493363835 -51 2481416;-\
    3523895395623 -49 2481355;-9432512022433 -51 2481352;-230047934895 -49 2481350;85238351631\
    5 -50 2481291;-37507312952555 -51 2481288;16523739625809 -50 2481286;-1437292925213 -47 24\
    81285;-6181395231539 -51 2481284;8298018895449 -50 2481224;15587407468681 -51 2481222;6554\
    273921153 -49 2481220;671112192219 -47 2481195;-28483347237189 -51 2481192;204886324253 -4\
    9 2481190;-48694215484427 -51 2481188;4319110457443 -49 2481186;20339101543509 -51 2481185\
    \x3b-19109852851309 -51 2481163;-87419863861005 -51 2481160;2190820346705 -48 2481158;-237\
    92201726501 -50 2481156;2294985475763 -50 2481154;6652410188549 -50 2481153;6585820472843 \
    -51 2481152;-365246322117 -47 2480491;13748862781763 -51 2480395;7374992205637 -50 2480331\
    \x3b-3500716639391 -47 2480328;4787229388501 -48 2480326;-45051718169025 -51 2480267;-1506\
    3525835993 -50 2480264;24735110646875 -51 2480262;86466441749 -49 2480261;48783969581013 -\
    51 2480260;-7421342598527 -51 2480203;923027783273 -50 2480200;188486060343 -50 2480198;-7\
    881104653345 -50 2480196;-5551942361767 -49 2480194;2431084889151 -49 2480171;611795958689\
    5 -50 2480168;-12453981614171 -49 2480166;-20672578541919 -51 2480164;7839391488253 -50 24\
    80162;1971772992123 -51 2480161;143490063133 -48 2477323;234387735923413 -52 2477320;15262\
    046924255 -51 2477256;-371176193433 -48 2477254;147357777783967 -50 2477192;4585645331392\
    9 -50 2477190;198877141280719 -51 2477189;-9532058209441 -50 2477188;11921741774073 -51 24\
    77067;97496924831911 -51 2477064;-703837737663 -48 2477062;146244340753219 -51 2477060;140\
    9152578649 -50 2477057;24706388234063 -50 2477056;-7362981152745 -48 1031337;1902326566318\
    33 -52 1031333;-18548934495103 -49 1031209;-32605042451115 -51 1031207;-16651974955399 -5\
    0 1031206;9539217714797 -48 1031205;38602437787499 -50 1031202;30085058956131 -50 1031201;\
    14517350269095 -51 1031173;1297995560765 -51 1031169;27444269497699 -52 1031168;-191552711\
    46747 -51 515336;40812567126755 -51 515272;-1204261740247 -51 515271;24478926696235 -51 51\
    5270;30936127609187 -50 515208;70289839566147 -51 515206;-2663629813501 -48 515205;-104911\
    60687559 -51 515204;18210594244931 -51 515112;-5286671859 -40 515111;-18637741100235 -51 5\
    15110;47185950026221 -51 515108;-4555260122809 -51 515106;706833380815 -50 515105;25673035\
    721119 -51 515080;1722087046209 -48 515078;-10978971795831 -51 515076;44477699685819 -51 5\
    15073;68793735495 -49 515072;29672472838011 -51 511111;1092026746719 -49 511109;2061903173\
    1317 -49 511108;-36824550977 -50 511015;-110684749671 -46 511014;14852166677679 -50 511012\
    \x3b-33588524735273 -51 511009;14953555654207 -51 510980;-15657749034465 -51 510977;584924\
    1820143 -51 510976;239444682525815 -52 257255;-360108091515 -46 257223;33377591416533 -51 \
    257222;-3568801055065 -49 257127;-18954711821571 -51 257126;102440478074631 -52 257124;478\
    55019292467 -50 257123;-265164158781 -45 257063;2579876350289 -50 257062;-9804286928429 -4\
    9 257059;74291283614713 -52 257057;-31473517587861 -51 257031;4322850083035 -49 257030;-10\
    83290390881 -50 257027;109069108365 -46 257025;59923928961657 -52 257024;39453855980743 -5\
    2 27039188633255944;-9682550819443 -50 27039188096385032;3685879381195 -48 270391880879964\
    24;13988200019387 -50 27039188079607816;-4987444456533 -50 27039187962167360;145999883123\
    5 -48 27039187962167304;16762673744565 -51 27039187953778752;-16979612745631 -51 270391879\
    53778696;18962693221289 -51 27039187951681544;36924232944629 -52 27039187949584448;4606953\
    578213 -48 27039187949584392;-1060876490661 -49 27039187945390144;1240790714097 -49 270391\
    87945390088;4339350118829 -51 27039187943292936;13945240605013 -51 27039187941195840;13980\
    722848241 -51 27039187941195784;-905321626569 -50 27039187827949576;13554166084577 -51 270\
    39187825852424;-4007859354687 -51 27039187821658176;-9772398198963 -50 27039187821658120;1\
    281123275587 -51 27039187811172360;-3961339092695 -50 27039187806978112;-676766715385 -48 \
    27039187806978056;1189858173043 -47 27039187804880904;46765186652307 -52 27039119913779208\
    \x3b-381906425337 -47 27039119645343752;22402993528927 -50 27039119643246600;-321001428244\
    9 -51 27039119636955144;15467529313351 -52 27039119511126080;25838620821641 -52 2703911951\
    1126024;-1950114100215 -50 27039119509028928;-1515761361815 -48 27039119509028872;13218040\
    217365 -52 27039119506931720;5421208495913 -52 27039119504834624;43622789066357 -52 270391\
    19504834568;4298981452555 -52 27039119502737472;-568102786731 -50 27039119502737416;-20922\
    049194117 -52 27039119500640264;-13202608418889 -52 27039119498543168;-219591124849 -51 27\
    039119498543112;-14909285805611 -51 27039119376908296;41139950990333 -52 27039119368519688\
    \x3b27450290914421 -51 27039119364325440;-20827823954501 -52 27039119364325384;13988200019\
    387 -50 27039119360131080;-7425414844513 -51 27039119242690624;603169793855 -47 2703911924\
    2690568;3336852273571 -51 27039119234302016;-807718508489 -52 27039119234301960;2207915130\
    1897 -52 27039119232204864;-6956692970877 -50 27039119232204808;9505745395287 -52 27039119\
    230107712;16308259402757 -51 27039119230107656;-1060876490661 -49 27039119225913408;124079\
    0714097 -49 27039119225913352;4339350118829 -51 27039119223816200;13945240605013 -51 27039\
    119221719104;13980722848241 -51 27039119221719048;-7922063072313 -52 27039119108472840;784\
    9679867319 -50 27039119106375688;-9804466641447 -52 27039119102181440;-30619936076277 -52 \
    27039119102181384;5065653696287 -51 27039119100084232;16827888303789 -52 27039119095889984\
    \x3b3602945346587 -51 27039119095889928;1281123275587 -51 27039119091695624;-396133909269\
    5 -50 27039119087501376;-676766715385 -48 27039119087501320;1189858173043 -47 270391190854\
    04168;82974209277293 -52 27039115079843848;3457997020259 -50 27039115075649600;-2411610248\
    9621 -52 27039115075649544;33148364577959 -52 27039115073552392;-3210014282449 -51 2703911\
    5065163784;-3871291633499 -51 27039114945626176;2115355075191 -50 27039114945626120;848755\
    1858661 -52 27039114939367424;-9145978470631 -52 27039114939338752;20132718912657 -52 2703\
    9114939334720;-4661424532891 -51 27039114939334664;-14898270097427 -51 27039114937237512;-\
    12707528663013 -52 27039114930978816;21532859621 -43 27039114930950144;4298981452555 -52 2\
    7039114930946112;-568102786731 -50 27039114930946056;-580609399401 -48 27039114928881664;-\
    8496773505489 -52 27039114928852992;-20922049194117 -52 27039114928848904;-13202608418889 \
    -52 27039114926751808;-219591124849 -51 27039114926751752;-4300776566037 -52 2703911481350\
    5544;-914834108475 -51 27039114811412480;2145193650061 -51 27039114811408392;-420946664937\
    7 -52 27039114807218176;-1788747932073 -52 27039114807214144;8469656719575 -52 27039114807\
    214088;3303888241323 -50 27039114796761088;7530758725069 -52 27039114796732416;50656536962\
    87 -51 27039114796728328;7350924485165 -52 27039114792566784;3562328550043 -50 27039114792\
    538112;16827888303789 -52 27039114792534080;3602945346587 -51 27039114792534024;1827832667\
    891 -50 27039114788343808;-3571250040911 -52 27036989542891584;-251576554399 -47 270369895\
    42891521;21482044779819 -52 27036989540794880;14793120063247 -51 27036989540794369;5366933\
    995203 -52 27036989406577152;554506571077 -47 27036989406576641;2051431448933 -49 27036989\
    006021120;15432478743525 -52 27036989006020672;-4212405482017 -50 27036989006020616;219482\
    17356233 -51 27036989006020609;3388694398301 -52 27036989003923968;120174734203 -48 270369\
    89003923520;5131649642101 -51 27036989003923464;-498824965597 -46 27036989003923457;-56810\
    80353603 -51 27036988999729664;-18854501596919 -52 27036988999729216;15504413682453 -50 27\
    036988999729160;-38977745456231 -51 27036988999729153;-3888794986173 -51 27036988997632064\
    \x3b-7089908256613 -51 27036988997632001;5964556500621 -51 27036988995535360;354799559921 \
    -52 27036988995534912;3292002041617 -51 27036988995534856;657269862711 -48 270369889955348\
    49;79125001775 -47 27036988989243456;585666144311 -48 27036988989243393;2719275528493 -50 \
    27036988987146752;2278565357653 -51 27036988987146304;191977286699 -51 27036988987146248;1\
    6772195361051 -51 27036988987146241;6511725746475 -51 27036988871803392;1157065417757 -49 \
    27036988871802944;2646256191643 -50 27036988871802888;-4488984145693 -50 27036988871802881\
    \x3b688022229807 -52 27036988869706240"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 13824).take 373) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows).drop 0).take 373 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 373
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "123383052531934494586704531388481661101729553311403323105100952627345\
    0019110343365932209021908955953876565083421970266664959255889348041527624358554713870000\
    20699101767607522451898677001921212261936108207203266521365868795221")
    (EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.take 139)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 13824).take 373) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "10881664269973 -51 27036988869705729;\
    -950193338489 -48 27036988865511936;2103696982037 -47 27036988865511425;-6221568404769 -5\
    2 27036988863414784;-96663385845 -51 27036988863414336;-4865960651227 -50 2703698886341428\
    0;-2597681752779 -50 27036988863414273;2308646407659 -52 27036988861317632;911977296771 -5\
    1 27036988861317184;718767187237 -49 27036988861317128;1179611114515 -51 27036988861317121\
    \x3b-2810296166385 -51 27036988859220032;10252961764387 -51 27036988859219969;-66137063644\
    91 -52 27036988857123328;8148618404723 -50 27036988857122817;-6942539621793 -51 2703698885\
    5026176;3059035454729 -51 27036988855025728;1683032231675 -51 27036988855025672;-451541833\
    0737 -50 27036988855025665;667054559333 -51 27036988852929024;147218250819 -49 27036988852\
    928576;612035745125 -49 27036988852928520;-5808419373087 -51 27036988852928513;-3072165245\
    385 -51 27036988850831424;-5978027423181 -51 27036988850831361;-6449990952373 -51 27036988\
    848734720;8243875469653 -51 27036988848734209;249494752811 -50 27036988802597376;407289211\
    7905 -52 27036988802596928;98583994943 -50 27036988802596872;3697099535731 -51 27036988802\
    596865;-2833986442689 -52 27036988798402624;-9525481491351 -51 27036988798402561;-22237564\
    0373 -51 27036988785820160;83268907327 -50 27036988785819712;-10203788911 -49 270369887858\
    19656;-3802294981221 -51 27036988785819649;-1161205938785 -51 27036988781625856;4527318258\
    77 -50 27036988781625408;-1526240024379 -49 27036988781625352;-466917734585 -49 2703698878\
    1625345;12400522613345 -52 27036987395407873;1905393647697 -49 27036987393310721;-33952723\
    04865 -52 27036987259092993;-9022133922155 -52 27036986858537472;-1707257925641 -52 270369\
    86858536968;15936117852657 -52 27036986858536961;2269129317173 -51 27036986856440320;-4661\
    620039839 -52 27036986856439816;19360307834801 -52 27036986856439809;4829909069081 -52 270\
    36986852246016;-56471711579593 -52 27036986852245512;-3966434489103 -50 27036986852245505;\
    146024558967 -52 27036986850148416;9042585413893 -51 27036986850148353;10032700395017 -52 \
    27036986848051712;-10698707535259 -51 27036986848051208;-1117716499047 -49 270369868480512\
    01;5912773826663 -50 27036986841759745;-10624688386483 -52 27036986839662600;-924930194349\
    7 -52 27036986839662593;9758430730465 -51 27036986724319240;-8737398073957 -51 27036986724\
    319233;24807736432437 -52 27036986722222081;1857970827149 -51 27036986718027777;1411073508\
    039 -49 27036986715930688;2310623192927 -50 27036986715930632;7504163975163 -52 2703698671\
    5930625;4351196205855 -52 27036986713833984;-824425044637 -50 27036986713833480;-676189849\
    2351 -51 27036986713833473;1364138582341 -50 27036986711736321;5719366674983 -52 270369867\
    09639169;2586774092973 -51 27036986707542024;1626120692967 -51 27036986707542017;-56022632\
    54013 -52 27036986705444872;-13628261174895 -52 27036986705444865;-6289816778597 -52 27036\
    986703347713;-346591433423 -51 27036986701250561;8779464545825 -52 27036852171046920;12569\
    17759269 -50 27036851902615552;-12380769707055 -52 27036851902611968;-197969626597 -50 270\
    36851902611520;-6118375340155 -51 27036851902611464;-4494961822465 -51 27036851902611457;4\
    575989386223 -52 27036851900514816;12541951263857 -52 27036851900514312;13047780645949 -5\
    2 27036851900514305;10794578489559 -51 27036851894226944;1096007644271 -50 270368518942233\
    60;9569487887927 -50 27036851894222849;12773263488777 -52 27036851835503104;-1039414043483\
    5 -52 27036851835502656;9150341709873 -52 27036851835502600;23040753109459 -52 27036851835\
    502593;-6896304894477 -51 27036851833409536;-916581362981 -49 27036851833405952;3368409511\
    285 -52 27036851833405504;525526198555 -51 27036851833405448;-16490090931091 -52 270368518\
    33405441;6804033033519 -50 27036851829211648;-2606926502519 -52 27036851829211144;-8840274\
    19869 -49 27036851829211137;-27552877612157 -52 27036851827118080;-803472404317 -52 270368\
    51827114496;-45673380919127 -52 27036851827113985;11635362829205 -52 27036851825017344;133\
    93131604259 -52 27036851825016833;-10846957588555 -52 27036851701285376;-1015298003663 -4\
    9 27036851701284865;-14316775795305 -52 27036851692900352;-11054157564559 -52 270368516928\
    96768;14487307077565 -52 27036851692896257;-1651485304747 -52 27036851690803200;-923101517\
    0559 -52 27036851690799616;47607230929387 -52 27036851690799105;8571205488131 -52 27036851\
    686605312;1452869352531 -49 27036851686604801;-692992890885 -48 27036851634176512;-5394079\
    806505 -50 27036851634176008;273391794857 -47 27036851634176001;1483412296047 -51 27036851\
    625791488;-5954785583211 -52 27036851625787904;1164690152147 -50 27036851625787456;6627206\
    621967 -50 27036851625787400;-15838695442569 -51 27036851625787393;-15923702046641 -52 270\
    36851623694336;-30442253884513 -52 27036851623690752;-19479817018677 -52 27036851623690304\
    \x3b-15745128905801 -52 27036851623690248;15520106833045 -52 27036851623690241;-1315767700\
    9731 -52 27036851619496448;-5107923195651 -52 27036851619495937;2278565357653 -51 27036851\
    617399296;-1432969813203 -52 27036851617398792;191977286699 -51 27036851617398785;21811795\
    301717 -52 27036851499962368;-10647128637811 -52 27036851499958336;-4625447714505 -52 2703\
    6851499958280;887410452225 -47 27036851499958273;5830229750713 -52 27036851497865216;11570\
    65417757 -49 27036851497861632;-2747046876159 -50 27036851497861184;-42927096197 -50 27036\
    851497861128;-864853829337 -50 27036851497861121;16813575471117 -51 27036851493670912;-271\
    863982409 -51 27036851493666880;9564740331815 -52 27036851493666824;12681200380693 -51 270\
    36851493666817;-4127354210905 -52 27036851491573760;911977296771 -51 27036851491570176;141\
    1410516803 -51 27036851491569728;13125698513295 -52 27036851491569672;-3779182644539 -51 2\
    7036851491569665;-583394818455 -51 27036851489476608;-96663385845 -51 27036851489473024;-8\
    403126785499 -50 27036851489472576;-8485114748157 -51 27036851489472520;-75032366853067 -5\
    2 27036851489472513;281083287933 -47 27036851485282304;-2810296166385 -51 2703685148527872\
    0;31255263514505 -52 27036851485278209;79125001775 -47 27036851483185152;147218250819 -49 \
    27036851483181568;-4014207417165 -51 27036851483181120;-7612391927853 -52 2703685148318106\
    4;1783368033747 -49 27036851483181057;3059035454729 -51 27036851481084416;5000726691731 -5\
    1 27036851481083912;1683032231675 -51 27036851481083905;2719275528493 -50 2703685147899084\
    8;-6994960478729 -51 27036851478986816;5359865243329 -52 27036851478986760;16772195361051 \
    -51 27036851478986753;10127176264649 -52 27036851365744640;23545171926861 -52 270368513657\
    41056;5814905636511 -52 27036851365740608;7731142968849 -52 27036851365740552;-81175978037\
    1 -49 27036851365740545;-2066883581907 -52 27036851363647488;13262676794859 -52 2703685136\
    3643904;-4272084040005 -51 27036851363643456;9654302311929 -52 27036851363643400;203713889\
    42853 -51 27036851363643393;-1042485702127 -52 27036851359453184;-211419788543 -52 2703685\
    1359449600;-207065327785 -49 27036851359449152;-10181895415143 -52 27036851359449096;-2382\
    9536003953 -51 27036851359449089;-10173973388099 -52 27036851357356032;9747759924253 -52 2\
    7036851357352448;-3764935881717 -50 27036851357351937;-1402091812021 -52 27036851355258880\
    \x3b4435106836229 -51 27036851355255296;47432688135079 -52 27036851355254785;-104141862741\
    5 -52 27036851351064576;4627734271439 -51 27036851351060992;24819766103635 -52 27036851351\
    060481;-6942539621793 -51 27036851348967424;83268907327 -50 27036851348963840;-12517511072\
    105 -52 27036851348963392;5922231959165 -52 27036851348963336;-4535825908559 -50 270368513\
    48963329;-3072165245385 -51 27036851346870272;-222375640373 -51 27036851346866688;53299965\
    259 -46 27036851346866240;-3178333555769 -51 27036851346866184;-4890161202201 -50 27036851\
    346866177;667054559333 -51 27036851344773120;452731825877 -50 27036851344769536;4065063093\
    997 -52 27036851344769088;6572604987267 -52 27036851344769032;-11913379470603 -51 27036851\
    344769025;-1161205938785 -51 27036851342672384;2718716825267 -51 27036851342671880;-466917\
    734585 -49 27036851342671873;-6449990952373 -51 27036851340578816;8243875469653 -51 270368\
    51340574721;152414946135 -47 27036847808970816;-135709835363 -48 27036847808970753;-134913\
    789257 -50 27036847806874112;-9022133922155 -52 27036847672688640;-507468204119 -52 270368\
    47672656384;2423601395403 -49 27036847672655880;-18692802620895 -51 27036847339209216;-149\
    6417915827 -50 27036847339208768;-3556027715529 -49 27036847339208712;-2490262674031 -52 2\
    7036847339208705;-6668548045631 -52 27036847337112064;597878322899 -50 27036847337111616;-\
    10698707535259 -51 27036847337111553;4829909069081 -52 27036847332950016;146024558967 -52 \
    27036847332921344;-8165673339731 -50 27036847332917760;15093980296487 -52 2703684733291731\
    2;-11173995543317 -51 27036847332917256;9921043842495 -51 27036847332917249;-3752317823334\
    1 -52 27036847328723008;-28023489855361 -52 27036847328722945;1707466550453 -49 2703684732\
    2431552;-10624688386483 -52 27036847322431489;-8484006874831 -52 27036847272100352;3426489\
    849233 -52 27036847272099904;383486235047 -49 27036847272099848;-809235480039 -51 27036847\
    270003200;1291277837413 -51 27036847270002752;12400522613345 -52 27036847270002696;-824425\
    044637 -50 27036847270002689;2269129317173 -51 27036847265841152;1411073508039 -49 2703684\
    7265812480;5275609549577 -52 27036847265808896;-712108765945 -49 27036847265808448;6144846\
    35821 -49 27036847265808392;2310623192927 -50 27036847265808385;2235750961869 -51 27036847\
    263711296;9758430730465 -51 27036847263711233;12257713895433 -52 27036847261614592;5925482\
    76365 -50 27036847261614144;-4775147806017 -52 27036847261614088;-13605906750493 -52 27036\
    847255322688;-3395272304865 -52 27036847255322632;-5602263254013 -52 27036847255322625;-32\
    640094707 -52 27036847253225536;1905393647697 -49 27036847253225480;-6679752261495 -52 270\
    36847204995072;2554936994841 -52 27036847204991040;-5495717715025 -52 27036847204990977;14\
    866743908813 -52 27036847202897920;-4543066611489 -50 27036847202893888;-1403053699575 -4\
    9 27036847202893832;-11190917730445 -51 27036847202893825;13861801635017 -52 2703684719870\
    3616;-11675576088647 -52 27036847198699584;-8784308949393 -52 27036847198699521;-346098646\
    6215 -52 27036847196606464;5640421707123 -51 27036847196602432;1364138582341 -50 270368471\
    96602376;12418343788795 -52 27036847196602369;4293547634685 -52 27036847194509312;-1003360\
    185233 -49 27036847194505280;1936493754001 -50 27036847194505224;7742762366453 -52 2703684\
    7194505217;4910318048683 -52 27036847190315008;8535302243861 -52 27036847190310913;3361065\
    707315 -52 27036847188213824;1664143004871 -51 27036847188213768;5912773826663 -50 2703684\
    7188213761;-7540918447127 -52 27036847186116672;4765758850935 -52 27036847186116616;258677\
    4092973 -51 27036847186116609;1119173382069 -49 27036847184019520;-9249301943497 -52 27036\
    847184019457;-5796273137751 -52 27036847068676608;-2386515593857 -51 27036847068676160;-31\
    25183275657 -51 27036847068676104;-241811040841 -52 27036847068676097;4351196205855 -52 27\
    036847064485888;5663337538289 -52 27036847064481856;-2177934497577 -50 27036847064481793;-\
    13391841125847 -52 27036847053996096;96913911139 -50 27036847053996040;1626120692967 -51 2\
    7036847053996033;-2257119338535 -52 27036847051898944;10020988790751 -51 27036847051898888\
    \x3b-6289816778597 -52 27036847051898881;3008435317815 -50 27036847049801792;571936667498\
    3 -52 27036847049801736;-13628261174895 -52 27036847049801729;-346591433423 -51 2703684704\
    5607425;129586945361 -51 27036783109734912;-14843677182829 -52 27036783109734408;336840951\
    1285 -52 27036783109734401;9150341709873 -52 27036783107641344;12541951263857 -52 27036783\
    107637312;-10394140434835 -52 27036783107637249;8779464545825 -52 27036783105540104;-55750\
    86830829 -49 27036782644170752;-4965111634645 -51 27036782644167168;-28023985098687 -52 27\
    036782644166720;9482593927141 -52 27036782644166664;-9239086527465 -52 27036782644166657;1\
    411410516803 -51 27036782639976448;-5808210462075 -50 27036782639972416;367975387269 -49 2\
    7036782639972353;-11190856602629 -52 27036782635782144;1164690152147 -50 27036782635778560\
    \x3b6627206621967 -50 27036782635778112;-4625447714505 -52 27036782635778056;956474033181\
    5 -52 27036782635778049;-12517511072105 -52 27036782627389952;911196567981 -50 27036782627\
    389448;9333429735741 -52 27036782627389441;-3963351740333 -52 27036782623195648;-217495827\
    7319 -52 27036782623195144;6572604987267 -52 27036782623195137;-6994960478729 -51 27036782\
    621102080;-1432969813203 -52 27036782621098048;5359865243329 -52 27036782621097985;-494079\
    4497899 -52 27035890031263745;2268876663287 -52 27035890029166593;-9905757664487 -52 27035\
    889360175616;21296085815927 -52 27035889360175112;-5596283665833 -51 27035889360175105;848\
    1657103431 -52 27035889358078464;-5758009800005 -52 27035889358077960;5111217845831 -52 27\
    035889358077953;-15204285422969 -52 27035889351786504;13780434005991 -52 27035889351786497\
    \x3b11789770232713 -52 27035889347592256;15967632957623 -51 27035889347592193;615599186118\
    3 -52 27035889345495552;5869049861133 -52 27035889345495048;7997469405947 -52 270358893454\
    95041;-13623024345435 -51 27035889343397896;-157774010793 -46 27035889343397889;3484693272\
    735 -50 27035889339203648;-13947237948807 -52 27035889339203585;-4498164606287 -52 2703588\
    9337106944;-885477419671 -50 27035889337106440;1784554151263 -52 27035889337106433;1275860\
    506447 -52 27035889290969096;-3399939896499 -52 27035889290969089;-5221611899075 -52 27035\
    889269998080;-23167878299759 -52 27035889269997576;6866330463513 -52 27035889269997569;-54\
    9331660973 -50 27035887212691464;-4068541895237 -51 27035887210594312;-11129737896597 -51 \
    27035887204302856;7409146173833 -51 27035887200108608;1707261127327 -50 27035887200108545;\
    -9957893403645 -52 27035887198011400;-11449894327749 -52 27034790381224448;12951028656363 \
    -52 27034790381223944;4943471966107 -52 27034790379126848;24892276089287 -52 2703479004358\
    2528;-8485306173291 -52 27034790043582472;-2447025977665 -52 27034790041485320;13128048387\
    987 -52 27034790033096712;5412782865015 -50 27034789848547840;-6950711483755 -51 270347898\
    48547336;21723290368535 -52 27034789842256384;7880765699133 -51 27034789842255936;32623090\
    63679 -50 27034789842255880;11698018991159 -52 27034789840159232;4935311706033 -52 2703478\
    9840158728;770782107337 -52 27034789835964480;5686498501995 -52 27034789835964424;34360438\
    23277 -51 27034789833867776;26350302794881 -52 27034789833867272;6886869704713 -52 2703478\
    9831770624;2843010429969 -51 27034789831770120;7795750882565 -51 27034789827575872;-779119\
    5336377 -52 27034789827575816;1023747802201 -49 27034789825479168;1467191184753 -49 270347\
    89825478664;-29637646697 -52 27034789775147072;-3804842411103 -52 27034789775147016;-27285\
    62260439 -52 27034789764661256;2131260061913 -52 27034789758370304;-8156158418539 -51 2703\
    4789758369800;2822378116833 -52 27034787896098880;-111704196881 -47 27034787896098824;6921\
    629940855 -52 27034787894001672;868792306007 -52 27034787692675584;1036488853771 -51 27034\
    787692675080;-5844939300781 -51 27034515574620168;38129964990645 -52 27034515574620161;126\
    20334078731 -52 27034515570425864;-4474310149509 -50 27034515503317504;1695046908141 -50 2\
    7034515503317056;1769076199215 -50 27034515503317000;4860723994313 -51 27034515501219904;2\
    6735843348303 -52 27034515436208640;-5192836139147 -51 27034515436208192;11167663691623 -5\
    1 27034515436208136;3914747269425 -51 27034515436208129;-1191845094815 -52 270345154341110\
    40;2255533199489 -52 27034515434110984;6166724222699 -52 27034515432013888;9535451534639 -\
    50 27034515432013825;14597793580943 -52 27034515239076352;-9388984234145 -52 2703451523907\
    5904;-3289788267253 -51 27034515239075848;3832443204397 -51 27034515239075841;-13479209042\
    87 -50 27034515234882048;6625766380183 -52 27034515234881600;3718200263899 -52 27034515234\
    881544;9613255161661 -51 27034515232784896;4948934303803 -52 27034515232784448;84612210670\
    63 -51 27034515232784392;1989451150499 -51 27034515230687744;-4362384248853 -51 2703451523\
    0687296;-1945366909109 -50 27034515230687233;1200019052925 -49 27034515226492992;852843437\
    69483 -52 27034515226492929;6286396157229 -51 27034515224396288;1931119436201 -52 27034515\
    224395840;-76440237917 -51 27034515167773184;-22889537847803 -52 27034515167772736;2379372\
    8157313 -52 27034515167772680;3214616122875 -50 27034515167772673;-691812744549 -52 270345\
    15165675584;1798823199477 -52 27034515165675528;4830298650381 -51 27034515163578432;-38967\
    06047291 -52 27034515163578376;-954575216149 -51 27034515163578369;1443625851825 -50 27034\
    515157287424;11966627596173 -52 27034515157286976;-12792408118881 -52 27034515157286920;11\
    291779274883 -51 27034515157286913;13128048387987 -52 27034515155189824;3068882375841 -51 \
    27034515155189768;6096622706467 -49 27034515155189761;-5040847304739 -52 27034515100663816\
    \x3b16884893196649 -51 27034515100663809;-6768076839425 -52 27034515098566720;564383474212\
    5 -52 27034515098566664;-422136283247 -52 27034515096469568;5225232587 -42 270345150964695\
    12;1408841797347 -49 27034515096469505;-7643847321637 -52 27034515090178560;5686498501995 \
    -52 27034515090178112;-278741478791 -51 27034515090178056;-13828775692543 -51 270345150901\
    78049;-4600130435207 -52 27034515088080960;3687859748541 -51 27034515088080904;-4528451807\
    649 -51 27034515088080897;2020565489443 -51 27034515085983752"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "36028788201913 -52 270345150\
    85983745;11398829320007 -52 27034514970640896;-1406033832533 -50 27034514970640448;6502264\
    317063 -52 27034514970640392;2008564863131 -51 27034514970640385;1431858871825 -51 2703451\
    4966446592;-947251162597 -52 27034514966446144;1845599870475 -52 27034514966446088;3520451\
    207107 -52 27034514964349440;7747363868259 -51 27034514964348992;496309771193 -52 27034514\
    964348936;4388254021955 -52 27034514962252288;-17838916887933 -52 27034514962251840;-72297\
    61012019 -52 27034514962251784;7402118846211 -50 27034514962251777;9939618247709 -52 27034\
    514958057984;5701344528733 -52 27034514958057536;-25793342956617 -52 27034514958057480;-51\
    79242836755 -51 27034514958057473;12622021165951 -52 27034514955960832;31331021855931 -52 \
    27034514955960384;-139884994321 -48 27034514955960328;6886869704713 -52 27034514953863680;\
    10286151295145 -52 27034514953863232;2055810323525 -49 27034514953863176;5716006513827 -5\
    0 27034514953863169;1214558393353 -50 27034514951766528;-7791195336377 -52 270345149517660\
    80;-7392190515823 -52 27034514951766024;4771537630895 -51 27034514951766017;5366634095859 \
    -51 27034514949668928;-5938555813203 -52 27034514949668872;5936448903271 -50 2703451494966\
    8865;1023747802201 -49 27034514947572224;1467191184753 -49 27034514947571776;1560726004112\
    3 -52 27034514947571720;2936757448923 -52 27034514899337728;-1474355235295 -49 27034514899\
    337280;1997383502041 -52 27034514899337224;-1479733463845 -50 27034514899337217;-546882904\
    7069 -52 27034514897240128;443825714231 -47 27034514897240072;-939273993635 -52 2703451489\
    5142976;6745465819341 -51 27034514895142913"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 139).take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-6987563298487 -51 27034514888851968;\
    939114071131 -51 27034514888851520;4687157133709 -51 27034514888851457;-2728562260439 -52 \
    27034514886754368;-3593292305045 -52 27034514886754312;-391962684387 -46 27034514886754305\
    \x3b-3006908573451 -52 27034514884657216;-36271296855 -46 27034514884657160;1241947549637 \
    -48 27034514884657153;2131260061913 -52 27034514880463360;-13305408263627 -52 270345148804\
    62912;5888961607741 -52 27034514880462856;1320711185309 -49 27034514880462849;249183461335\
    87 -52 27034514878365697;-1577396285783 -50 27034513427169280;-1297646218499 -49 270345134\
    27136520;1096007644271 -50 27034513422974976;3187298739261 -51 27034513422942216;974775992\
    4253 -52 27034513355866112;-1686806941 -52 27034513355833352;-25391451708463 -52 270345132\
    88757248;202491285741 -52 27034513288724992;-111704196881 -47 27034513288724544;-803731560\
    205 -49 27034513288724488;4868069952239 -50 27034513286660096;654971707773 -50 27034513286\
    627392;861459387873 -49 27034513286627336;-8417217080727 -51 27034513091624960;-1410463628\
    4903 -51 27034513091592200;-803472404317 -52 27034513087430656;-19140951231121 -51 2703451\
    3087397896;4435106836229 -51 27034513085333504;12114158499467 -51 27034513085300744;908680\
    3599515 -51 27034513083236352;7541452868193 -52 27034513083203592;84757960707 -44 27034513\
    079042048;7423041479005 -51 27034513079009288;11635362829205 -52 27034513076944896;1339313\
    1604259 -52 27034513076912136;-2715452559669 -50 27034513020321792;9314730573447 -52 27034\
    513020289536;-1613758159565 -52 27034513020289088;-3686400368501 -51 27034513020289032;131\
    1283327073 -51 27034513018224640;2088065217123 -50 27034513018191936;-1842253227447 -50 27\
    034513018191880;5885778671705 -52 27034513016094784;9352875801093 -50 27034513009836032;-1\
    1782728556737 -52 27034513009803776;2203131586917 -52 27034513009803328;15314747305351 -5\
    2 27034513009803272;-986208095651 -49 27034512953212928;2017177353637 -52 2703451295318016\
    8;12264697783615 -52 27034512951115776;19623901249737 -52 27034512951083016;8598921077987 \
    -52 27034512949018624;-1724407767045 -50 27034512948985920;993904182175 -50 27034512948985\
    864;-7424349756527 -51 27034512942727168;-4326947040255 -51 27034512942694408;-51437205636\
    5 -46 27034512940630016;-25135688731349 -52 27034512940597256;107112199299 -52 27034512938\
    532864;579278486673 -50 27034512938500104;-9002992186869 -52 27034512823189504;47518703449\
    93 -50 27034512823156744;-11054157564559 -52 27034512818995200;-718080141423 -50 270345128\
    18962440;4627734271439 -51 27034512816898048;300731520443 -52 27034512816865288;-171790410\
    2107 -49 27034512814800896;868792306007 -52 27034512814768640;4485304387861 -51 2703451281\
    4768192;-123329274133 -47 27034512814768136;2821766552035 -51 27034512810606592;-128489783\
    58715 -52 27034512810573832;-9231015170559 -52 27034512808509440;11111311630877 -51 270345\
    12808476680;759344768691 -48 27034512806412288;-9364662310703 -51 27034512806379528;-25178\
    771413211 -52 27034512804315136;-2432719702077 -49 27034512804282376;1393071934269 -50 270\
    34512802217984;-2018859758925 -50 27034512802185224;8571205488131 -52 27034512800120832;14\
    52869352531 -49 27034512800088072;-806203716545 -52 27034506917576768;4422951320997 -51 27\
    034506917576705;-1713808706689 -52 27034506913382408;199931680201 -46 27034506911285312;29\
    63869684487 -52 27034506582032448;4662583903445 -51 27034506582032392;-862092972397 -50 27\
    034506582032385;-2992534303377 -51 27034506577838144;-664132237977 -48 27034506577838088;-\
    7903736316363 -51 27034506577838081;5612771939747 -52 27034506575740992;-8575891238867 -5\
    2 27034506575740936;3410766740699 -52 27034506575740929;3281576688205 -51 2703450657364378\
    4;-3153301078325 -52 27034506573643777;1397493756551 -51 27034506565255176;-3025235417675 \
    -52 27034506565255169;822683658123 -48 27034506514923528;2611120423765 -52 270345065149235\
    21;-7356997167521 -50 27034506510729224;2525604749229 -50 27034506510729217;2772538488629\
    1 -52 27034506508632072;2215472785723 -51 27034506508632065;-1835602715395 -52 27034506506\
    534920;-240080762963 -51 27034506506534913;10674745805927 -52 27034506502340609;-113186672\
    30605 -52 27034506498146312;-13701163030913 -50 27034506498146305;-4683761005975 -50 27034\
    506496049160;9524715815949 -52 27034506496049153;-15846040859271 -52 27034506380705856;206\
    146513625 -49 27034506380705800;265358218171 -51 27034506380705793;4290866056541 -50 27034\
    506376511552;1258076554215 -51 27034506376511496;419689683645 -51 27034506374414400;-88356\
    26481135 -52 27034506374414344;-7018418658867 -51 27034506372317248;325136266629 -48 27034\
    506372317192;1507837215339 -51 27034506372317185;24744617184507 -52 27034506368122944;-404\
    038051451 -46 27034506368122881;1210684746133 -52 27034506366025736;-2325816222879 -50 270\
    34506363928584;388783062813 -48 27034506363928577;3680914988883 -50 27034506361831432;-257\
    68524284895 -52 27034506361831425;-11988980290143 -52 27034506357637128;1216055540259 -52 \
    27034506313596936;-983817402873 -51 27034506313596929;1881472937321 -51 27034506307305536;\
    3495953243697 -51 27034506307305480;6665592968753 -52 27034506307305473;-3359136739285 -5\
    1 27034506296819720;-4913529817823 -52 27034506296819713;-3275546223821 -51 27034506294722\
    568;-3849915473699 -52 27034506294722561;-8779695133979 -52 27034506290528264;-24167791514\
    3 -50 27034506290528257;-2517386766245 -52 27034506288431105;592548276365 -50 270345047700\
    97152;-2257119338535 -52 27034504765902848;-32640094707 -52 27034504763805696;-81656733397\
    31 -50 27034504434581504;-18692802620895 -51 27034504434552832;-712108765945 -49 270345044\
    30387200;-2386515593857 -51 27034504430358528;5663337538289 -52 27034504428290048;12912778\
    37413 -51 27034504428261376;-6668548045631 -52 27034504367472640;3426489849233 -52 2703450\
    4363278336;-5796273137751 -52 27034504361181184;2235750961869 -51 27034504361152512;152414\
    946135 -47 27034504359084032;5275609549577 -52 27034504359055360;-809235480039 -51 2703450\
    4354861056;-507468204119 -52 27034504350695424;-8484006874831 -52 27034504350666752;-13491\
    3789257 -50 27034504348598272;-1003360185233 -49 27034504233254912;-37523178233341 -52 270\
    34504233226240;-7540918447127 -52 27034504229060608;-13391841125847 -52 27034504229031936;\
    3008435317815 -50 27034504226963456;-13605906750493 -52 27034504226934784;-4543066611489 -\
    50 27034504224866304;15093980296487 -52 27034504224837632;5640421707123 -51 27034504220672\
    000;-1496417915827 -50 27034504220643328;3361065707315 -52 27034504218546176;-116755760886\
    47 -52 27034504216477696;597878322899 -50 27034504216449024;2554936994841 -52 270345042143\
    80544;12257713895433 -52 27034504214351872;1119173382069 -49 27034504210186240;17074665504\
    53 -49 27034504210157568;997974324773 -49 27034497987904000;-12394951976403 -51 2703449798\
    7903552;12107623278427 -52 27034497983709248;6166724222699 -52 27034497975320640;217274572\
    0445 -51 27034497782415360;-246242919881 -47 27034497782386688;-95953847619 -48 2703449778\
    2383104;-701858580065 -48 27034497782382656;1806583336867 -50 27034497778188352;-558724751\
    7285 -51 27034497774026752;-3685360518565 -51 27034497773998080;1989451150499 -51 27034497\
    773994496;-4362384248853 -51 27034497773994048;5749933519397 -52 27034497769832448;2490359\
    530525 -51 27034497769803776;1200019052925 -49 27034497769799744;6286396157229 -51 2703449\
    7767703040;1931119436201 -52 27034497767702592;-4088382827183 -51 27034497719472128;792193\
    433753 -49 27034497719468544;-7989999471257 -52 27034497719468096;-8839981421473 -52 27034\
    497717370944;-6447346270287 -52 27034497706917888;-6170841023799 -52 27034497706889216;-93\
    9273993635 -52 27034497706885184;4835100161483 -51 27034497700626432;4682130642055 -52 270\
    34497700597760;-6987563298487 -51 27034497700594176;939114071131 -51 27034497700593728;477\
    7976022519 -52 27034497698500608;4514422461667 -51 27034378269884424;-953514003435 -49 270\
    34378068557888;7981221003339 -51 27034378068557832;-327473942491 -51 27034378068557825;-41\
    203679179 -43 27034378064363528;1077694236979 -48 27034378062266432;4955176296855 -52 2703\
    4378062266376;6622345421827 -51 27034378001448968;1658624252921 -52 27034378001448961;2217\
    9773992027 -52 27034377995157568;-1315129591885 -50 27034377995157512;-3479791922293 -52 2\
    7034377995157505;15831389737099 -52 27034377993060353;-32750880627705 -52 2703437780012237\
    6;-6327122282095 -51 27034377800122369;-10985991675757 -52 27034377793830976;333724898148\
    3 -52 27034377793830920;9297333637879 -52 27034377791733768;8476507751225 -52 270343777917\
    33761;-1000133110459 -50 27034377785442312;17638877824693 -52 27034377733013512;-662028335\
    3303 -52 27034377733013505;5580861460503 -50 27034377726722112;10028632915891 -51 27034377\
    726722056;1443003121027 -50 27034377726722049;-3896706047291 -52 27034377724624904;2944654\
    9572939 -52 27034377724624897;-13998346770925 -51 27034377718333448;-5018674213843 -51 270\
    34377718333441;3068882375841 -51 27034377716236296;-5057654571097 -52 27034377716236289;38\
    36922743953 -51 27034377598795840;10856318081323 -52 27034377598795784;4713696857529 -52 2\
    7034377598795777;4599353725883 -51 27034377594601536;-4598211627293 -51 27034377594601480;\
    -1771493935411 -50 27034377594601473;-1867185856611 -52 27034377592504384;-86436492053 -5\
    2 27034377592504328;9233454762145 -52 27034377592504321;199568759639 -47 27034377590407232\
    \x3b492271532443 -48 27034377590407176;7116225628259 -50 27034377590407169;-6907190920577 \
    -52 27034377584115776;-36157503324203 -52 27034377584115720;-11661855710219 -52 2703437758\
    4115713;497524768987 -47 27034377582018624;-3358513549531 -52 27034377582018568;-125866019\
    62807 -51 27034377582018561;-10581777274555 -51 27034377579921416;-1217204683109 -52 27034\
    377579921409;-457033627401 -52 27034377577824320;1784554151263 -52 27034377577824264;65625\
    87354177 -52 27034377577824257;-6047529157411 -51 27034377531686920;-5192377146549 -52 270\
    34377531686913;3882195395077 -51 27034377525395520;3099049352053 -51 27034377525395464;103\
    30241116469 -52 27034377523298312;5295564240927 -52 27034377523298305;-16052014535 -49 270\
    34377517006856;-8050599371563 -51 27034377514909704;6257646699695 -52 27034377514909697;-3\
    86946139135 -50 27034377510715456;463887325155 -51 27034377510715400;6255981938667 -50 270\
    34377510715393;15607260041123 -52 27034377508618248;261937418737 -52 27034377464578056;-27\
    1188021033 -51 27034377464578049;27098623973499 -52 27034377458286656;5631403632033 -51 27\
    034377458286600;562395179103 -51 27034377458286593;6355390049393 -52 27034377456189448;-37\
    64892313549 -52 27034377456189441;1006401534563 -50 27034377449897992;-4691074020647 -52 2\
    7034377449897985;-30839340995915 -52 27034377447800840;-1796851964141 -51 2703437744780083\
    3;1536168490859 -51 27034377443606592;-2433630758051 -52 27034377443606536;2009209639067 -\
    51 27034377443606529;7113670998083 -52 27034377441509384;-1438702939715 -50 27034377441509\
    377;-885477419671 -50 27034377439412232;6009884454653 -51 27034377439412225;-549331660973 \
    -50 27034373505155080;-4068541895237 -51 27034373496766472;-11129737896597 -51 27034373423\
    366152;7409146173833 -51 27034373289148480;1707261127327 -50 27034373289148424;20991915084\
    59 -52 27034373169610760;-1376269116405 -51 27034373163319360;-7982633656307 -52 270343731\
    63319304;12532771362411 -52 27034373161222152;-3933570140249 -50 27034373154930696;2963869\
    684487 -52 27034360821579840;7851199356099 -50 27034360821579777;1018642761217 -49 2703436\
    0813191169;-2992534303377 -51 27034360553148416;4662583903445 -51 27034360553144384;-15767\
    102844703 -51 27034360553144321;-8575891238867 -52 27034360548950080;3281576688205 -51 270\
    34360544755776;1251856163061 -48 27034360544755713;1397493756551 -51 27034360536367168;608\
    0131640897 -52 27034360536367105;822683658123 -48 27034360418926656;16287031888437 -52 270\
    34360418926600;6713070681835 -52 27034360418926593;-7018418658867 -51 27034360414736384;27\
    725384886291 -52 27034360414732352;7549636699945 -51 27034360414732296;-15846040859271 -5\
    2 27034360410542080;-1835602715395 -52 27034360410538048;-26188565074963 -52 2703436041053\
    7992;-380491731683 -46 27034360410537985;24744617184507 -52 27034360404246592;-80195330831\
    31 -51 27034360404246529;4290866056541 -50 27034360402153472;-11318667230605 -52 270343604\
    02149440;5738843592957 -52 27034360402149377;-4683761005975 -50 27034360397955136;-3402826\
    088483 -51 27034360397955073;206146513625 -49 27034360343433216;325136266629 -48 270343603\
    43429184;5525939016497 -51 27034360343429128;9541863476703 -52 27034360343429121;-88356264\
    81135 -52 27034360335044608;-2325816222879 -50 27034360335040576;-862063379247 -51 2703436\
    0335040513;1210684746133 -52 27034360330850304;3680914988883 -50 27034360330846272;-473948\
    7085443 -52 27034360330846209;-11988980290143 -52 27034360328749120;5612771939747 -52 2703\
    4360284712960;1216055540259 -52 27034360284708928;-938120867905 -51 27034360284708872;8959\
    036431011 -51 27034360284708865;-664132237977 -48 27034360280518656;3495953243697 -51 2703\
    4360280514624;24015634833295 -52 27034360280514568;1881472937321 -51 27034360278417472;-10\
    248970252195 -51 27034360278417409;-806203716545 -52 27034360276324352;-3311349928163 -52 \
    27034360276320264;-7698894227369 -52 27034360276320257;-7356997167521 -50 2703436027003289\
    6;-1384904717689 -51 27034360270028808;-166937316081 -48 27034360270028801;-1713808706689 \
    -52 27034360267935744;-3359136739285 -51 27034360267931712;-7819849766131 -51 270343602679\
    31649;419689683645 -51 27034360263741440;-3275546223821 -51 27034360263737408;-23322775135\
    041 -52 27034360263737345;1258076554215 -51 27034360261644288;-8779695133979 -52 270343602\
    61640256;-408187482699 -50 27034360261640193;199931680201 -46 27034360259547136;1069960351\
    6839 -52 27034360259543041;6759968260047 -52 27034215061127176;5331520387559 -52 270342146\
    58474048;10853771121085 -51 27034214658473992;-27727563969565 -52 27034214654279688;-50598\
    95842057 -52 27034214652182592;-505244118625 -48 27034214652182536;-7043147134127 -50 2703\
    4214647988232;4622773712933 -52 27034214645891136;4955176296855 -52 27034214645891080;-689\
    1803316757 -52 27034214591365128;5918790919679 -52 27034214578782272;5701788932913 -52 270\
    34214578782216;1389307924903 -48 27034214524256264;6742324955733 -52 27034214511673408;154\
    70423302627 -52 27034214511673352;12366578603139 -52 27034214509576200;-24617877649467 -5\
    2 27034214255820808;135695736055 -50 27034214249529408;-26980599241853 -52 270342142495293\
    52;-1838023992457 -49 27034214243237952;-13585193152643 -52 27034214243237896;26371797410\
    7 -49 27034214241140744;21410733487277 -52 27034214239043592;-1843443722881 -52 2703421423\
    2752136;-1000133110459 -50 27034214230654984;44344718848331 -52 27030319320272896;59736412\
    40701 -52 27030318850539520;-13049032493871 -52 27030318850510848;-2729760922093 -52 27030\
    318714195968;4435338631381 -52 27025994288202240;4431524843023 -52 27025994288201736;-8129\
    429240427 -52 27025994286105088;823635821287 -48 27025994286104640;-38344609421517 -52 270\
    25993950560768;-11997812678021 -51 27025993950560320;-5123431450943 -50 27025993950560264;\
    759473702389 -50 27025993948463616;12587595252385 -52 27025993948463112;18793265623855 -5\
    2 27025993940075008;22679307549747 -52 27025993940074504;-1112259649409 -51 27025993818440\
    192;5204764577341 -50 27025993818439744;419017850035 -52 27025993818439688;7801822029595 -\
    52 27025993816343040;18143585719015 -52 27025993816342592;-9898283188017 -52 2702599381424\
    5888;-8064835996351 -52 27025993814245440;2080584243261 -51 27025993814245384;-23467720248\
    29 -51 27025993812148736;5654945035183 -52 27025993812148232;-359813829015 -49 27025993810\
    051584;918565022643 -49 27025993810051136;2829714287247 -50 27025993805857280;-15884576276\
    23 -52 27025993805856832;15706996951 -44 27025993805856776;-9955429066161 -52 270259938037\
    60128;136442321563 -52 27025993803759624;-6541902266533 -52 27025993801662976;106471126115\
    89 -52 27025993801662528;2732893645419 -52 27025993749234176;1385780682605 -49 27025993749\
    233728;76692107849 -47 27025993749233672;-834401923111 -51 27025993747137024;-277563826417\
    99 -52 27025993747136520;-6874647478361 -52 27025993742942720;9715292528185 -52 2702599374\
    2942272;-9698087242183 -52 27025993742942216;366148315653 -51 27025993740845568;1768402147\
    431 -49 27025993740845064;1018947868551 -52 27025993738748416;8727770854063 -52 2702599373\
    8747912;-378032529289 -48 27025993734554112;9124194253773 -51 27025993734553664;-794837762\
    2517 -52 27025993734553608;3346206105209 -52 27025993732456960;1222321367079 -52 270259937\
    32456456;3624979281661 -51 27025993682125312;772840536969 -50 27025993682124864;-110196123\
    94373 -52 27025993682124808;-230983362989 -52 27025993671639552;2284873068247 -51 27025993\
    671639048;-421049207085 -50 27025993667445248;5483192976359 -52 27025993667444800;87549417\
    19655 -52 27025993667444744;1128648409003 -49 27025993665348096;-759841469007 -49 27025993\
    665347592;-2082143194039 -51 27025991803077120;816867834497 -52 27025991803076672;35613434\
    81939 -51 27025991803076616;9932656258307 -51 27025991800979968;1802392638357 -48 27025991\
    800979464;9155102351381 -52 27025991666762240;-1334506898213 -50 27025991666761792;-110513\
    14188673 -52 27025991666761736;9409921238807 -52 27025991599653376;-6413052496547 -52 2702\
    5991599652872;-1087733411765 -52 27025925568725504;38129964990645 -52 27025925568724993"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "43\
    62213150075 -50 27025925566628352;157474932023 -51 27025925499519488;3914747269425 -51 270\
    25925499518977;9535451534639 -50 27025925497421825;18946762171685 -52 27025925367398912;38\
    32443204397 -51 27025925367398401;7942914508525 -52 27025925365301760;-1945366909109 -50 2\
    7025925363204097;85284343769483 -52 27025925361106945;-3020038298215 -50 27025925231084032\
    \x3b3214616122875 -50 27025925231083521;244170067353 -47 27025925228986880;-954575216149 -\
    51 27025925228986369;-6508912617881 -51 27025925224792576;11291779274883 -51 2702592522479\
    2065;1076238871763 -52 27025925220598272;6096622706467 -49 27025925220597761;1477164143232\
    9 -52 27025925098963456;2008564863131 -51 27025925098962945;3723504876467 -52 270259250968\
    66304;-7676806421239 -52 27025925094769152;7402118846211 -50 27025925094768641;-1906043840\
    2195 -52 27025925092672000;-5179242836755 -51 27025925092671489;5154713370883 -51 27025925\
    090574848;-1240706788865 -52 27025925086380544;5716006513827 -50 27025925086380033;-368583\
    578637 -50 27025925084283392;5936448903271 -50 27025925084282881;-385091808123 -47 2702592\
    5082186240;1176072369039 -49 27025925029757440;16884893196649 -51 27025925029756929;585241\
    0387361 -51 27025925027660288;1408841797347 -49 27025925027659777;1825803718133 -50 270259\
    25023465984;-13828775692543 -51 27025925023465473;1890990857147 -52 27025925019271680;-452\
    8451807649 -51 27025925019271169;8952694787195 -51 27025925015077376;4771537630895 -51 270\
    25925015076865;16955386395325 -52 27025925012980224;36028788201913 -52 27025925012979713"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 651).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0962Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.rows).drop 139).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 139 512
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice003.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 651).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029
end
end

/- ENReplay.Coefficients.Merge01Part0481Slice030 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-304861107377 -52 27025924962648576;-\
    1479733463845 -50 27025924962648065;6745465819341 -51 27025924960550913;4687157133709 -51 \
    27025924956356609;3409742655109 -52 27025924952162816;-391962684387 -46 27025924952162305;\
    48273021569 -43 27025924947968512;1320711185309 -49 27025924947968001;2413139782515 -51 27\
    025924945871360;1241947549637 -48 27025924945870849;24918346133587 -52 27025924943773697;1\
    4866743908813 -52 27025923219947520;-10312459301843 -51 27025923219915264;-6679752261495 -\
    52 27025923215753216;-1021512202229 -51 27025923215720960;59829706875 -46 2702592321365606\
    4;157423042983 -52 27025923213623808;4293547634685 -52 27025923077341184;1260509236231 -5\
    2 27025923077308928;4910318048683 -52 27025922945220608;13347361238255 -52 270259229451883\
    52;-3460986466215 -52 27025922876014592;-1013043479719 -51 27025922875982336;-51792563457\
    5 -51 27025921273761792;9314730573447 -52 27025920936148992;-1613758159565 -52 27025920936\
    120320;-11782728556737 -52 27025920804028416;2203131586917 -52 27025920803999744;208806521\
    7123 -50 27025920667684864;-412786243189 -48 27025719343186432;-32496599695173 -52 2702571\
    9343185984;-62076650191395 -52 27025719343185921;1303520980533 -47 27025719343185920;78417\
    70835483 -51 27025719338995712;24357689442699 -52 27025719338992128;6387374359955 -52 2702\
    5719338991680;-3523093676403 -51 27025719338991624;24187560947285 -52 27025719338991617;-9\
    948740843455 -50 27025719338991616;10779919803873 -52 27025719208972288;-9984338288729 -5\
    2 27025719208968704;6489997946953 -51 27025719208968256;13611874226531 -50 270257192089682\
    00;64342140752781 -52 27025719208968193;8773395100731 -51 27025719208968192;-4658318387154\
    3 -52 27025719206871552;-3743011390775 -50 27025719206871104;17505952658487 -51 2702571920\
    6871041;-7148430148665 -50 27025719206871040;2293126718963 -50 27025719204777984;143470268\
    26977 -51 27025719204774400;69065522531691 -52 27025719204773952;-19597660730341 -51 27025\
    719204773896;15031061681367 -52 27025719204773889;-2520703785393 -48 27025719204773888;-23\
    57471117915 -50 27025719200583680;-22261028205669 -51 27025719200580096;7140451430753 -52 \
    27025719200579648;2716728044991 -48 27025719200579592;2651560904503 -50 27025719200579585;\
    -2253904632243 -50 27025719200579584;-32567288059609 -52 27025719137669120;-1257342181340\
    9 -50 27025719137665536;7072122897245 -51 27025719137665088;27291469760387 -51 27025719137\
    665032;-60841543928483 -52 27025719137665025;-129494083851 -48 27025719137665024;-59440303\
    20969 -52 27025719133474816;-5230680128637 -50 27025719133471232;37216398055109 -52 270257\
    19133470784;4010202957411 -49 27025719133470728;17970172604251 -51 27025719133470721;-1073\
    6852498195 -50 27025719133470720;-23518328121763 -51 27025719131374080;5624751019187 -52 2\
    7025719131373632;-14324690228867 -51 27025719131373569;10426001409645 -51 2702571913137356\
    8;-19780497272617 -52 27025719007645696;-4526664231779 -51 27025719007642112;4510985697246\
    9 -52 27025719007641664;-10131638436079 -51 27025719007641608;11171283261085 -52 270257190\
    07641601;16143446894187 -51 27025719007641600;-3521082799469 -50 27025719005548544;-655695\
    37196467 -52 27025719005544960;18153037442019 -52 27025719005544512;18230420918941 -51 270\
    25719005544456;-5107593176437 -51 27025719005544449;-5021830225691 -49 27025719005544448;-\
    18794928549803 -51 27025719003451392;4537256920867 -52 27025719003447808;35384280779991 -5\
    2 27025719003447360;20075547248201 -51 27025719003447304;-53784582168603 -52 2702571900344\
    7297;24453483567617 -51 27025719003447296;-11096292900389 -51 27025718999257088;-361010971\
    7365 -50 27025718999253504;-8896439730753 -52 27025718999253056;-2653651611935 -49 2702571\
    8999253000;-11796975152685 -52 27025718999252993;-24503893230741 -51 27025718999252992;-37\
    55173550139 -49 27025718997159936;-10343302887859 -52 27025718997156352;-18036384610665 -5\
    2 27025718997155904;-363889748975 -50 27025718997155848;515308712593 -48 27025718997155841\
    \x3b-21864233465611 -50 27025718997155840;6698953133823 -52 27025718995059200;15706996951 \
    -44 27025718995058752;-6651430729679 -52 27025718995058689;18793265623855 -52 270257189929\
    65632;22679307549747 -52 27025718992961600;1381956370211 -49 27025718992961544;19609280444\
    63 -51 27025718992961537;9194952502403 -51 27025718936342528;-13787987848281 -52 270257189\
    36338944;13398682749473 -51 27025718936338496;-27831602438633 -51 27025718936338440;-60674\
    53823855 -51 27025718936338433;20405910086899 -51 27025718936338432;-38419933143397 -52 27\
    025718932148224;682114957669 -49 27025718932144640;59764725175247 -52 27025718932144192;17\
    006853526837 -51 27025718932144136;7029530697353 -51 27025718932144129;-1008453077239 -50 \
    27025718932144128;-17995122378695 -52 27025718930047488;-26690089167151 -52 27025718930047\
    040;-23432409849349 -52 27025718930046977;-6872510100463 -50 27025718930046976;46199040151\
    65 -52 27025718925856768;-9955429066161 -52 27025718925853184;-363003826515 -50 2702571892\
    5852736;-2645001518731 -51 27025718925852680;217943854307 -50 27025718925852673;-654190226\
    6533 -52 27025718923756032;10647112611589 -52 27025718923755584;27728802830783 -51 2702571\
    8806319104;14666009593941 -52 27025718806315520;-11262150417889 -51 27025718806315072;-539\
    75460444713 -52 27025718806315016;2238013765247 -50 27025718806315009;591763806233 -50 270\
    25718806315008;-27112702422327 -52 27025718804221952;-4589378430931 -51 27025718804218368;\
    -362550957941 -50 27025718804217920;23367119816719 -52 27025718804217864;-6998003610669 -5\
    1 27025718804217857;-3043974868613 -49 27025718804217856;-24002385019923 -52 2702571880212\
    4800;19274071580779 -52 27025718802121216;-6383337349721 -51 27025718802120768;-3922839922\
    59 -48 27025718802120712;4311268451083 -52 27025718802120705;10389073838083 -51 2702571880\
    2120704;-3789486308119 -52 27025718797930496;13620910564739 -52 27025718797926912;-7201257\
    960873 -52 27025718797926464;1592801168005 -49 27025718797926408;2876838389653 -52 2702571\
    8797926401;-1141766888127 -48 27025718797926400;-56753473788815 -52 27025718795833344;-371\
    78098193 -51 27025718795829760;24461318056449 -52 27025718795829312;-3708473168643 -50 270\
    25718795829256;8793476172787 -52 27025718795829249;-267908441921 -50 27025718795829248;-18\
    68330001721 -51 27025718793736192;-230983362989 -52 27025718793732608;-3378631486023 -52 2\
    7025718793732160;-3773648219923 -51 27025718793732104;2641692922489 -50 27025718793732097;\
    1018947868551 -52 27025718791639040;5362538394185 -52 27025718791635456;8741356286859 -51 \
    27025718791635008;10338131161269 -52 27025718791634952;-16877731100067 -52 270257187916349\
    45;-1155930232591 -51 27025718789541888;-7046735222525 -52 27025718789538304;2373158148390\
    5 -52 27025718789537856;1592376375491 -52 27025718789537800;216068568757 -50 2702571878953\
    7793;1128648409003 -49 27025718787441152;-759841469007 -49 27025718787440704;397604349627\
    9 -52 27025718787440641;3346206105209 -52 27025718785347584;1222321367079 -52 270257187853\
    43552;30858598173 -46 27025718785343489;88855027113 -45 27025715182440448;2468438665001 -5\
    1 27025715182436864;10875100726031 -51 27025715182436416;6116954698835 -50 270257151824363\
    60;7215920454185 -51 27025715182436353;-427855786417 -48 27025715182436352;-3025952637956\
    9 -51 27025715115331584;-8867912808631 -50 27025715115328000;14796802371757 -51 2702571511\
    5327552;-4410137332039 -48 27025715115327496;10653669278537 -51 27025715115327489;30942315\
    16715 -48 27025715115327488;3495431065465 -50 27025715113234432;4255878213187 -52 27025715\
    113230848;3081157504141 -51 27025715113230400;-1366177857849 -49 27025715113230344;-982171\
    1158551 -50 27025715113230337;-636227376405 -51 27025715113230336;18062397679667 -52 27025\
    715048222720;-21936308168969 -52 27025715048219136;5533003406545 -49 27025715048218688;122\
    28451648337 -50 27025715048218632;-42722365961007 -52 27025715048218625;31820860339753 -5\
    0 27025715048218624;-488761340081 -50 27025715046125568;-35095852766083 -52 27025715046121\
    984;2927802653355 -51 27025715046121536;17532898090057 -51 27025715046121480;967811346771\
    5 -50 27025715046121473;-66919440306411 -51 27025715046121472;45051898419 -47 270257150440\
    28416;-4124203854829 -50 27025715044024832;-12667754016581 -51 27025715044024384;134551368\
    25675 -51 27025715044024328;14032551899851 -51 27025715044024321;-21155028798047 -51 27025\
    715044024320;-34681245603993 -52 27025714914004992;-3958883958609 -50 27025714914001408;-3\
    0614517924387 -52 27025714914000960;-4688557836033 -50 27025714914000904;5125352905603 -5\
    2 27025714914000897;-28221512775405 -49 27025714914000896;-376914484193 -49 27025714911907\
    840;15333579959881 -51 27025714911904256;873875024501 -51 27025714911903808;588247865939 -\
    46 27025714911903752;232233523449 -50 27025714911903745;11107988716791 -50 270257149119037\
    44;480180492535 -51 27025714909810688;-1986734343979 -50 27025714909807104;-2399628752595 \
    -51 27025714909806656;8839638263827 -50 27025714909806600;-22110189053063 -52 270257149098\
    06593;4918717321119 -51 27025714909806592;-23873896371903 -51 27025714905616384;3414516385\
    8775 -52 27025714905612800;-577033680437 -49 27025714905612352;4203096486371 -51 270257149\
    05612296;404523418481 -47 27025714905612289;10414322881057 -51 27025714905612288;-68122051\
    08369 -51 27025714846896128;34851896513049 -52 27025714846892544;-517650261021 -48 2702571\
    4846892096;12457782666595 -51 27025714846892040;24905704340279 -52 27025714846892033;-5844\
    9183962539 -51 27025714846892032;-3001135033865 -49 27025714844798976;62045820324855 -52 2\
    7025714844795392;6876506910053 -51 27025714844794944;2667091264401 -49 27025714844794888;2\
    3268399049769 -51 27025714844794881;22311460285885 -50 27025714844794880;9026108138675 -5\
    1 27025714842701824;-8238025318587 -50 27025714842698240;13280177355331 -50 27025714842697\
    792;-7837478347701 -50 27025714842697736;16907021261959 -52 27025714842697729;115426082338\
    23 -51 27025714842697728;-1507754260207 -48 27025714838507520;1868156518373 -51 2702571483\
    8503936;133118196009 -50 27025714838503488;2649596722743 -49 27025714838503432;-8264129586\
    311 -50 27025714838503425;44511388927085 -51 27025714838503424;-4105946166357 -49 27025714\
    836410368;-13065822853553 -52 27025714836406784;-6028690355253 -51 27025714836406336;55950\
    70504939 -50 27025714836406280;-919907259091 -52 27025714836406273;-21102020729637 -51 270\
    25714836406272;29275136251363 -51 27025714779787264;-429572210657 -51 27025714779783680;30\
    632903658629 -52 27025714779783232;-21846082560737 -51 27025714779783176;80505229482891 -5\
    2 27025714779783169;8404312601299 -49 27025714779783168;-16105680659835 -51 27025714777690\
    112;-34865729616819 -52 27025714777686528;7985867881327 -50 27025714777686080;-5228857260\
    9 -45 27025714777686024;682672562795 -52 27025714777686017;-20979150622347 -50 27025714777\
    686016;-1916307226341 -51 27025714775592960;184769067267 -49 27025714775589376;-1602573145\
    101 -51 27025714775588928;10726632108249 -50 27025714775588872;-66498577656573 -52 2702571\
    4775588865;19962567562283 -51 27025714775588864;-6206349726759 -50 27025714771398656;19258\
    04809537 -52 27025714771395072;3651619153365 -49 27025714771394624;1422867546747 -50 27025\
    714771394568;11293953592877 -52 27025714771394561;-34595724688763 -51 27025714771394560;-1\
    82865830781 -48 27025714769301504;-57158961253949 -52 27025714769297920;-9927119923333 -5\
    1 27025714769297472;-5095490754749 -50 27025714769297416;-19225126974933 -52 2702571476929\
    7409;-15124835830015 -51 27025714769297408;-7241425021475 -52 27025714767200257;4108459383\
    3465 -52 27025714712678400;9875848041425 -51 27025714712674816;27711036489025 -51 27025714\
    712674368;14015397337907 -51 27025714712674312;-13149277126149 -51 27025714712674305;-5884\
    2795040243 -51 27025714712674304;-18243088216595 -51 27025714710581248;15525466199359 -51 \
    27025714710577664;-13578440254425 -52 27025714710577216;-15684488516435 -51 27025714710577\
    160;1037276730023 -49 27025714710577153;-5650451971665 -50 27025714710577152;-618426201107\
    85 -52 27025714708484096;-1523381638803 -48 27025714708480512;-59484390918247 -52 27025714\
    708480064;1831158022507 -51 27025714708480008;11485604084869 -52 27025714708480001;3992700\
    600447 -48 27025714708480000;-350542969363 -47 27025714704289792;38398355718951 -51 270257\
    14704286208;2021248539355 -50 27025714704285760;-1387360897541 -49 27025714704285704;-4229\
    104256241 -51 27025714704285697;-6248117426043 -50 27025714704285696;-2154450174631 -51 27\
    025714702192640;-14338564369 -50 27025714702189056;1521000014743 -48 27025714702188608;102\
    36364027191 -51 27025714702188552;2902037384677 -52 27025714702188545;2661722786875 -51 27\
    025714702188544;-20820301329071 -52 27025714700091393;-2622211830871 -52 27025714645569536\
    \x3b3452824848229 -50 27025714645565952;197740281777 -50 27025714645565504;7374947141553 -\
    50 27025714645565448;16332737243611 -52 27025714645565441;-12801332642665 -49 270257146455\
    65440;-8119924042879 -51 27025714643472384;3875125726759 -52 27025714643468800;73583942026\
    53 -51 27025714643468352;-9233153192065 -51 27025714643468296;8923961366529 -50 2702571464\
    3468289;3292280280009 -50 27025714643468288;-463511603029 -51 27025714641375232;-337381084\
    5643 -50 27025714641371648;4654775237941 -50 27025714641371200;-9032346715763 -51 27025714\
    641371144;-26096997213193 -52 27025714641371137;9551231148277 -49 27025714641371136;161498\
    68219431 -51 27025714637180928;27183512971415 -51 27025714637177344;2674513419303 -51 2702\
    5714637176896;1407095316561 -49 27025714637176840;-626437295939 -47 27025714637176833;1302\
    034406313 -49 27025714637176832;-2999814851047 -51 27025714635083776;-11915672783133 -51 2\
    7025714635080192;-431010619031 -47 27025714635079744;-3351217507499 -49 27025714635079688;\
    -802954190341 -47 27025714635079681;366689122433 -46 27025714635079680;-8719242117185 -52 \
    27025714632982529;-16727710787343 -52 27025714630885377;-2050136489883 -52 270257145113518\
    08;-363630164755 -51 27025714511348224;153218035513 -52 27025714511347776;-899792805933 -4\
    9 27025714511347720;540949345943 -45 27025714511347713;-40999856980111 -51 270257145113477\
    12;-5555176088207 -50 27025714509254656;8760445075395 -52 27025714509251072;1360369719912\
    3 -51 27025714509250624;-11817216220403 -51 27025714509250568;2914630913845 -52 2702571450\
    9250561;-32478946110583 -51 27025714509250560;1178884763003 -48 27025714507157504;-5895258\
    6777 -49 27025714507153920;-11447401563019 -51 27025714507153472;-5202242277609 -49 270257\
    14507153416;17081888760775 -51 27025714507153409;5369255333753 -48 27025714507153408;-1062\
    2053500225 -51 27025714502963200;-3780329632483 -52 27025714502959616;-8013585534179 -50 2\
    7025714502959168;2311571607921 -48 27025714502959112;25487494241351 -52 27025714502959105;\
    34011180491749 -51 27025714502959104;477516680229 -47 27025714500866048;-11519437321439 -5\
    1 27025714500862464;363084161159 -51 27025714500862016;-1129964222863 -48 2702571450086196\
    0;40339568727655 -52 27025714500861953;-7068638723607 -51 27025714500861952;-1596622991485\
    1 -52 27025714498764801;-3514460949657 -51 27025714496667649;8903321147507 -52 27025714494\
    570497;-2517386766245 -52 27025714490376193;30489078664839 -50 27025712900735488;-53175566\
    953015 -51 27025712900735040;21862991827073 -50 27025712900734977;-7278789416343 -47 27025\
    712900734976;-2609129459223 -51 27025712896544768;16466493135391 -51 27025712896541184;883\
    23346257 -47 27025712896540736;-50811779739679 -51 27025712896540680;-30588384451275 -51 2\
    7025712896540673;116288996836165 -50 27025712896540672;74713518713845 -51 2702571276652134\
    4;-80430139335965 -51 27025712766517760;-13902485440411 -49 27025712766517312;642424844948\
    61 -51 27025712766517256;18319491147761 -50 27025712766517249;85234760856845 -51 270257127\
    66517248;-11123348821767 -49 27025712764420608;3964006193251 -51 27025712764420160;5202490\
    62483 -47 27025712764420097;-20454664682225 -50 27025712764420096;-65928589984077 -51 2702\
    5712762327040;23093092142065 -51 27025712762323456;2121286084611 -48 27025712762323008;-13\
    165381952795 -49 27025712762322952;7258489904309 -50 27025712762322945;-10018655733481 -5\
    1 27025712762322944;-7617661519867 -50 27025712758132736;-15083543692621 -51 2702571275812\
    9152;-2151215487785 -50 27025712758128704;-5078476720861 -49 27025712758128648;44766480735\
    97 -50 27025712758128641;13455388666739 -51 27025712758128640;-2407049579665 -51 270257126\
    95218176;4302356424917 -49 27025712695214592;-15310407124009 -50 27025712695214144;-584016\
    483093 -50 27025712695214088;77018536313427 -51 27025712695214081;-47496475312529 -51 2702\
    5712695214080;-21610385957215 -51 27025712691023872;-2297580847995 -50 27025712691020288;-\
    23878145491981 -50 27025712691019840;2634618758277 -48 27025712691019784;1023325128695 -4\
    9 27025712691019777;-4709565946375 -51 27025712691019776;-21786115141485 -51 2702571268892\
    3136;-3842511433025 -50 27025712688922688;-3867909817237 -49 27025712688922625;-4228906371\
    089 -48 27025712688922624;-13926696767933 -51 27025712565194752;11128343253847 -50 2702571\
    2565191168;-48714598143163 -50 27025712565190720;5379878778693 -48 27025712565190664;-4051\
    6221689993 -51 27025712565190657;-2675951591591 -47 27025712565190656;11917861578305 -50 2\
    7025712563097600;49692400033687 -51 27025712563094016;-5093298885419 -50 27025712563093568\
    \x3b13180231831577 -50 27025712563093512;6627744113185 -49 27025712563093505"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-39056236450\
    5 -51 27025712563093504;962747377665 -47 27025712561000448;790050426025 -46 27025712560996\
    864;26601203916409 -51 27025712560996416;7941836822139 -51 27025712560996360;-316601959596\
    05 -51 27025712560996353;10792642734743 -48 27025712560996352;-4529095221007 -49 270257125\
    56806144;-4043112662199 -48 27025712556802560;3723780679149 -51 27025712556802112;-2193078\
    0884359 -51 27025712556802056;-1631010076567 -51 27025712556802049;-26994808888895 -50 270\
    25712556802048;-5312247694459 -51 27025712554708992;5700606290611 -51 27025712554705408;52\
    06059487963 -51 27025712554704960;41612214446549 -51 27025712554704904;-4797251392027 -51 \
    27025712554704897;-12043957434959 -50 27025712554704896;38625818782945 -51 270257124938915\
    84;-18001951251871 -51 27025712493888000;-1653731750757 -47 27025712493887552;-17626929046\
    843 -49 27025712493887496;3051337242319 -46 27025712493887489;1590104323383 -50 2702571249\
    3887488;-13021247801157 -51 27025712489697280;-21172282040627 -51 27025712489693696;-98480\
    44975373 -49 27025712489693248;2143716167609 -48 27025712489693192;26957703172643 -51 2702\
    5712489693185;9279644312131 -50 27025712489693184;280925285513 -48 27025712487596544;-2710\
    655924485 -50 27025712487596096;10959315907107 -51 27025712487596033;-22299467095695 -50 2\
    7025712487596032;-2125011802143 -47 27025710417711104;-4274320888485 -49 27025710417707520\
    \x3b-21270609859449 -52 27025710417707016;34433561652355 -52 27025710417707009;-2060044028\
    4017 -50 27025710417707008;-30352295387291 -51 27025710413545472;21344623283451 -51 270257\
    10413516800;24443567294103 -51 27025710413513216;50226463782709 -52 27025710413512768;-822\
    92453780953 -52 27025710413512712;24555993043665 -50 27025710413512705;4963885584133 -48 2\
    7025710413512704"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1163).take 237) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.rows).drop 139).take 237 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 139 237 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice003.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 14197).take 440) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows).drop 373).take 440 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 373 440
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 677
    (certificateNumeral% "297283348276558167588595919731390059662248913537546944707995230993636\
    1872068452706919604245325455789988031762558008678077614559929614741800504730586688329337\
    7328563037302969640470890401605603739286092685081112565583585559934477352840188065568635\
    989619677843232332216260117918314726899174872420111142378012672")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1163).take 237)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 14197).take 440) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15416714007391 -50 27025710409322496\
    \x3b261715102453 -51 27025710409318912;-1413003421183 -48 27025710409318408;-7827463624484\
    9 -52 27025710409318401;-53460943285087 -51 27025710409318400;559216093939 -50 27025710405\
    156864;7179368285921 -50 27025710405124608;42354418550345 -51 27025710405124160;-563192823\
    95063 -52 27025710405124097;-5730363701735 -49 27025710405124096;-1617787952789 -50 270257\
    10403059712;11091593452255 -51 27025710403031040;-21538655725419 -51 27025710403027456;-15\
    94194134051 -47 27025710403027008;5453737675423 -50 27025710403026952;4186553960391 -51 27\
    025710403026945;45991654205279 -50 27025710403026944;4920148700037 -50 27025710214316032;-\
    5801620159997 -50 27025710214287360;-9876123923357 -51 27025710214283776;-12840459607955 -\
    51 27025710214283328;20817253911091 -52 27025710214283272;-14889311115975 -51 270257102142\
    83265;-8013170281015 -51 27025710214283264;36812818682119 -51 27025710203830272;-133163490\
    3889 -49 27025710203801600;5872417388703 -51 27025710203798016;35446213827111 -51 27025710\
    203797568;15357653634047 -50 27025710203797512;476763036079 -52 27025710203797505;53477130\
    775583 -50 27025710203797504;-795173173679 -51 27025710201733120;-4682537635815 -51 270257\
    10201704448;-392174610565 -46 27025710201700864;205925611775 -47 27025710201700416;3528756\
    979513 -51 27025710201700360;26148684655701 -52 27025710201700353;-5314917489313 -50 27025\
    710201700352;-7227124457753 -51 27025710197538816;-3659471388327 -51 27025710197506560;-23\
    68950463073 -50 27025710197506112;-13860923504677 -52 27025710197506049;-44073759152907 -5\
    1 27025710197506048;2566387166971 -51 27025710195412992;-10361831357983 -51 27025710195408\
    904;-10139715903773 -52 27025710195408897;13751990283639 -50 27025710195408896;-9366641968\
    7 -51 27025650623709696;1658624252921 -52 27025650623709185;15831389737099 -52 27025650619\
    514881;125570675855 -50 27025650489495552;18946762171685 -52 27025650489491968;-3479791922\
    293 -52 27025650489491464;-6327122282095 -51 27025650489491457;7942914508525 -52 270256504\
    87394816;-1087733411765 -52 27025650485301248;-327473942491 -51 27025650485297160;84765077\
    51225 -52 27025650485297153;4362213150075 -50 27025650481106944;244170067353 -47 270256502\
    88168960;29446549572939 -52 27025650288164872;-6508912617881 -51 27025650286071808;1215556\
    9581885 -52 27025650286068224;-5018674213843 -51 27025650286067720;-1771493935411 -50 2702\
    5650286067713;-790760741221 -49 27025650283974656;3748270705321 -52 27025650283971072;-662\
    0283353303 -52 27025650283970568;20580149956913 -52 27025650283970561;-1438516815773 -50 2\
    7025650279780352;-19060438402195 -52 27025650279776768;1443003121027 -50 27025650279776264\
    \x3b-389877832357 -49 27025650279776257;3999747900687 -52 27025650275582464;-303052619364\
    9 -51 27025650275581953;1076238871763 -52 27025650273488896;-5057654571097 -52 27025650273\
    484808;654017962611 -50 27025650216865792;-357033660205 -47 27025650216862208;-51923771465\
    49 -52 27025650216861704;5295564240927 -52 27025650216861697;3723504876467 -52 27025650212\
    671488;5154713370883 -51 27025650212667904;-327528418097 -48 27025650206380032;-3685835786\
    37 -50 27025650206376448;6257646699695 -52 27025650206375944;17177426946083 -52 2702565020\
    6375937;-385091808123 -47 27025650204279296;5852410387361 -51 27025650086842368;-328630437\
    8619 -52 27025650086838784;7884752556123 -52 27025650086838280;-271188021033 -51 270256500\
    86838273;1825803718133 -50 27025650084745216;1490721635621 -51 27025650084741632;-85428330\
    51363 -52 27025650084741128;562395179103 -51 27025650084741121;10291207645487 -52 27025650\
    082648064;4713696857529 -52 27025650082643976;-3764892313549 -52 27025650082643969;-882628\
    693175 -52 27025650078453760;9233454762145 -52 27025650078449672;-4691074020647 -52 270256\
    50078449665;276927696473 -47 27025650074259456;3409742655109 -52 27025650074255872;-121720\
    4683109 -52 27025650074255368;-1796851964141 -51 27025650074255361;1890990857147 -52 27025\
    650072162304;20525169754181 -52 27025650072158720;-4778037884579 -50 27025650072158216;-97\
    626088845 -47 27025650072158209;4521851643627 -51 27025650070065152;4190617289147 -52 2702\
    5650070061568;7846500808585 -52 27025650070061064;-1438702939715 -50 27025650070061057;241\
    3139782515 -51 27025650067964416;3571227060587 -51 27025650067963905;16955386395325 -52 27\
    025650065870848;6562587354177 -52 27025650065866760;6009884454653 -51 27025650065866753;82\
    80917255905 -50 27025642033807360;520681059683 -51 27025642033775104;1464662441401 -50 270\
    25642033774656;387929101463 -51 27025642033774593;13923763617323 -51 27025642033774592;648\
    212496389 -51 27025642029613056;-163059228947 -49 27025642029584384;-709594986275 -50 2702\
    5642029580352;-5915548405851 -51 27025642029580296;474267301007 -50 27025642029580289;4902\
    3799449457 -51 27025642029580288;25193123332559 -51 27025641899589632;18968251400531 -51 2\
    7025641899560960;10997575773503 -50 27025641899557376;-7461214584003 -51 27025641899556928\
    \x3b4160500031259 -49 27025641899556872;-1480184526331 -50 27025641899556865;3988381053153\
    3 -51 27025641899556864;-9414050647839 -51 27025641897492480;-24762952533367 -51 270256418\
    97460224;576708629853 -50 27025641897459776;5724948476153 -50 27025641897459713;-426223943\
    4839 -51 27025641897459712;11351434280841 -51 27025641895395328;6330806906673 -51 27025641\
    895366656;-25983398841497 -51 27025641895362624;-20000896712649 -51 27025641895362568;4242\
    8044298739 -51 27025641895362561;-2795089327101 -50 27025641895362560;-10771447618709 -51 \
    27025641891201024;-9535255508727 -50 27025641891172352;5045840511843 -51 27025641891168320\
    \x3b24627087592969 -51 27025641891168264;-4786027523961 -50 27025641891168257;-17177850773\
    029 -51 27025641891168256;-1711280643205 -51 27025641698263040;-2210911428729 -50 27025641\
    698234368;-7039862195907 -51 27025641698230784;7494346108495 -50 27025641698230336;-293900\
    0877513 -48 27025641698230280;-9391479057119 -50 27025641698230273;-34610996546663 -50 270\
    25641698230272;-5658841574623 -49 27025641696165888;1603204225911 -49 27025641696137216;-9\
    462290063249 -51 27025641696133632;-23370663484583 -51 27025641696133184;-7077887664853 -5\
    0 27025641696133128;-1269703382025 -48 27025641696133121;-6807345419067 -49 27025641696133\
    120;402850653799 -51 27025641694068736;-4424864411639 -51 27025641694040064;19320642237 -5\
    0 27025641694036480;28700954930309 -50 27025641694036032;2705052856395 -50 270256416940359\
    76;8089686170259 -50 27025641694035969;-29982268083809 -50 27025641694035968;945627584370\
    9 -51 27025641689874432;-1861567464749 -50 27025641689845760;-7084127944829 -51 2702564168\
    9842176;-1621065074345 -48 27025641689841728;-45604951877851 -51 27025641689841672;2018331\
    0992799 -50 27025641689841665;22058864342633 -51 27025641689841664;-5021547183591 -50 2702\
    5641685680128;10181862445011 -50 27025641685647872;22609473018551 -51 27025641685647424;39\
    40420360349 -51 27025641685647361;-15794375170165 -51 27025641685647360;-4000942349775 -5\
    0 27025641683582976;-1932957150993 -49 27025641683554304;-1985256055027 -50 27025641683550\
    720;-10124740034551 -51 27025641683550272;427725027357 -47 27025641683550216;-119222166185\
    65 -51 27025641683550209;-5098236667337 -50 27025641683550208;-1365537054551 -50 270256414\
    96936448;-4508432894183 -51 27025641496907776;7865530203885 -51 27025641496904192;-1214670\
    3485725 -51 27025641496903744;186903542525 -46 27025641496903688;2471256098859 -49 2702564\
    1496903681;-2542674056231 -50 27025641496903680;24659052198989 -51 27025641494839296;17658\
    52741427 -50 27025641494810624;-8564511075697 -51 27025641494807040;-51570930954137 -51 27\
    025641494806592;20580687718023 -51 27025641494806536;24510351495099 -51 27025641494806529;\
    12815504947365 -49 27025641494806528;12164992782051 -51 27025641492742144;-7830998674115 -\
    50 27025641492713472;-1195549191339 -50 27025641492709440;-29690937414947 -51 270256414927\
    09384;215631654485 -47 27025641492709377;-32435322181803 -51 27025641492709376;97847467697\
    05 -51 27025641488547840;-16948408415735 -50 27025641488519168;-1746514963833 -50 27025641\
    488515136;-4522370403609 -50 27025641488515080;-6066278512017 -50 27025641488515073;300067\
    62422837 -50 27025641488515072;882702761213 -46 27025641484353536;-4841369003095 -51 27025\
    641484324864;3990564718547 -50 27025641484321280;68665784299727 -51 27025641484320832;-446\
    7088488481 -51 27025641484320776;-5794116191755 -50 27025641484320769;-29396455604625 -51 \
    27025641484320768;-15468867161107 -51 27025641482256384;1747919387417 -50 2702564148222771\
    2;-1047528431611 -51 27025641482224128;23286838824953 -51 27025641482223680;2476132552124\
    9 -51 27025641482223624;-1340428932751 -49 27025641482223617;-41072287487659 -50 270256414\
    82223616;-3460025208033 -50 27025641478062080;-3996388519161 -51 27025641478029824;1683439\
    92113 -46 27025641478029376;-19914952417953 -51 27025641478029313;15783651132409 -51 27025\
    641478029312;6859832077797 -50 27025641475964928;2680565157247 -49 27025641475936256;60033\
    49903419 -50 27025641475932224;5498890964345 -50 27025641475932168;10673716368537 -51 2702\
    5641475932161;1495231686565 -47 27025641475932160;7911609028389 -51 27025637470404608;3800\
    9577951 -48 27025637470375936;-6712032277075 -51 27025637470371904;-31635028764495 -51 270\
    25637470371848;4431188418721 -51 27025637470371841;49496786426341 -50 27025637470371840;78\
    25851928359 -49 27025637468307456;3114545928139 -49 27025637468278784;42848566364919 -51 2\
    7025637468274752;-2342540189533 -50 27025637468274696;-11283856438451 -51 2702563746827468\
    9;126422473193817 -51 27025637468274688;9901047986425 -51 27025637466181632;1724633670665\
    1 -50 27025637466177544;966726643333 -48 27025637466177537;362976699163 -50 27025637466177\
    536;23427416871633 -51 27025637457821696;-3186817582889 -51 27025637457793024;259658431511\
    1 -49 27025637457788992;-10369887842195 -50 27025637457788936;4512779925937 -49 2702563745\
    7788929;-4139799615795 -51 27025637457788928;-14179213258623 -50 27025637403295744;-477582\
    0227243 -51 27025637403267072;-5844597542243 -49 27025637403263040;-38492252737005 -51 270\
    25637403262984;7837653578415 -51 27025637403262977;-39673205327817 -51 27025637403262976;-\
    46853484413359 -51 27025637401198592;-13593852119267 -51 27025637401169920;-1733117109530\
    1 -51 27025637401165888;7071846009479 -50 27025637401165832;-19450009205865 -50 2702563740\
    1165825;-91304276659583 -51 27025637401165824;6168683887733 -49 27025637399101440;51816684\
    9753 -46 27025637399072768;3526708446985 -48 27025637399068736;9961268082007 -50 270256373\
    99068680;-27365414184609 -51 27025637399068673;72986747934377 -51 27025637399068672;-22361\
    351017181 -51 27025637394878464;-2691393102881 -49 27025637394874376;-20798503925861 -49 2\
    7025637394874369;-54207066950273 -51 27025637394874368;-16432586226569 -51 270256373907128\
    32;520091010223 -46 27025637390684160;-32757611528701 -51 27025637390680128;-6458362110670\
    5 -51 27025637390680072;6891099656355 -50 27025637390680065;52859925549115 -51 27025637390\
    680064;-10122603992305 -50 27025637388615680;311356277327 -48 27025637388587008;-541925437\
    31929 -51 27025637388582976;-3045595565157 -50 27025637388582920;9330789394145 -49 2702563\
    7388582913;28233529398925 -51 27025637388582912;3088086829971 -49 27025637199872000;-22544\
    32266057 -51 27025637199843328;-8769079879149 -51 27025637199839296;1815047988281 -48 2702\
    5637199839240;508010821297 -51 27025637199839233;66827369728719 -50 27025637199839232;1774\
    9557404425 -51 27025637189386240;-38009291282145 -51 27025637189357568;-5951562619623 -50 \
    27025637189353536;-5576986905391 -51 27025637189353480;-34961422827701 -51 270256371893534\
    73;52877166439887 -51 27025637189353472;-1975950103819 -49 27025637187289088;5004188902780\
    1 -51 27025637187260416;75048344836273 -51 27025637187256384;-45738267265771 -51 270256371\
    87256328;-14820615633923 -50 27025637187256321;63894306027103 -51 27025637187256320;332138\
    9517499 -48 27025637180968960;3957748900695 -50 27025637180964872;-4081360586329 -51 27025\
    637180964865;21549755985047 -51 27025637180964864;-1376269116405 -51 27025437613887488;-79\
    82633656307 -52 27025437613883904;2099191508459 -52 27025437609689600;12532771362411 -52 2\
    7025437607592448;-5776387157351 -52 27025437605495296;-4198572308593 -52 27025427218333696\
    \x3b-4064001572921 -51 27025427218301440;-7775871203479 -51 27025427218300992;47537596765\
    3 -48 27025427218300936;-164113821275 -48 27025427218300929;-3478877664709 -48 27025427218\
    300928;27412996986585 -52 27025427212042240;983973351533 -49 27025427212013568;70398979512\
    459 -52 27025427212009536;-1787988918019 -49 27025427212009480;1575774088983 -47 270254272\
    12009473;19488190638831 -50 27025427212009472;26790278503493 -52 27025427151224832;-560514\
    6802263 -50 27025427151196160;-1387923665451 -49 27025427151192576;6840171559083 -52 27025\
    427151192128;-1222488547749 -51 27025427151192072;-19383179349801 -50 27025427151192065;-9\
    819142516607 -49 27025427151192064;-23569151907797 -51 27025427149127680;-12726301795225 -\
    51 27025427149095424;-1390255908939 -52 27025427149094976;1865008214325 -51 27025427149094\
    920;7498682670691 -50 27025427149094913;-12198323909657 -51 27025427149094912;-19869079514\
    71 -51 27025427144933376;21432843287443 -51 27025427144904704;-10243418147729 -51 27025427\
    144900672;73356370701 -51 27025427144900616;-2897182170743 -49 27025427144900609;-69708269\
    947001 -51 27025427144900608;-2263094484857 -50 27025427142836224;15065373460103 -51 27025\
    427142807552;1444745575427 -49 27025427142803520;-5296453392091 -50 27025427142803464;3957\
    238452771 -49 27025427142803457;1444646119667 -50 27025427142803456;-5925815809361 -52 270\
    25427077824512;4041682484211 -50 27025427077795840;22743234556249 -52 27025427077791808;-3\
    635602390205 -50 27025427077791752;-1904416133333 -48 27025427077791745;7870713445307 -50 \
    27025427077791744;7016586755815 -52 27025427075727360;2356366207463 -50 27025427075698688;\
    2218358066683 -52 27025427075694656;-6724533648625 -50 27025427075694600;-3892668689435 -5\
    1 27025427075694593;22023153608209 -51 27025427075694592;-23776732214411 -52 2702542701071\
    5648;-1941259144985 -51 27025427010686976;-3412557163379 -51 27025427010683392;-2005310942\
    5413 -51 27025427010682944;10602660801113 -50 27025427010682888;-37711936050853 -51 270254\
    27010682881;89075929972445 -51 27025427010682880;23505210881855 -51 27025427008618496;-404\
    905935845 -50 27025427008589824;-15589653905411 -51 27025427008586240;36216474502739 -52 2\
    7025427008585792;4123525608933 -48 27025427008585736;-1244911279935 -46 27025427008585729;\
    26409485642989 -49 27025427008585728;-10570353517799 -50 27025427006521344;-1671750867684\
    5 -51 27025427006489088;-2194689411211 -49 27025427006488640;-6354535497049 -51 2702542700\
    6488584;630483140659 -51 27025427006488577;-29427656395287 -51 27025427006488576;428234310\
    887 -51 27025427004424192;-18315103262921 -51 27025427004391936;17284790096747 -51 2702542\
    7004391488;-10004372567201 -50 27025427004391432;13786074032795 -50 27025427004391425;-505\
    73369403843 -51 27025427004391424;-67815118483265 -52 27025426876497920;5305467169763 -50 \
    27025426876469248;1721287672199 -51 27025426876465664;55569080684503 -52 27025426876465216\
    \x3b358004064055 -46 27025426876465160;-5852152307367 -50 27025426876465153;-310300396045 \
    -45 27025426876465152;-67476449462949 -52 27025426874400768;5546247609007 -50 270254268743\
    72096;22911296720325 -51 27025426874368512;29366832511441 -52 27025426874368064;-946891737\
    4967 -50 27025426874368008;12203219543199 -50 27025426874368001;2878402802101 -51 27025426\
    874368000;4621896612277 -52 27025426872303616;40781718991 -45 27025426872271360;-401526854\
    1517 -51 27025426872270912;5697177283049 -51 27025426872270856;964214794257 -48 2702542687\
    2270849;28692727346235 -51 27025426872270848;-15504079673817 -52 27025426870206464;-117058\
    9069447 -48 27025426870174208;33837600307 -42 27025426870173760;-6626064892045 -51 2702542\
    6870173704;-16008093534949 -50 27025426870173697;31632026811851 -51 27025426870173696;2785\
    2740830765 -52 27025426866012160;169464412711 -45 27025426865979904;24265880791525 -52 270\
    25426865979456;158423241067 -51 27025426865979400;1404583950045 -49 27025426865979393;3707\
    006135451 -49 27025426865979392;-35954858436699 -51 27025426748571648;9788322463869 -51 27\
    025426748542976;2034952999241 -48 27025426748539392;2276867178117 -49 27025426748538944;53\
    53403773971 -50 27025426748538888;501438493109 -48 27025426748538881;680314912001 -47 2702\
    5426748538880;3677069667813 -50 27025426746474496;1287783091205 -50 27025426746445824;-242\
    12435855503 -51 27025426746442240;17049999754859 -51 27025426746441792;17692712868057 -51 \
    27025426746441736;6326262016053 -51 27025426746441729;1410832502703 -51 27025426746441728;\
    -35040073158017 -51 27025426742280192;9233897443017 -50 27025426742251520;19759214242381 -\
    52 27025426742247488;-18503221453401 -51 27025426742247432;-1881970286909 -48 270254267422\
    47425;-4395283218413 -50 27025426742247424;-12929486727 -47 27025426740183040;-14265973576\
    635 -51 27025426740154368;18599754256633 -52 27025426740150336;-2039243829833 -48 27025426\
    740150280;-12869941300281 -51 27025426740150273;-1013174340641 -50 27025426740150272;-2561\
    3601234257 -51 27025426738085888;18945613186995 -51 27025426738057216;18646258851729 -52 2\
    7025426738053184;-1924642060415 -50 27025426738053128"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "10472111772533 -51 27025426738053121\
    \x3b6376350067825 -51 27025426738053120;38902439721141 -52 27025426735988736;-167421506876\
    45 -51 27025426735960064;-17544713872181 -51 27025426735956480;15533101029659 -51 27025426\
    735956032;621487264901 -50 27025426735955976;-5018867436749 -50 27025426735955969;25585454\
    868305 -51 27025426735955968;622061903003 -47 27025426731794432;2042475380707 -51 27025426\
    731765760;-6025617016419 -50 27025426731762176;5234703303977 -51 27025426731761728;-144486\
    0674437 -51 27025426731761672;-8289371947 -44 27025426731761665;5571575428925 -51 27025426\
    731761664;-4272204613641 -52 27025426729697280;-10821026961987 -51 27025426729665024;28796\
    7710539 -50 27025426729664576;-1265177300325 -48 27025426729664520;24539617458343 -51 2702\
    5426729664513;-48602655710809 -51 27025426729664512;-2946272113855 -50 27025426727600128;-\
    2846153186003 -51 27025426727571456;-749728866445 -52 27025426727567424;-6678331067293 -5\
    1 27025426727567368;5179370405981 -51 27025426727567361;-15898896234565 -51 27025426727567\
    360;1018642761217 -49 27025423124660232;16287031888437 -52 27025423057551368;906099055575\
    7 -51 27025422923366400;7148173455349 -49 27025422923337728;-10750879234529 -51 2702542292\
    3333696;26969221130883 -51 27025422923333640;-31336605065325 -51 27025422923333633;-500772\
    1821501 -49 27025422923333632;-43918277264521 -51 27025422921269248;10591328643051 -51 270\
    25422921240576;-541233912695 -48 27025422921236544;4972031393139 -48 27025422921236488;-13\
    5785632282309 -51 27025422921236481;-145003305046277 -51 27025422921236480;2450840410491 -\
    51 27025422917074944;343389816971 -49 27025422917046272;22013360349509 -51 270254229170422\
    40;19891793356167 -52 27025422917042184;-3222975806157 -48 27025422917042177"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice003.rows.length = 479 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1400).take 149) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0962Slice003.rows).drop 376).take 149 := by
  have h := PrefixCheckMain.two 376 149 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.leftWindowLength3 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 14637).take 433) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows).drop 301).take 433 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 301 433 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 582
    (certificateNumeral% "263947007862117502966034515492908135966595438066654192946226297120109\
    7068799721534549052882491118573725484874103084442171161779178699594168305762175058620158\
    7634823438161916821418861715308226446067455759402115287450204105581557989196742443436478\
    142982095618220110085839325830910214450746220803002807843444133")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1400).take 149)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 14637).take 433) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-9749676128359 -50 27025422917042176;\
    -17795762864519 -52 27025422856257536;13489307734851 -51 27025422856228864;-7497145387591 \
    -51 27025422856224832;12635754565805 -52 27025422856224776;-777889653899 -46 2702542285622\
    4769;21097451118785 -51 27025422856224768;7098828526823 -51 27025422854160384;131875124042\
    81 -50 27025422854131712;-13293392358183 -51 27025422854127680;-3417169303123 -51 27025422\
    854127624;26651508885285 -51 27025422854127617;112428628144135 -51 27025422854127616;-1192\
    5054006749 -51 27025422849966080;374804923961 -48 27025422849937408;-13405255042535 -50 27\
    025422849933376;-6946006845787 -50 27025422849933320;-18061476386607 -51 27025422849933313\
    \x3b-8372126463585 -51 27025422849933312;-17938559059605 -52 27025422847868928;13851031916\
    581 -51 27025422847840256;-3461957789529 -49 27025422847836224;-9939708929893 -51 27025422\
    847836168;20220189148083 -51 27025422847836161;448742391291 -51 27025422847836160;-7698894\
    227369 -52 27025422789115912;-166937316081 -48 27025422787018760;7775001028759 -50 2702542\
    2782857216;741275856401 -50 27025422782828544;-107524859859 -44 27025422782824512;13222742\
    241935 -51 27025422782824456;16290404831117 -51 27025422782824449;1987719223755 -51 270254\
    22782824448;-17865648209845 -52 27025422780760064;3402495375177 -51 27025422780731392;1997\
    714996229 -49 27025422780727360;-486170979597 -48 27025422780727304;-1279940965573 -51 270\
    25422780727297;-7064460933313 -49 27025422780727296;10699603516839 -52 27025422778630152;-\
    28804989746861 -51 27025422722039808;-10449033409019 -51 27025422722011136;8000992574079 -\
    50 27025422722007104;38361146073249 -51 27025422722007048;21866729746635 -51 2702542272200\
    7041;25718660211365 -50 27025422722007040;-1479710793051 -46 27025422719942656;-1285410653\
    8307 -50 27025422719913984;28833875770883 -51 27025422719909952;53617916162007 -52 2702542\
    2719909896;19624382939971 -50 27025422719909889;22709594900027 -50 27025422719909888;-2040\
    4495313607 -52 27025422715748352;-18100494649429 -51 27025422715719680;250053274327 -49 27\
    025422715715648;-1117489661973 -47 27025422715715592;8696419090827 -51 27025422715715585;1\
    5636742026277 -50 27025422715715584;5581621267545 -51 27025422713651200;61777853553 -44 27\
    025422713622528;-772050554971 -49 27025422713618496;39760016301455 -51 27025422713618440;-\
    54165764599819 -51 27025422713618433;11459452313477 -50 27025422713618432;2330454219721 -5\
    0 27025422711554048;-942720773367 -49 27025422711525376;1164107188655 -48 2702542271152134\
    4;-31010773789749 -51 27025422711521288;-10290706465181 -51 27025422711521281;684575312977\
    1 -48 27025422711521280;-27858728000201 -51 27025422709456896;-590311991435 -47 2702542270\
    9428224;-3045962302909 -49 27025422709424192;5542247269675 -51 27025422709424136;370761856\
    4095 -50 27025422709424129;-1486609013331 -46 27025422709424128;-23024745840047 -52 270254\
    22587822080;617374582075 -47 27025422587793408;-3067208184205 -49 27025422587789376;-24096\
    309640373 -51 27025422587789320;-7324614392229 -51 27025422587789313;-46893819888351 -51 2\
    7025422587789312;-31918710438621 -52 27025422585724928;21648194014235 -51 2702542258569625\
    6;-1436652616071 -50 27025422585692224;-15484056250097 -51 27025422585692168;-291621846285\
    5 -49 27025422585692161;17544371483147 -51 27025422585692160;-29454454167439 -52 270254225\
    81530624;6609964250041 -50 27025422581501952;2815869544201 -51 27025422581497920;142108514\
    62957 -52 27025422581497864;-3519369676365 -51 27025422581497857;-49620634959573 -51 27025\
    422581497856;1993825222195 -49 27025422579433472;943393869125 -48 27025422579404800;166024\
    71402923 -51 27025422579400768;-4495103849893 -50 27025422579400712;-2474267329415 -50 270\
    25422579400705;8256466539431 -51 27025422579400704;1051106851937 -52 27025422577336320;605\
    2091348437 -51 27025422577307648;-5981069453657 -51 27025422577303616;-1204090240251 -47 2\
    7025422577303560;-2011071113737 -50 27025422577303553;-3916661998685 -49 27025422577303552\
    \x3b-9398866475807 -51 27025422575239168;19857797240773 -51 27025422575210496;815059815188\
    5 -49 27025422575206464;-19606778627147 -52 27025422575206408;-1593599723421 -48 270254225\
    75206401;25499290445583 -51 27025422575206400;9942879741607 -52 27025422571044864;47375851\
    9325 -48 27025422571016192;-59260455719 -51 27025422571012160;-1543230883279 -51 270254225\
    71012104;-15081086762157 -51 27025422571012097;11181698542157 -50 27025422571012096;-39907\
    698781239 -52 27025422453604352;17965082648905 -51 27025422453575680;7568949285517 -51 270\
    25422453571648;2064109813723 -51 27025422453571592;-3819297993085 -50 27025422453571585;-1\
    7832934826441 -50 27025422453571584;-19968963827591 -51 27025422451507200;7226386377199 -4\
    9 27025422451478528;7298143931199 -49 27025422451474496;4005562065395 -50 2702542245147444\
    0;-1068366279399 -47 27025422451474433;20110805966649 -51 27025422451474432;-2673151332190\
    9 -51 27025422447312896;-4959867028835 -50 27025422447284224;379430747451 -49 270254224472\
    80192;-29068936028593 -52 27025422447280136;-3191769653715 -48 27025422447280129;161002414\
    5717 -51 27025422447280128;5900694584561 -49 27025422445215744;6224446770987 -50 270254224\
    45187072;-1780513614125 -50 27025422445183040;60956674001653 -52 27025422445182984;-148998\
    6457791 -47 27025422445182977;4829430584997 -48 27025422445182976;4901422081075 -51 270254\
    22443118592;-7489412878465 -50 27025422443089920;15963347075215 -51 27025422443085888;-173\
    25637740283 -52 27025422443085832;12405182581757 -51 27025422443085825;-19391844964269 -5\
    0 27025422443085824;84816656186699 -52 27025422441021440;-1761473950413 -51 27025422440992\
    768;-211084498101 -48 27025422440988736;100585404295685 -52 27025422440988680;130669052489\
    77 -50 27025422440988673;7226691206129 -51 27025422440988672;3591161049407 -52 27025422436\
    827136;5660644462487 -50 27025422436798464;10801020043591 -51 27025422436794432;-211369109\
    34063 -51 27025422436794376;-2753364392083 -51 27025422436794369;21554520575201 -51 270254\
    22436794368;35207489663833 -52 27025422432632832;12665242104747 -51 27025422432604160;1624\
    733791045 -50 27025422432600128;18282874065967 -51 27025422432600072;-4111635392673 -50 27\
    025422432600065;20920993120637 -51 27025422432600064;-16936099681221 -52 27025358498856960\
    \x3b29047442049745 -51 27025358498824704;-10650584952043 -50 27025358498824256;65498591515\
    01 -51 27025358498824200;-56071920743341 -51 27025358498824193;-33580266356607 -51 2702535\
    8498824192;-3309864680089 -51 27025358492565504;19223446267953 -51 27025358492536832;-1738\
    209760707 -48 27025358492532800;-33826735818357 -51 27025358492532744;2115238090095 -49 27\
    025358492532737;4613853374367 -49 27025358492532736;2246546361687 -50 27025358431748096;14\
    714560160563 -51 27025358431719424;-9102712688157 -51 27025358431715840;-9602261144587 -5\
    2 27025358431715392;25881767611853 -51 27025358431715336;-37880710086033 -50 2702535843171\
    5329;28443955843065 -51 27025358431715328;-9433783593 -51 27025358429650944;6615376684707 \
    -51 27025358429618688;-8499755669823 -51 27025358429618240;-356321483757 -51 2702535842961\
    8184;15971603899995 -51 27025358429618177;27395524994891 -51 27025358429618176;-7581252215\
    753 -51 27025358425456640;21569854058311 -51 27025358425427968;-82061316411 -47 2702535842\
    5423936;19912046906789 -51 27025358425423880;-26177360420983 -51 27025358425423873;-405998\
    71993331 -51 27025358425423872;-1011979772563 -50 27025358423359488;1784392933111 -47 2702\
    5358423330816;1201242657391 -48 27025358423326784;-280658952179 -46 27025358423326728;4264\
    55533721 -46 27025358423326721;-1309546971745 -48 27025358423326720;118932038699573 -52 27\
    025358291238912;19371440041979 -51 27025358291210240;9328448588357 -51 27025358291206656;-\
    14012355433161 -52 27025358291206208;-8267407853135 -50 27025358291206152;2214938959125 -5\
    0 27025358291206145;175212781873533 -51 27025358291206144;22068138918683 -51 2702535828914\
    1760;-2301654520527 -51 27025358289113088;-26286445347953 -51 27025358289109504;-205028446\
    89211 -51 27025358289109056;-3993585443345 -47 27025358289109000;474738484447 -50 27025358\
    289108993;-29905770763579 -51 27025358289108992;3770285091611 -51 27025358284947456;500871\
    04282221 -51 27025358284915200;-48796255014521 -51 27025358284914752;1734584807281 -47 270\
    25358284914696;-26623401381113 -51 27025358284914689;21685970936243 -51 27025358284914688;\
    -5737997770755 -49 27025358157021184;-962021411277 -48 27025358156992512;4917132761219 -5\
    0 27025358156988928;20243729652911 -51 27025358156988480;-20260450979327 -51 2702535815698\
    8424;21271888722189 -50 27025358156988417;-20553995888903 -50 27025358156988416;-193863368\
    07907 -51 27025358154924032;2748523089283 -50 27025358154895360;3548252494135 -49 27025358\
    154891776;29376129811861 -51 27025358154891328;-1001934836055 -51 27025358154891272;-25040\
    47480413 -49 27025358154891265;-5973289318899 -51 27025358154891264;-2811580108427 -51 270\
    25358150729728;3258780986273 -51 27025358150697472;-13720029628417 -51 27025358150697024;4\
    8921713155369 -51 27025358150696968;-2825216493247 -51 27025358150696961;-102728208835751 \
    -51 27025358150696960;874829997301 -47 27025358146535424;3450207152773 -50 270253581465031\
    68;2636699448375 -51 27025358146502720;11765620816685 -51 27025358146502664;-668867456131 \
    -47 27025358146502657;-2479791853415 -48 27025358146502656;-8566966311563 -51 270253580290\
    94912;17094480241001 -51 27025358029066240;3467836378429 -49 27025358029062656;-6533041361\
    8537 -51 27025358029062208;-31940815815271 -51 27025358029062152;16941724597487 -51 270253\
    58029062145;-5505230619945 -49 27025358029062144;23080951052847 -51 27025358026997760;1371\
    08179047 -50 27025358026969088;19969635606601 -50 27025358026965504;-1395878416339 -51 270\
    25358026965056;23987055826739 -51 27025358026965000;22769951714387 -51 27025358026964993;1\
    1455317921579 -49 27025358026964992;4370350569853 -49 27025358022803456;25265892498853 -5\
    1 27025358022774784;-18666645469635 -50 27025358022770752;-4151994373751 -48 2702535802277\
    0696;63080260515541 -51 27025358022770689;-60462254544923 -51 27025358022770688;-631286372\
    6255 -51 27025358020706304;25394720295565 -51 27025358020677632;-588772746171 -51 27025358\
    020673600;-5053701806287 -50 27025358020673544;-2871262717957 -49 27025358020673537;-26135\
    21145003 -50 27025358020673536;-33668727852051 -51 27025358016512000;31093537017869 -51 27\
    025358016483328;5421237398843 -51 27025358016479744;3909543865409 -49 27025358016479296;12\
    0935600628793 -51 27025358016479240;-36662780045687 -50 27025358016479233;8998171180635 -4\
    8 27025358016479232;-3865546145281 -50 27025358012317696;-3741849714519 -51 27025358012289\
    024;250402977433 -46 27025358012285440;2629050235435 -49 27025358012284992;4167267495799 -\
    51 27025358012284936;-8692791418607 -50 27025358012284929;-8700821084825 -49 2702535801228\
    4928;-13982190380539 -51 27025358010220544;12772149384481 -51 27025358010188288;-487487330\
    9793 -51 27025358010187840;-431850343667 -49 27025358010187784;-15760943043023 -50 2702535\
    8010187777;26991225778849 -50 27025358010187776;6866451303451 -50 27025358008123392;299728\
    1177679 -50 27025358008094720;-7813563549003 -51 27025358008090688;-220092822169 -50 27025\
    358008090632;-19637020186829 -51 27025358008090625;78540520280253 -51 27025358008090624;-1\
    1645270566929 -50 27025354203889664;3349812954343 -51 27025354203860992;7387746623007 -51 \
    27025354203856960;1924967612255 -47 27025354203856904;1170111271945 -49 27025354203856897;\
    -128103376546169 -51 27025354203856896;-16614291593521 -51 27025354201792512;-153475165751\
    5 -50 27025354201759808;22900787389995 -50 27025354201759752;-37796450861387 -50 270253542\
    01759745;-31203463213589 -49 27025354201759744;22544057778965 -51 27025354197598208;195247\
    37030897 -51 27025354197569536;-732054393657 -49 27025354197565504;-13293965888275 -50 270\
    25354197565448;10666079782505 -50 27025354197565441;35099037133907 -51 27025354197565440;1\
    118683960063 -50 27025354136780800;27424505437129 -51 27025354136748096;2937038049631 -50 \
    27025354136748040;30667220457503 -51 27025354136748033;49573587748021 -51 2702535413674803\
    2;-1441753663225 -51 27025354130489344;-746597210361 -51 27025354130460672;215872915185 -4\
    5 27025354130457088;-14798057804057 -50 27025354130456640;-2052335269419 -47 2702535413045\
    6584;24623830723847 -49 27025354130456577;632203934981 -48 27025354130456576;845535397079\
    5 -50 27025354128392192;10183341422089 -51 27025354128359488;157047547251 -51 270253541283\
    59432;-9774238145005 -51 27025354128359425;-4824715414929 -50 27025354128359424;-119648427\
    867 -49 27025354002563072;3277225801683 -50 27025354002530368;14348445671389 -51 270253540\
    02530312;-37492311072705 -51 27025354002530305;60989869948281 -51 27025354002530304;-27753\
    096691387 -50 27025353996271616;86703890981777 -51 27025353996242944;22750494311887 -51 27\
    025353996239360;18883898093191 -51 27025353996238912;24998073158311 -50 27025353996238856;\
    -78755481874631 -51 27025353996238849;28932371783553 -48 27025353996238848;-4523507799444\
    9 -51 27025353994174464;-14681262044765 -50 27025353994141760;9883304354785 -50 2702535399\
    4141704;-9640233221269 -49 27025353994141697;-58843239020899 -50 27025353994141696;2428938\
    865353 -50 27025353989980160;2165560442551 -49 27025353989947456;19389347059537 -50 270253\
    53989947400;18771073305607 -51 27025353989947393;56759199889503 -51 27025353989947392;-444\
    57424322489 -51 27025353734127616;22366655589555 -51 27025353734098944;-9087016824651 -50 \
    27025353734095360;1918517970931 -48 27025353734094912;-4961722924563 -50 27025353734094856\
    \x3b-1729900803447 -50 27025353734094849;41098907416225 -51 27025353734094848;-31149042308\
    303 -51 27025353732030464;30531593154239 -51 27025353732001792;3276949347219 -50 270253537\
    31998208;8219369043527 -51 27025353731997760;42694921530291 -51 27025353731997704;-1295624\
    573575 -49 27025353731997697;-140736020552243 -51 27025353731997696;-38067716913569 -51 27\
    025353727836160;254837654635 -45 27025353727807488;-42672228308905 -51 27025353727803904;2\
    490391897241 -48 27025353727803456;-3136281067685 -49 27025353727803400;21671769762523 -5\
    1 27025353727803393;-31985696512093 -51 27025353727803392;14511782547853 -50 2702535372573\
    9008;1013966933431 -49 27025353725710336;6932053067091 -51 27025353725706752;809473705901\
    3 -50 27025353725706304;-6024734207929 -50 27025353725706248;-41789845422777 -51 270253537\
    25706241;25801342550331 -50 27025353725706240;-27505934689391 -50 27025353721544704;240575\
    34232597 -50 27025353721516032;8256559590285 -51 27025353721512448;-20055247481875 -51 270\
    25353721512000;2722133920409 -50 27025353721511944;31432446956517 -51 27025353721511937;-5\
    7913697982705 -49 27025353721511936;6411444454165 -51 27025353717350400;1837865368651 -46 \
    27025353717317696;50531593870683 -51 27025353717317640;-8462186106495 -50 2702535371731763\
    3;-42308215295991 -50 27025353717317632;-4856062535355 -48 27025353713156096;-581594158699\
    5 -50 27025353713127424;-17992444262827 -50 27025353713123840;-4717590106463 -49 270253537\
    13123392;-8236203157193 -51 27025353713123336;-163098452279 -48 27025353713123329;55902594\
    605943 -51 27025353713123328;-384494456143 -51 27023795262849088;-8380156449829 -51 270237\
    94860195904;-14691932801867 -52 27023794858098752;-421939142291 -51 27023794856001600;-335\
    158294261 -47 27023794849710144;-527577017755 -48 27023794847612992;-2463347410107 -50 270\
    23794725978624;-15290567333307 -52 27023794725978176;-18185214194831 -52 27023794721784320\
    \x3b15547074069639 -51 27023794721783872;-1528883526431 -51 27023794719686720;-29173526851\
    99 -52 27023794717590016;-15401392070391 -52 27023794717589568;1580270780651 -50 270237947\
    13395712;-2631375186599 -51 27023794713395264;9530613548513 -51 27023794711298112;-1142293\
    9408283 -52 27023794709201408;-2693685796167 -50 27023794709200960;-1041490401877 -50 2702\
    3794658869312;-8077006974309 -52 27023794646286400;1758418570895 -51 27023794642092544;-42\
    46719667323 -52 27023794642092096;2053202152481 -51 27023792712712256;-3421111342105 -52 2\
    7023792710615104;-2966814643537 -51 27023792708517952;-269165562981 -51 27023792574300672;\
    -202525873729 -47 27023792574300224;13363676813433 -52 27023657823895616;-951187172379 -5\
    1 27023657689677888;-9608616228159 -52 27023657689677832;341811366223 -52 2702365768967782\
    5;11670142840247 -52 27023657687580673;7296897975047 -52 27023657685483528;-424381450279 -\
    50 27023657555460160;28877766934683 -52 27023657551265800;4881599756251 -49 27023657551265\
    793;27407284848391 -52 27023657421242432;-1191785981261 -51 27023657421242376;-10161462262\
    31 -50 27023657421242369;-25280824048153 -52 27023657419145280;4547792118523 -49 270236574\
    19145224;-305812192487 -49 27023657419145217;7178358427765 -52 27023657417048128;113067470\
    147 -50 27023657417048072;5902569424153 -52 27023657412853824;1188157819729 -48 2702365741\
    2853768;-11251907966261 -52 27023657412853761;-3581520553261 -50 27023657410756672;-264500\
    1518731 -51 27023657410756609;2941608207077 -51 27023657408659520;1381956370211 -49 270236\
    57408659464;-7405254433829 -52 27023657354133568;12738606602601 -52 27023657354133505;-192\
    6551086485 -50 27023657349939264;-31695344815607 -52 27023657349939208;-18099654827689 -5\
    2 27023657349939201;15215734054389 -52 27023657345744960;-863590107609 -48 270236573457448\
    97;-27587236561861 -52 27023657341550656;-6651430729679 -52 27023657341550600"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "21794385430\
    7 -50 27023657341550593;10571741457997 -51 27023657339453504;1960928044463 -51 27023657339\
    453441;11276276080781 -52 27023657287024704;-1455293030437 -52 27023657282830400;-18045929\
    84411 -52 27023657282830344;18767824075743 -52 27023657282830337;11712515013295 -52 270236\
    57278636096;4579062044853 -52 27023657274441792;10338131161269 -52 27023657274441736;15923\
    76375491 -52 27023657274441729;8361067639345 -52 27023657272344640;-3773648219923 -51 2702\
    3657272344577;-17761493191567 -52 27023657270247488;9405394354211 -51 27023657219915840;-8\
    606143172163 -51 27023657219915777;2388791169071 -52 27023657215721480;-7485841523105 -52 \
    27023657215721473;20253344033697 -52 27023657211527169;16857380470143 -52 2702365720733292\
    8;2641692922489 -50 27023657207332872;216068568757 -50 27023657207332865;-3597726880257 -5\
    1 27023657205235776;-16877731100067 -52 27023657205235713;492205011151 -49 270236572031386\
    24;3976043496279 -52 27023657203138561;30858598173 -46 27023657201041409;-384494456143 -5\
    1 27023245507035200;-6399740887509 -52 27023245372817472;-6985435831689 -52 27023245238600\
    192;2661746312721 -51 27023245238599744;9777068005965 -52 27023245171490880;-1469193280186\
    7 -52 27023245167296576;258825080607 -51 27023245163102720;17777449875709 -52 270232451631\
    02272;-10068820009057 -51 27023245104382016;-421939142291 -51 27023245100187712;-217405613\
    1975 -51 27023245095993856;8299372099011 -51 27023245095993408;-335158294261 -47 270232450\
    93896256;-527577017755 -48 27023245091799104;-2867953808739 -52 27023244970164736;-2061405\
    9958749 -52 27023244970164288;-14354752092095 -52 27023244965970432;-3282045934453 -52 270\
    23244965969984;376222223129 -51 27023244963873280;-238138218695 -48 27023244963872832;-291\
    7352685199 -52 27023244961776128"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1549).take 168) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0962Slice003.rows).drop 13).take 168 := by
  have h := PrefixCheckMain.one 13 168 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.leftWindowLength3 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 15070).take 401) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows).drop 222).take 401 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 222 401 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 569
    (certificateNumeral% "569003898272414231388147352808213998689686043504290829687147333270531\
    1776271046034364955478608985635217090029028165722391851282173587131890541742717268582317\
    69682518055913515327621695033438046110099044714183239935683246967660081032707456734809")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1549).take 168)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 15070).take 401) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15401392070391 -52 27023244961775680\
    \x3b292490597719 -49 27023244959678976;-41760620765 -51 27023244959678528;995289585213 -5\
    0 27023244957581824;-1294807282917 -50 27023244957581376;9530613548513 -51 270232449554842\
    24;-11422939408283 -52 27023244953387520;-2693685796167 -50 27023244953387072;-10414904018\
    77 -50 27023244903055424;1206793043909 -51 27023244892569664;-10490593062127 -52 270232448\
    90472512;1758418570895 -51 27023244886278656;-4246719667323 -52 27023244886278208;20532021\
    52481 -51 27023243225333824;-3421111342105 -52 27023243019812928;-2966814643537 -51 270232\
    42952704064;-269165562981 -51 27023242818486784;-202525873729 -47 27023242818486336;130412\
    18841925 -51 27023236782915584;2082776683055 -51 27023236782886912;-7651356675033 -51 2702\
    3236782882880;-50335762321631 -52 27023236782882824;-10894048964801 -51 27023236782882817;\
    2700045998573 -48 27023236782882816;-784547337921 -47 27023236778721280;-3237850986603 -5\
    1 27023236778692608;-6907261396729 -51 27023236778688576;15404655081729 -52 27023236778688\
    520;-3436377594405 -49 27023236778688513;16538429309231 -51 27023236778688512;-18915976436\
    397 -51 27023236715806720;4291729923787 -51 27023236715778048;8492901325623 -51 2702323671\
    5774016;64248942559281 -52 27023236715773960;-30130196551231 -51 27023236715773953;6929781\
    080481 -49 27023236715773952;3062688673061 -50 27023236711612416;4152847306829 -49 2702323\
    6711583744;3067642358721 -49 27023236711579712;28252842542967 -51 27023236711579656;-93024\
    09491187 -51 27023236711579649;-5975841673555 -50 27023236711579648;-22078416914061 -51 27\
    023236709515264;-7201849688317 -51 27023236709486592;-13312658256503 -51 27023236709482560\
    \x3b2247381223733 -51 27023236709482504;21404549694359 -51 27023236709482497;1970884188430\
    5 -50 27023236709482496;-3838903499131 -50 27023236644503552;-11055193867827 -51 270232366\
    44474880;-66003806821 -49 27023236644470848;-3415224946317 -50 27023236644470792;532736792\
    8401 -50 27023236644470785;13629424126057 -51 27023236644470784;7453982749239 -50 27023236\
    642406400;-1617917253297 -49 27023236642377728;-1177565505357 -47 27023236642373696;321044\
    5579143 -50 27023236642373640;-1304867692731 -48 27023236642373633;21197308393187 -51 2702\
    3236642373632;-8142681394143 -50 27023236581588992;-375934265387 -48 27023236581560320;-10\
    220225452059 -49 27023236581556288;-68026537014205 -52 27023236581556232;16198034128601 -4\
    9 27023236581556225;-6163859651597 -47 27023236581556224;6016582294599 -50 270232365773946\
    88;13156770834173 -51 27023236577366016;-13654005287437 -50 27023236577361984;-66406147699\
    15 -51 27023236577361928;13240073495181 -51 27023236577361921;5593348433021 -49 2702323657\
    7361920;-6466629980911 -49 27023236575297536;1978919262193 -48 27023236575268864;288675256\
    24535 -51 27023236575264832;-23013621291657 -52 27023236575264776;-27194619771447 -51 2702\
    3236575264769;-99677221827895 -51 27023236575264768;-531913391481 -49 27023236573200384;68\
    61709033611 -51 27023236573171712;18713753353349 -50 27023236573167680;-2488745742643 -51 \
    27023236573167624;-17710771557657 -51 27023236573167617;-38860854519425 -51 27023236573167\
    616;-9507201870787 -51 27023236571103232;-15654524068517 -51 27023236571074560;-1473237811\
    1861 -50 27023236571070528;7655914332513 -51 27023236571070472;4941826174605 -51 270232365\
    71070465;27107991857013 -50 27023236571070464;-6306710170041 -51 27023236514480128;-186140\
    58627981 -51 27023236514451456;913620958505 -46 27023236514447424;1637172396783 -49 270232\
    36514447368;-481914115307 -49 27023236514447361;44367260749417 -51 27023236514447360;15642\
    73074195 -48 27023236510285824;-1041249352469 -49 27023236510257152;6122004105985 -50 2702\
    3236510253120;-79758151979923 -52 27023236510253064;23757128186681 -51 27023236510253057;6\
    941899670485 -49 27023236510253056;8130596543077 -51 27023236508188672;-4740201102387 -51 \
    27023236508160000;57908508422473 -51 27023236508155968;4912554827611 -49 27023236508155912\
    \x3b-12879923963057 -49 27023236508155905;-23450109306593 -51 27023236508155904;1596027048\
    7465 -51 27023236506091520;84496643547 -46 27023236506062848;-206152514367 -49 27023236506\
    058816;-383810565949 -48 27023236506058760;-9790872715 -47 27023236506058753;200820348929 \
    -47 27023236506058752;-20367055070965 -51 27023236503994368;-2368897127379 -48 27023236503\
    965696;-4790381880331 -49 27023236503961664;-27512104965179 -52 27023236503961608;33505077\
    460493 -51 27023236503961601;-15341927945793 -51 27023236503961600;5899870118775 -51 27023\
    236501897216;14685171048163 -51 27023236501868544;-2529195015193 -50 27023236501864512;-41\
    552275632529 -52 27023236501864456;-3256330701925 -51 27023236501864449;511817080117 -47 2\
    7023236501864448;3745619525455 -50 27023236376068096;8344129201741 -50 27023236376039424;-\
    2916177329975 -51 27023236376035392;-12232478537501 -51 27023236376035336;1463042192179 -5\
    1 27023236376035329;-3076571990205 -51 27023236376035328;84201004429 -46 27023236373970944\
    \x3b4209182533827 -49 27023236373942272;4906506200795 -49 27023236373938240;-3362690563772\
    1 -52 27023236373938184;-12732670127995 -50 27023236373938177;-9987704196079 -49 270232363\
    73938176;-6200335216275 -51 27023236369776640;-3774973488883 -50 27023236369747968;-283388\
    6387583 -51 27023236369743936;15305416589643 -50 27023236369743880;6923078958057 -49 27023\
    236369743873;-1037322852963 -48 27023236369743872;-5904500746945 -51 27023236367679488;706\
    2362061673 -50 27023236367650816;-2054702641389 -49 27023236367646784;-7430647576011 -50 2\
    7023236367646728;-4241682755543 -51 27023236367646721;-13018372804793 -51 2702323636764672\
    0;-2907346597359 -51 27023236313153536;-1305230111353 -51 27023236313124864;1642685235921\
    5 -51 27023236313120832;4576547977579 -51 27023236313120776;-4175937111415 -51 27023236313\
    120769;17313157238601 -51 27023236313120768;14849980269813 -51 27023236308959232;-10591746\
    906695 -51 27023236308930560;-11513566936611 -51 27023236308926528;-550828232443 -46 27023\
    236308926472;9356170897899 -51 27023236308926465;-8234116518977 -50 27023236308926464;2970\
    254883451 -51 27023236306862080;-20496884731795 -51 27023236306833408;9166392722385 -51 27\
    023236306829376;-1072292940735 -47 27023236306829320;31232664747 -49 27023236306829313;-15\
    050151578609 -49 27023236306829312;1807458698427 -50 27023236304764928;-2642128074695 -49 \
    27023236304736256;-3475517184309 -51 27023236304732224;-19723897682519 -52 270232363047321\
    68;-1228951349459 -50 27023236304732161;16830641532837 -50 27023236304732160;-375471139919\
    51 -51 27023236302667776;19709385370029 -51 27023236302639104;9667546973469 -49 2702323630\
    2635072;-27869623069835 -52 27023236302635016;25182676151129 -51 27023236302635009;-141915\
    0534497 -47 27023236302635008;-9214063766445 -51 27023236300570624;99514775343 -51 2702323\
    6300541952;-3973585332339 -51 27023236300537920;6519752975051 -52 27023236300537864;-41316\
    08466133 -51 27023236300537857;324514558135 -44 27023236300537856;-13329921217633 -51 2702\
    3236296376320;299820595455 -51 27023236296347648;997602424405 -47 27023236296343616;106336\
    76082451 -50 27023236296343560;-5851086886097 -50 27023236296343553;-6692205255569 -50 270\
    23236296343552;1123246258391 -47 27023236294279168;797739055055 -47 27023236294250496;6921\
    91009039 -50 27023236294246464;21522465681023 -52 27023236294246408;14716855781069 -51 270\
    23236294246401;16941797995993 -50 27023236294246400;1571267179287 -51 27023232487948288;38\
    84277026781 -50 27023232487919616;1698894935973 -50 27023232487915584;-7337641248621 -50 2\
    7023232487915528;-27356616628381 -51 27023232487915521;16005182742507 -51 2702323248791552\
    0;124652584387 -50 27023232483753984;1408806833049 -49 27023232483725312;3845424594877 -5\
    1 27023232483721280;-1343239057243 -48 27023232483721224;1793614494455 -48 270232324837212\
    17;25464217829767 -51 27023232483721216;-6090316272409 -51 27023232353730560;-34129779111\
    5 -48 27023232353701888;3916934228499 -51 27023232353698304;10958946896591 -51 27023232353\
    697800;5724138374435 -50 27023232353697793;31821914500457 -50 27023232353697792;1685885228\
    8475 -51 27023232349536256;-746021978757 -46 27023232349507584;9143536165669 -51 270232323\
    49504000;-187925343891 -47 27023232349503552;5983010065895 -50 27023232349503496;-80322068\
    12331 -50 27023232349503489;-57112697355935 -51 27023232349503488;-5003287385879 -51 27023\
    232347439104;-4592359844087 -51 27023232347410432;654341670947 -49 27023232347406400;-3100\
    850094581 -50 27023232347406344;-34422200317909 -51 27023232347406337;39467000687013 -51 2\
    7023232347406336;14593686116799 -51 27023232345341952;3928247244869 -49 27023232345313280;\
    -1797683907599 -47 27023232345309696;-16256016225 -47 27023232345309192;13380467100537 -5\
    1 27023232345309185;33838985215135 -50 27023232345309184;18419480505513 -51 27023232286621\
    696;-4489262477801 -50 27023232286593024;4282998359961 -50 27023232286588992;-391939916756\
    7 -51 27023232286588936;9649836704137 -50 27023232286588929;-44589968553589 -51 2702323228\
    6588928;15451609784541 -51 27023232282427392;-19776072470263 -51 27023232282398720;-127182\
    74626311 -51 27023232282394688;-3361153197269 -51 27023232282394632;-9966910386167 -50 270\
    23232282394625;-25443764239821 -51 27023232282394624;3177976652561 -51 27023232278233088;-\
    12917820913505 -50 27023232278204416;-9361634837539 -48 27023232278200832;-40062207345713 \
    -51 27023232278200384;-9134998272953 -50 27023232278200328;69835721236373 -51 270232322782\
    00321;-30814310146617 -51 27023232278200320;7001046849945 -49 27023232276135936;5005855307\
    597 -49 27023232276107264;-6266510531511 -49 27023232276103232;137654466467 -49 2702323227\
    6103176;15674405618015 -50 27023232276103169;-39579778968145 -50 27023232276103168;3147011\
    353969 -50 27023232219512832;-5361606917123 -50 27023232219484160;5074935315923 -51 270232\
    32219480128;-122665983345 -48 27023232219480072;471132697919 -47 27023232219480065;-468043\
    1364383 -50 27023232219480064;18421935753737 -51 27023232215318528;-6164458288571 -49 2702\
    3232215289856;-34878975270857 -51 27023232215285824;-3164058825797 -50 27023232215285768;6\
    347371221367 -50 27023232215285761;20207524585205 -50 27023232215285760;4195286527477 -50 \
    27023232211124224;-9264334487383 -50 27023232211095552;33661917653331 -51 2702323221109196\
    8;8795384056577 -50 27023232211091520;16849020441213 -50 27023232211091464;-6208926524615 \
    -50 27023232211091457;59550065901835 -50 27023232211091456;1507475584187 -46 2702323220902\
    7072;-12826555586509 -50 27023232208998400;604229525189 -46 27023232208994368;-14858218975\
    55 -49 27023232208994312;1254062281203 -50 27023232208994305;251907612017 -51 270232322089\
    94304;21685964251555 -51 27023232206929920;-461012735659 -51 27023232206901248;81937762052\
    51 -50 27023232206897216;-1689059590003 -51 27023232206897160;-4343272087847 -51 270232322\
    06897153;18753270235735 -51 27023232206897152;3517031733831 -49 27023232018186240;-9183190\
    05583 -49 27023232018157568;-1389469350115 -50 27023232018153536;-2617103838323 -51 270232\
    32018153480;238266407179 -46 27023232018153473;-16864297754485 -51 27023232018153472;-2429\
    486510161 -49 27023232013991936;4657977346103 -49 27023232013963264;14265857014427 -51 270\
    23232013959232;-4799254132611 -51 27023232013959176;25267656071 -45 27023232013959169;2301\
    4811607449 -50 27023232013959168;13697035735005 -51 27023232009797632;22003092172863 -51 2\
    7023232009768960;1818228654019 -48 27023232009765376;-346893951985 -51 27023232009764928;-\
    13852256409821 -50 27023232009764872;7378078788749 -50 27023232009764865;-11047285600211 -\
    51 27023232009764864;3801146570985 -51 27023232007700480;-12927883654545 -50 2702323200767\
    1808;6388052971 -47 27023232007667776;-7101137148647 -49 27023232007667720;-1160067911011 \
    -50 27023232007667713;62175605823689 -51 27023232007667712;-275396126591 -47 2702323200560\
    3328;-44977138821821 -51 27023232005574656;-6862162616029 -49 27023232005570624;-491882169\
    8149 -51 27023232005570568;7281489669479 -51 27023232005570561;-20012292710835 -50 2702323\
    2005570560;-10841939505661 -51 27023231999311872;10298464162315 -50 27023231999283200;9560\
    164043499 -50 27023231999279168;-16592412110379 -51 27023231999279112;82614474767 -48 2702\
    3231999279105;-1088778154177 -50 27023231999279104;442371261291 -46 27023227991654400;5265\
    365462141 -50 27023227991625728;-4122160949133 -51 27023227991621696;-7013428073637 -51 27\
    023227991621640;-2850091556893 -50 27023227991621633;11349842167403 -50 27023227991621632;\
    -43025365024453 -51 27023227987431424;-9352130041869 -51 27023227987427392;3622258615131 -\
    50 27023227987427329;100593137449281 -51 27023227987427328;2416448240315 -50 2702322798116\
    8640;10043559868131 -51 27023227981139968;2113655832417 -49 27023227981135936;-34410011563\
    621 -51 27023227981135880;14440771830713 -51 27023227981135873;-116800413856635 -51 270232\
    27981135872;-13342255013501 -51 27023227790327808;-15421881026453 -51 27023227790299136;36\
    33807734397 -50 27023227790295552;9484886583251 -50 27023227790295048;1036771521583 -47 27\
    023227790295041;-29955633719521 -51 27023227790295040;4604298359649 -51 27023227786133504;\
    9109023884707 -50 27023227786104832;-5552450098791 -49 27023227786101248;-4896453900603 -5\
    1 27023227786100800;-9546839981489 -51 27023227786100744;41721812842525 -51 27023227786100\
    737;-2664785319939 -49 27023227786100736;-2887551603457 -50 27023227784007680;38119520318\
    7 -46 27023227784003648;2603395553353 -49 27023227784003585;-3896348454949 -49 27023227784\
    003584;-2898715615219 -51 27023227781910528;-3994335492703 -50 27023227781906944;477408193\
    613 -47 27023227781906433;-5313740516697 -51 27023227781906432;46050899504459 -51 27023227\
    779842048;6782005250321 -51 27023227779813376;5135654485037 -50 27023227779809792;34970702\
    63121 -51 27023227779809344;5955611948091 -51 27023227779809288;-36010774924699 -51 270232\
    27779809281;147380079951399 -51 27023227779809280;-2917940562461 -49 27023227775647744;-13\
    97864354595 -49 27023227775619072;2445225588695 -50 27023227775615040;-5324469949853 -51 2\
    7023227775614984;-8698361756163 -51 27023227775614977;-7105715015811 -48 27023227775614976\
    \x3b-18912831397101 -51 27023227773550592;-2266537661251 -49 27023227773521920;-2184431140\
    549 -51 27023227773518336;1928729427237 -50 27023227773517832;1964366561427 -49 2702322777\
    3517825;-2135022375301 -50 27023227773517824;-12878016696779 -51 27023227723190272;-497933\
    6617641 -51 27023227723186240;89189398127 -49 27023227723186177;-3077797516557 -48 2702322\
    7723186176;34994442486773 -51 27023227712733184;5399390279389 -50 27023227712704512;496704\
    0452301 -51 27023227712700480;1361082577491 -49 27023227712700424;-3191716332325 -51 27023\
    227712700417;7345311059103 -49 27023227712700416;-4451493505335 -50 27023227706441728;-162\
    12367701743 -51 27023227706413056;4846630477069 -51 27023227706409472;-15144362279717 -51 \
    27023227706409024;3195060658283 -51 27023227706408968;2257561481151 -50 27023227706408961;\
    -36892149438829 -50 27023227706408960;-567997688131 -48 27023227704315904;-3737131291735 -\
    51 27023227704311872;3382798793783 -49 27023227704311809;-178315088783 -45 270232277043118\
    08;-951187172379 -51 27023107933863944;13363676813433 -52 27023107929669640;-424381450279 \
    -50 27023107795451912;-25280824048153 -52 27023107728343104;8652424834421 -51 270231077283\
    43048;-3451802081 -46 27023107724148744;-7405254433829 -52 27023107598319680;717835842776\
    5 -52 27023107598319624;-1926551086485 -50 27023107594125376;10102435179549 -52 2702310759\
    4125320;15215734054389 -52 27023107589931072;6123484757337 -52 27023107589931016;-86495100\
    90157 -52 27023107587833920;-3581520553261 -50 27023107587833864;-2367215808963 -49 270231\
    07585736712;10571741457997 -51 27023107583639616;2941608207077 -51 27023107583639560;94053\
    94354211 -51 27023107464101952;-1455293030437 -52 27023107464101896;11276276080781 -52 270\
    23107459907592;11712515013295 -52 27023107455713288;6240436022055 -51 27023107453616192;62\
    90745892965 -51 27023107453616136;4376508426033 -52 27023107451519040;8361067639345 -52 27\
    023107451518984;-3597726880257 -51 27023107449421888;-8002429741077 -52 27023107449421832;\
    492205011151 -49 27023107447324680;-17761493191567 -52 27023107445227528;3594850876901 -5\
    1 27023103638929408;-41551089934461 -51 27023103638900736;564389111061 -45 270231036388971\
    52;1306039935723 -49 27023103638896648;-14563774747155 -49 27023103638896641;-394866273505\
    19 -50 27023103638896640;-1761647877317 -50 27023103634735104;-128446245839 -46 2702310363\
    4706432;73726082741 -48 27023103634702848;-21365743741941 -51 27023103634702344;-800175253\
    383 -49 27023103634702337;41496276734533 -51 27023103634702336;-290570766681 -49 270231035\
    04711680;1050714473899 -50 27023103504683008;-6655204883207 -50 27023103504679424;-2507726\
    26253 -50 27023103504678920;-35088099156857 -51 27023103504678913;73129878737281 -50 27023\
    103504678912;-5183128187679 -51 27023103500517376;-20167752551751 -50 27023103500488704;94\
    49615973465 -50 27023103500485120;41035182431423 -51 27023103500484616;-60667895471557 -5\
    1 27023103500484609;-136124310866837 -51 27023103500484608;50081315840425 -51 270231034963\
    23072;-393533706573 -48 27023103496294400;-27291194455229 -49 27023103496290816;1140392747\
    2877 -51 27023103496290312;76975144173801 -50 27023103496290305;36918416870221 -49 2702310\
    3496290304;2870116069987 -48 27023103437602816;12139521948039 -50 27023103437574144"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "149227\
    28559503 -50 27023103437570560;-90675194601727 -51 27023103437570056;39729777342097 -51 27\
    023103437570049;15439388391347 -51 27023103437570048;-16506085147357 -50 27023103433408512\
    \x3b7712742969667 -50 27023103433379840;-23267740754139 -51 27023103433376256;-99665519768\
    39 -50 27023103433375752;78287350290557 -51 27023103433375745;-55882662944891 -50 27023103\
    433375744;6771957480655 -49 27023103429214208;67985376494881 -50 27023103429185536;9013235\
    2414093 -50 27023103429181952;-49385765145505 -51 27023103429181448;-154864215665921 -51 2\
    7023103429181441;-131817767536149 -51 27023103429181440;5813747325041 -49 2702310342711705\
    6;-21436824722489 -50 27023103427088384;-89588699331901 -51 27023103427084800;331285894517\
    21 -51 27023103427084296;10258972551683 -49 27023103427084289;141118602321013 -51 27023103\
    427084288;2482384425979 -49 27023103370493952;-5882365425531 -48 27023103370465280;-115734\
    923421 -47 27023103370461696;-2513481176113 -51 27023103370461192;25161295104031 -51 27023\
    103370461185;-51802650333373 -50 27023103370461184;108926758069 -43 27023103366299648;1113\
    9123351183 -51 27023103366270976;35428033976349 -51 27023103366267392;-16408246831741 -50 \
    27023103366266888;5393587934013 -49 27023103366266881;20698144184229 -51 27023103366266880\
    \x3b13888792389633 -50 27023103362105344;-26374060765197 -51 27023103362076672;42314057718\
    873 -50 27023103362073088;32251102783155 -51 27023103362072584;-13658306345461 -50 2702310\
    3362072577;-14406783438189 -48 27023103362072576;-40175174265987 -51 27023103360008192;727\
    0171935861 -49 27023103359979520;-10961038188283 -51 27023103359975936;-30757259993983 -5\
    1 27023103359975432;-18678345917001 -51 27023103359975425;17939048270831 -51 2702310335997\
    5424"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1717).take 76) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0962Slice003.rows).drop 181).take 76 := by
  have h := PrefixCheckMain.one 181 76 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.leftWindowLength3 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 15471).take 465) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows).drop 111).take 465 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 111 465
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 541
    (certificateNumeral% "227601559308965692555258941123285599475874417401716331874858933308212\
    4710508418413745982191230823864573586742815891879405530046820283613206926262070667308673\
    327830226413841344598633364481934856102534025818807803136747402981104925895400706015232")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1717).take 76)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 15471).take 465) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15911534096853 -51 27023103357911040\
    \x3b10854820533547 -51 27023103357882368;-28231763294389 -51 27023103357878784;70877648124\
    53 -50 27023103357878280;6158831987361 -50 27023103357878273;3473020036979 -50 27023103357\
    878272;18685220815313 -51 27023103299190784;21529800766365 -51 27023103299162112;168288198\
    13115 -51 27023103299158528;-2686223724373 -49 27023103299158024;4092784324231 -49 2702310\
    3299158017;54700226308371 -51 27023103299158016;-7772949161923 -50 27023103294996480;-1083\
    2620516097 -51 27023103294967808;-9241704154623 -51 27023103294964224;3344984716755 -51 27\
    023103294963720;-9468758335283 -51 27023103294963713;-174382896333 -46 27023103294963712;5\
    116128845709 -50 27023103292899328;9851912133311 -51 27023103292870656;18975950911111 -50 \
    27023103292867072;21127137678313 -50 27023103292866568;-2485700985547 -48 2702310329286656\
    1;-4436180134239 -47 27023103292866560;137545893875 -47 27023103290802176;-8990397085537 -\
    50 27023103290773504;-2585898710729 -50 27023103290769920;2033133058319 -50 27023103290769\
    416;-8807721980141 -50 27023103290769409;-1849251544411 -51 27023103290769408;380329448667\
    91 -51 27023103169167360;31150912073453 -51 27023103169138688;19264039587965 -51 270231031\
    69135104;-1511777904799 -50 27023103169134600;906679551963 -45 27023103169134593;-25123971\
    196789 -49 27023103169134592;-15112034936045 -51 27023103164973056;4247257349765 -51 27023\
    103164944384;-8992006109711 -50 27023103164940800;35789021953519 -51 27023103164940296;141\
    38385041487 -50 27023103164940289;6405265009827 -51 27023103164940288;52142170548207 -51 2\
    7023103160778752;-8363947226947 -50 27023103160750080;-35822960317557 -50 2702310316074649\
    6;-2226396821311 -46 27023103160745992;28085252375971 -50 27023103160745985;2630972330457\
    1 -51 27023103160745984;-952634323009 -45 27023103158681600;19358104170873 -51 27023103158\
    652928;4034194226563 -47 27023103158649344;-2161977679807 -49 27023103158648840;-361692011\
    71847 -50 27023103158648833;-96985662550449 -51 27023103158648832;192911921161 -47 2702310\
    3156584448;647216587995 -48 27023103156555776;2079823929673 -48 27023103156552192;27475344\
    992727 -51 27023103156551688;-1552419542137 -47 27023103156551681;-4170908517097 -49 27023\
    103156551680;-3467271997425 -50 27023103154487296;-17538319862099 -51 27023103154458624;-1\
    267248380983 -50 27023103154455040;1208161930241 -51 27023103154454536;-15559246270163 -5\
    0 27023103154454529;33906976936195 -51 27023103154454528;-1232049877469 -51 27023103150292\
    992;737275341565 -49 27023103150264320;1314267218725 -51 27023103150260736;-4284615395641 \
    -49 27023103150260232;-7263611435833 -50 27023103150260225;10022734214263 -48 270231031502\
    60224;-9060794730465 -49 27023090754027520;-43300653605475 -51 27023090753998848;460918890\
    38709 -51 27023090753995264;357907326643 -44 27023090753994760;-35411253276395 -51 2702309\
    0753994753;1145031476863 -46 27023090753994752;2170591606893 -51 27023090749833216;2341966\
    7916689 -51 27023090749804544;-2415784469751 -51 27023090749800960;-8466959297109 -50 2702\
    3090749800456;14729673927021 -51 27023090749800449;120810892978905 -51 27023090749800448;1\
    5726438205483 -51 27023090619809792;-41839153629501 -51 27023090619781120;-8262777315739 -\
    51 27023090619777536;-7534402220621 -51 27023090619777032;-13522894457991 -50 270230906197\
    77025;20965149875583 -50 27023090619777024;17872477778491 -50 27023090615615488;-277194422\
    00063 -51 27023090615586816;-1749955265489 -51 27023090615583232;-347857174777 -48 2702309\
    0615582728;-16996260905183 -51 27023090615582721;-401441599465 -44 27023090615582720;-4349\
    48053303 -50 27023090611421184;-19302694574947 -51 27023090611392512;14385522493707 -51 27\
    023090611388928;3326750897815 -51 27023090611388424;6547047378721 -50 27023090611388417;-1\
    7110957376539 -50 27023090611388416;-16280245210227 -51 27023090552700928;-66591090167181 \
    -51 27023090552672256;3995817838663 -51 27023090552668672;-69785602081339 -50 270230905526\
    68168;41014201700683 -50 27023090552668161;-174295339970457 -51 27023090552668160;18704998\
    871429 -51 27023090548506624;-22180286876589 -51 27023090548477952;10993273213591 -51 2702\
    3090548474368;-79834670140757 -51 27023090548473864;90384799622209 -51 27023090548473857;-\
    173129244457919 -51 27023090548473856;10559613233927 -51 27023090544312320;1867338014143 -\
    47 27023090544283648;2279732707859 -48 27023090544280064;-6649625162521 -49 27023090544279\
    560;121144906587 -49 27023090544279553;70914693712885 -51 27023090544279552;-1693509605621\
    3 -50 27023090542215168;1735587403463 -50 27023090542186496;8784809763779 -50 270230905421\
    82912;7223950818191 -49 27023090542182408;-11987158446213 -50 27023090542182401;1414045136\
    5231 -49 27023090542182400;-11313725662581 -51 27023090414288896;-1586651650749 -50 270230\
    90414260224;-13379867907241 -51 27023090414256640;12664567460077 -51 27023090414256136;-27\
    34692206491 -49 27023090414256129;-297303486517 -50 27023090414256128;4103467439673 -49 27\
    023090410094592;-3700185525775 -50 27023090410065920;1884125746181 -51 27023090410062336;4\
    330598727081 -49 27023090410061832;-11640128797235 -50 27023090410061825;-7627157969279 -4\
    9 27023090410061824;4025191084069 -51 27023090407997440;-2580603455061 -50 270230904079687\
    68;7321291413403 -51 27023090407965184;-63784809210193 -51 27023090407964680;5939343616971\
    3 -51 27023090407964673;-16944519411525 -50 27023090407964672;1941714750853 -48 2702309035\
    1374336;8540230811649 -51 27023090351345664;-21678320386649 -51 27023090351342080;20178304\
    239379 -51 27023090351341576;14623951293353 -51 27023090351341569;58970804970527 -50 27023\
    090351341568;19281110170115 -51 27023090347180032;-15364048138565 -51 27023090347151360;-2\
    014003550075 -50 27023090347147776;3468557947889 -51 27023090347147272;35234998166425 -51 \
    27023090347147265;28279133185603 -50 27023090347147264;-32785342270937 -51 270230903429857\
    28;14828223572811 -51 27023090342957056;1766780614861 -50 27023090342953472;-163883423877\
    3 -50 27023090342952968;-7097926050537 -51 27023090342952961;-842205765751 -50 27023090342\
    952960;2829094482657 -51 27023090340888576;1171049842753 -48 27023090340859904;-3964328078\
    559 -51 27023090340856320;-111738136969293 -51 27023090340855816;743465588277 -50 27023090\
    340855809;-30370301167255 -51 27023090340855808;1593297053461 -49 27023090336694272;130833\
    76751307 -51 27023090336665600;-7956216975577 -50 27023090336662016;11804269919975 -51 270\
    23090336661512;-3131642264483 -49 27023090336661505;-16712264340929 -51 27023090336661504;\
    18231997682141 -51 27023090334597120;-1742110965209 -51 27023090334568448;-165025303525 -4\
    6 27023090334564864;17779474482607 -50 27023090334564360;-9461707103723 -51 27023090334564\
    353;12690984284685 -49 27023090334564352;7634935883817 -50 27023090284265472;-303124288911\
    55 -51 27023090284236800;20064206313963 -50 27023090284233216;-7268668368721 -51 270230902\
    84232712;24040380468023 -51 27023090284232705;-16991324965421 -50 27023090284232704;-16680\
    957161813 -51 27023090280071168;-31333269159457 -51 27023090280042496;22507166589965 -51 2\
    7023090280038912;-107427170687 -50 27023090280038408;-1157665265717 -51 27023090280038401;\
    -27736215196949 -49 27023090280038400;-8171815426897 -51 27023090275876864;-7910120217705 \
    -49 27023090275848192;-1276066638739 -50 27023090275844608;-9743822020311 -50 270230902758\
    44104;3825503666139 -50 27023090275844097;-20105330098957 -51 27023090275844096;-147246413\
    72097 -51 27023090273779712;-3792371781255 -51 27023090273751040;6390393632431 -49 2702309\
    0273747456;17740089292627 -50 27023090273746952;1368309223127 -50 27023090273746945;-11635\
    063234921 -50 27023090273746944;3800650229547 -49 27023090269585408;-2983147473677 -50 270\
    23090269556736;20060130162687 -51 27023090269553152;-2621289990465 -50 27023090269552648;5\
    204839878905 -50 27023090269552641;-25030936615795 -51 27023090269552640;6589232391121 -4\
    9 27023090267488256;-11008544030095 -50 27023090267459584;-3570886066001 -48 2702309026745\
    6000;-888312392693 -48 27023090267455496;-9634638089679 -51 27023090267455489;818302024167\
    65 -51 27023090267455488;20218651133455 -51 27023090265391104;-10406666953109 -51 27023090\
    265362432;-401362197231 -50 27023090265358848;-5485035378245 -51 27023090265358344;-994045\
    1367341 -51 27023090265358337;9105945916231 -48 27023090265358336;-2656482491731 -48 27023\
    088740761600;10649957038501 -51 27023088740732928;1871472640257 -49 27023088740729344;-394\
    9912879563 -49 27023088740728896;3651459319727 -48 27023088740728833;2098865230069 -51 270\
    23088740728832;-4152468595821 -51 27023088606543872;-3422410138593 -51 27023088606515200;-\
    4365574470399 -50 27023088606511616;-3836322511683 -49 27023088606511168;-21504334775847 -\
    51 27023088606511105;-3459827625041 -51 27023088606511104;-17827955281173 -51 270230884723\
    26144;46514892509197 -51 27023088472297472;8361320098207 -50 27023088472293888;-6509593922\
    05 -46 27023088472293440;-29324471469613 -50 27023088472293377;-51844652587887 -50 2702308\
    8472293376;-7090616126877 -50 27023088468131840;23695287624755 -51 27023088468103168;25572\
    25125753 -49 27023088468099584;6116012647545 -51 27023088468099136;19820897883765 -51 2702\
    3088468099073;-21227787929633 -50 27023088468099072;164249703497 -44 27023088463937536;238\
    0221356201 -48 27023088463908864;16717723780281 -51 27023088463905280;-314622567625 -46 27\
    023088463904832;8613870815365 -51 27023088463904769;26692158966121 -51 27023088463904768;-\
    5675566471637 -50 27023088405217280;42215969476059 -51 27023088405188608;22248218346707 -5\
    1 27023088405185024;32861151517483 -51 27023088405184576;6664218717171 -51 270230884051845\
    13;150727660097295 -51 27023088405184512;8824387193493 -51 27023088401022976;4806343011864\
    9 -51 27023088400994304;-6658815283159 -51 27023088400990720;-33556412031543 -51 270230884\
    00990272;32354935775921 -51 27023088400990209;37298818115653 -51 27023088400990208;1295381\
    2738683 -51 27023088396828672;-11860779718275 -50 27023088396800000;661230575527 -47 27023\
    088396796416;8230610111919 -49 27023088396795968;-4662226633965 -48 27023088396795905;-276\
    65582981595 -50 27023088396795904;11512145197611 -51 27023088394731520;12357106475567 -49 \
    27023088394702848;27929439609039 -51 27023088394699264;5877601814909 -51 27023088394698816\
    \x3b-16497295939235 -50 27023088394698753;105231555793771 -51 27023088394698752;-104205091\
    39735 -51 27023088270999552;-33498295476119 -51 27023088270970880;745145239483 -51 2702308\
    8270967296;6375734864937 -50 27023088270966848;-2424878968959 -49 27023088270966785;-63706\
    2496691 -45 27023088270966784;-2158637390639 -51 27023088266805248;-1362101339013 -48 2702\
    3088266776576;6994552392855 -51 27023088266772992;-11764630341237 -51 27023088266772544;62\
    25126211175 -50 27023088266772481;-3536081887899 -50 27023088266772480;-7542300873913 -50 \
    27023088262610944;8453287584627 -50 27023088262582272;21075251804879 -51 27023088262578688\
    \x3b-5300838576535 -48 27023088262578240;1360027592981 -51 27023088262578177;-381556771828\
    9 -51 27023088262578176;-15500729577385 -51 27023088260513792;9175684400279 -51 2702308826\
    0485120;14068140077443 -51 27023088260481536;14038005025543 -50 27023088260481088;56117477\
    67681 -50 27023088260481025;-95177877196165 -51 27023088260481024;-7447063796093 -51 27023\
    088256319488;17689983078973 -51 27023088256290816;-1120787686783 -48 27023088256287232;-17\
    50562429093 -50 27023088256286784;5103120466595 -51 27023088256286721;-25117816834497 -50 \
    27023088256286720;-16364358581147 -51 27023088203890688;1950575787057 -48 2702308820386201\
    6;7107568130793 -51 27023088203858432;21348116052681 -51 27023088203857984;-3436194724205\
    1 -51 27023088203857921;-92565574250469 -51 27023088203857920;-305948385001 -48 2702308819\
    9696384;-507496732411 -49 27023088199667712;16946740590575 -50 27023088199664128;-73992920\
    41959 -51 27023088199663680;6185613226837 -50 27023088199663617;-7968393758717 -51 2702308\
    8199663616;-22252138079167 -51 27023088195502080;34467939814005 -51 27023088195473408;-102\
    788717685 -46 27023088195469824;6906038720189 -50 27023088195469376;36626479695367 -51 270\
    23088195469313;-48719969489707 -50 27023088195469312;-23408984085117 -51 27023088193404928\
    \x3b-18839770742185 -50 27023088193376256;-7565618350165 -51 27023088193372672;-3017198252\
    1281 -51 27023088193372224;-4305045800435 -50 27023088193372161;316516179157 -47 270230881\
    93372160;-7606309738431 -51 27023088189210624;2675074342711 -50 27023088189181952;-5078021\
    992237 -50 27023088189178368;-36714409529105 -51 27023088189177920;-5942146810105 -50 2702\
    3088189177857;-3846360909875 -49 27023088189177856;12027578353679 -51 27023088187113472;-2\
    88136931089 -50 27023088187084800;-4825536635239 -50 27023088187081216;440892937807 -50 27\
    023088187080768;5356614775453 -49 27023088187080705;-20986552958227 -51 27023088187080704;\
    17693728352401 -50 27023081958543360;-76828985485351 -50 27023081958539776;-13928196982811\
    1 -51 27023081958539328;332346433971507 -51 27023081958539265;-49555583694577 -48 27023081\
    958539264;-14120319449069 -49 27023081952280576;53961734830341 -50 27023081952248320;50890\
    307415835 -50 27023081952247816;-79671562842379 -51 27023081952247809;25225163015987 -51 2\
    7023081952247808;-22823293118161 -50 27023081694302208;40792579661463 -50 2702308169429862\
    4;76582792473083 -51 27023081694298176;67072569824603 -51 27023081694298113;5313224386573\
    5 -51 27023081694298112;-131588002777413 -51 27023081683845120;54381375546331 -51 27023081\
    683816448;58007177019149 -51 27023081683812864;-133016652982969 -51 27023081683812416;-191\
    55549777743 -51 27023081683812360;-36456827186915 -50 27023081683812353;183753771286579 -5\
    1 27023081683812352;-13496792453477 -51 27023081677553664;34570897427903 -51 2702308167752\
    1408;28970591850437 -51 27023081677520904;-18251226471147 -51 27023081677520897;-191553132\
    150393 -51 27023081677520896;-18782018218269 -51 27023081675427840;5463593095805 -50 27023\
    081675424256;-17315826816893 -51 27023081675423808;18685354817579 -51 27023081675423745;-2\
    161536266163 -47 27023081675423744;7622693059987 -51 27022128475803648;-63244522403329 -5\
    1 27022128475799616;5663339756939 -51 27022128475799553;-6000335716929 -47 270221284757995\
    52;-23997004433613 -51 27022128469540864;192648714303 -46 27022128469512192;5456289046864\
    5 -51 27022128469508160;1590041738421 -48 27022128469508104;-56138389909659 -51 2702212846\
    9508097;143288964730561 -51 27022128469508096;1277646086621 -47 27022128274505728;-1125608\
    7708721 -51 27022128274477056;495202028969 -48 27022128274473472;-6878450844001 -51 270221\
    28274473024;16561954019277 -49 27022128274472968;25094492889927 -51 27022128274472961;-122\
    283736969603 -51 27022128274472960;-2926949244929 -47 27022128272379904;11471360099207 -5\
    0 27022128272375872;-2887299433381 -50 27022128272375809;-36415488823145 -51 2702212827237\
    5808;-616515093979 -51 27022128270282752;-4294817662129 -49 27022128270279168;196753252897\
    93 -51 27022128270278657;-4758686020363 -51 27022128270278656;-13894606491609 -49 27022128\
    268214272;-11498320409799 -51 27022128268185600;-822808602409 -51 27022128268182016;105210\
    3001487 -48 27022128268181568;-36776016917965 -50 27022128268181512;-6626421463411 -48 270\
    22128268181505;143005569020275 -51 27022128268181504;9196349779261 -51 27022128264019968;3\
    4267786305463 -51 27022128263991296;4504783235315 -50 27022128263987264;-654345219319 -48 \
    27022128263987208;7524700038403 -51 27022128263987201;-37979105349325 -51 2702212826398720\
    0;-905300798697 -48 27022128261922816;6726701955493 -49 27022128261894144;-1416541618877 -\
    51 27022128261890560;-45254416335483 -51 27022128261890056;1815194808629 -51 2702212826189\
    0049;15217896542565 -50 27022128261890048;-4765576917461 -50 27022128201105408;-337463957 \
    -47 27022128201076736;-9993440886277 -51 27022128201072704;327927154727 -48 27022128201072\
    648;-2806248794917 -50 27022128201072641;-1157003890407 -50 27022128201072640;780633537996\
    3 -50 27022128194813952;37098251201861 -51 27022128194785280;16191335054387 -51 2702212819\
    4781696;-18862634677 -51 27022128194781248;4368120704925 -50 27022128194781192;-6940505124\
    63 -49 27022128194781185;-965142800699 -49 27022128194781184;-1487094559671 -50 2702212819\
    2688128;2921808032839 -51 27022128192684096;7402470279653 -51 27022128192684033;4280803115\
    899 -51 27022128192684032;6242152472479 -49 27021862319980544;7208490918065 -49 2702186231\
    9951872;-32148447815285 -51 27021862319948288;-4073339928763 -49 27021862319947840;-869090\
    66205569 -51 27021862319947777;163109198396095 -51 27021862319947776;10889868638749 -50 27\
    021862252871680;-12291970799773 -50 27021862252843008;-800477170191 -50 27021862252839424;\
    -667272078889 -49 27021862252838976;7073275340737 -49 27021862252838913;-72066763920635 -5\
    1 27021862252838912;15350196031417 -51 27021862250774528;8631771107691 -51 270218622507458\
    56;1427010900945 -49 27021862250742272;-12295457618937 -51 27021862250741824;-617217189755\
    1 -49 27021862250741761;6802904324077 -51 27021862250741760;4288349712823 -49 270218621186\
    53952;-10676677015127 -51 27021862118625280;78408510980335 -51 27021862118621696;-31318589\
    738817 -51 27021862118621248;85817280710811 -51 27021862118621192;-21417703995271 -50 2702\
    1862118621185;126920530645 -50 27021862118621184;-4929642509457 -49 27021862116556800;1226\
    5526179067 -51 27021862116528128;6365882599365 -49 27021862116524544"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "3259271956909 -50 270\
    21862116524096;-6045167974895 -49 27021862116524040;-20668991387135 -51 27021862116524033;\
    -97103054310869 -51 27021862116524032;-26891281490387 -51 27021862114459648;-3070228763187\
    5 -51 27021862114430976;-16308855248759 -51 27021862114427392;-22279011793241 -51 27021862\
    114426944;11984012644179 -51 27021862114426881;-2450135059975 -47 27021862114426880;649423\
    94437 -46 27021862112362496;43997645287771 -51 27021862112333824;-6952072818065 -51 270218\
    62112330240;56456269374435 -51 27021862112329792;-61706329021055 -51 27021862112329736;177\
    84557978765 -49 27021862112329728;3392567188783 -48 27021861984436224;-18935138870085 -50 \
    27021861984407552;4682540909601 -48 27021861984403968;-10025160495201 -50 2702186198440352\
    0;-10773294121023 -50 27021861984403457;-23958277190729 -49 27021861984403456;11409356018\
    5 -50 27021861982339072;-8507399936257 -51 27021861982310400;-2637611527465 -49 2702186198\
    2306816;3127696907785 -51 27021861982306368;-5677798839299 -50 27021861982306305;737784457\
    3535 -50 27021861982306304;-4648468294837 -50 27021861978144768;7188217393853 -50 27021861\
    978116096;28709247160391 -51 27021861978112512;-41022564255553 -51 27021861978112064;14144\
    923847057 -50 27021861978112008;8482513326677 -51 27021861978112001;-87982505461421 -51 27\
    021861978112000;5157361837655 -51 27021861973950464;-122724355247 -45 27021861973921792;-1\
    7824181192549 -51 27021861973918208;13176291108375 -51 27021861973917760;-213278045149 -5\
    0 27021861973917697;101557545187 -43 27021861973917696;-2539363811635 -51 2702186191732736\
    0;-10406470632649 -51 27021861917298688;-15858382892601 -51 27021861917295104;992873965075\
    9 -51 27021861917294656;49907107982099 -51 27021861917294593;-111841299307091 -51 27021861\
    917294592;3060739821327 -50 27021861915230208;3960355867679 -51 27021861915201536"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 15936).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows).drop 64).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 64 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 15936).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "14951446164275 -50 27021861915197952;\
    -3085242144415 -51 27021861915197504;3907736605131 -51 27021861915197441;2746330252485 -4\
    7 27021861915197440;1275387052315 -48 27021861911035904;5696581109147 -51 2702186191100723\
    2;6178725115643 -49 27021861911003648;33112833893489 -51 27021861911003200;-3260299759494\
    5 -51 27021861911003144;6601022383903 -50 27021861911003137;-28338418128143 -50 2702186191\
    1003136;-4599225842809 -51 27021861906841600;5275725545489 -50 27021861906812928;217475414\
    3027 -51 27021861906809344;-13038153325657 -50 27021861906808896;194141027079 -50 27021861\
    906808833;-17698024149761 -51 27021861906808832;13842997756407 -51 27021861904744448;97410\
    2751393 -47 27021861904715776;-740396510755 -47 27021861904712192;-4077611033735 -49 27021\
    861904711744;313421246929 -51 27021861904711681;7017371769067 -48 27021861904711680;284881\
    1755711 -52 22518546229625352;5076113708543 -50 22518546229624904;7447353091569 -51 225185\
    46229624848;11159121581607 -51 22518546229624841;152797411241031 -52 22518546229624840;547\
    7830471019 -51 22518545961193480;-1726120735137 -52 22518545961189896;-99363638071027 -52 \
    22518545961189448;-58012875015683 -51 22518545961189392;-9499460961215 -51 225185459611893\
    85;-80037229092397 -51 22518545961189384;666459488685 -52 22518545959092744;-1942281765173\
    5 -52 22518545959092296;8534929688119 -51 22518545959092240;-543385117729 -49 225185459590\
    92233;181951485774877 -52 22518545959092232;15219155572253 -52 22518545952804872;234737546\
    5371 -51 22518545952800840;3307311343777 -50 22518545952800784;17321732367587 -52 22518545\
    952800777;187230962813985 -52 22518545952800776;-1000693016979 -52 22518545826975808;23860\
    346832981 -52 22518545826975752;-210982597099 -50 22518545826972224;7938848401843 -52 2251\
    8545826972168;36705707122349 -52 22518545826971776;71700756485059 -52 22518545826971720;24\
    2536583679 -49 22518545826971713;13850485962555 -52 22518545826971712;1712069051915 -50 22\
    518545826971664;10552829536339 -50 22518545826971657;29815783156119 -49 22518545826971656;\
    -1884055575259 -52 22518545824878656;-3334615151881 -50 22518545824878600;1750032055255 -5\
    2 22518545824875072;2363972890617 -51 22518545824875016;-49638776784647 -52 22518545824874\
    624;352625040899 -51 22518545824874568;-4576019597335 -52 22518545824874561;1125270729555\
    1 -51 22518545824874560;-15726611952991 -50 22518545824874512;2042006893347 -52 2251854582\
    4874505;-202702349216913 -52 22518545824874504;1664770306333 -51 22518545822777920;-609033\
    4225423 -51 22518545822777864;2261302682353 -52 22518545822777416;88882734071 -47 22518545\
    822777360;-3642848854653 -50 22518545822777353;-37530823087063 -51 22518545822777352;-2852\
    512551831 -51 22518545820680768;20152643005867 -52 22518545820680712;-7429280259117 -52 22\
    518545820680320;14192788695549 -51 22518545820680264;-2427644843029 -52 22518545820680257;\
    -26263437826475 -52 22518545820680256;3140765719053 -52 22518545820680208;-2326112640567 -\
    51 22518545820680201;22660585638855 -51 22518545820680200;-2579202421109 -52 2251854581858\
    7200;-1245213412545 -51 22518545818587144;-2560341272779 -48 22518545818583168;18201725442\
    705 -52 22518545818583112;1841880304177 -52 22518545818583105;-37271342869885 -51 22518545\
    818583104;-501561713391 -48 22518545818583056;-537515051699 -50 22518545818583049;-9476205\
    4114109 -52 22518545818583048;-8335109025807 -51 22518545816489992;-19255296408837 -52 225\
    18545816485960;1495013704289 -52 22518545816485904;-9510088629545 -51 22518545816485897;-3\
    2241466081135 -51 22518545816485896;-16489324435331 -52 22518545814392896;11107731927121 -\
    52 22518545814392840;580226204399 -52 22518545814388864;40623364139551 -52 225185458143888\
    08;-11766133473709 -52 22518545814388801;2772477610319 -49 22518545814388800;8802628451 -4\
    9 22518545814388752;1965163986697 -50 22518545814388745;11645289916647 -50 225185458143887\
    44;11230561956423 -52 22518545759863304;-6257789175355 -50 22518545759862856;100100439116\
    1 -51 22518545759862800;-3739163013053 -52 22518545759862793;644747795903 -52 225185457598\
    62792;-3754042206261 -51 22518545751478280;-61747297667 -45 22518545751474248;432962842333\
    9 -51 22518545751474192;-4709410653499 -52 22518545751474185;26687032438813 -51 2251854575\
    1474184;11891881229687 -52 22518545747284032;-5837128807977 -50 22518545747283976;-2037191\
    663743 -49 22518545747280000;721342275013 -50 22518545747279944;7244742369893 -52 22518545\
    747279937;14931916501731 -52 22518545747279936;-1594459785099 -51 22518545747279888;583861\
    6302711 -51 22518545747279881;-35652347457663 -51 22518545747279880;12390760196801 -50 225\
    18544082141192;-629134242683 -49 22518543813706248;-17502509816975 -52 22518543813705800;-\
    21413101474739 -52 22518543813705744;345049316465 -50 22518543813705737;-6524505908693 -5\
    2 22518543813705736;4645280246093 -52 22518543811609096;7248354108873 -52 2251854381160864\
    8;3165584213367 -52 22518543811608592;2110333581119 -50 22518543811608585;82501567745593 -\
    52 22518543811608584;-3837815246239 -50 22518543805317128;-4350514209139 -50 2251854367948\
    8064;-1612577843383 -52 22518543679488008;-5977264395837 -51 22518543677395008;18374185122\
    69 -50 22518543677394952;-16033859840881 -52 22518543677390976;-20896661392753 -52 2251854\
    3677390920;-2555457275791 -52 22518543677390913;21597317805395 -52 22518543677390912;-1054\
    4389181885 -52 22518543677390864;-460887761225 -52 22518543677390857;-12346141559931 -51 2\
    2518543677390856;-4687573171115 -50 22518543675293704;-5650797527677 -51 22518543673196608\
    \x3b1329610692623 -51 22518543673196552;3841295756417 -48 22518543671099456;-5071195208280\
    7 -52 22518543671099400;-10534259003207 -51 22518543669002248;6786206432293 -51 2251854366\
    6905152;13976102201381 -52 22518543666905096;511689597051 -48 22518477443043329;-130809562\
    3623 -47 22518477443039304;4511167620069 -52 22518477443039296;-1504073983731 -50 22518477\
    443039241;-24549554482501 -52 22518477443039234;-17122588220195 -51 22518477443039233;1533\
    940520871 -51 22518477440946177;16127633274569 -52 22518477440942593;52015428066445 -52 22\
    518477440942592;6699563826075 -51 22518477440942089;9925069456869 -51 22518477440942082;30\
    291096070553 -50 22518477440942081;1602693410361 -51 22518477306728449;17293389721405 -50 \
    22518477306724865;-16877107141369 -52 22518477306724864;22817386669881 -52 225184773067243\
    61;55457019090811 -52 22518477306724354;83626697085629 -52 22518477306724353;432195170955 \
    -47 22518477174607880;2353235665485 -50 22518477174607873;-581366425909 -50 22518477174604\
    289;32492116258015 -51 22518477174604288;43834110159403 -52 22518477174603848;971770601593\
    5 -52 22518477174603840;6157014651907 -51 22518477174603792;-1136068056205 -48 22518477174\
    603785;-76593836975475 -52 22518477174603784;5580831874993 -51 22518477174603778;117924368\
    752025 -52 22518477174603777;-8265577991061 -52 22518477172510728;3941313826647 -51 225184\
    77172510721;-54071846073093 -52 22518477172507137;-18156591129245 -52 22518477172507136;46\
    60117142457 -50 22518477172506696;-25943583346731 -52 22518477172506688;-7545887145273 -5\
    2 22518477172506640;-19035996258269 -52 22518477172506633;13960130960287 -52 2251847717250\
    6632;-79996573600759 -52 22518477172506626;-68961687192481 -52 22518477172506625;-25827293\
    578525 -52 22518477168316424;-6500721234447 -51 22518477168316417;26461793566067 -51 22518\
    477168312833;-33772123895531 -52 22518477168312832;14695167118003 -52 22518477168312392;17\
    401682333669 -52 22518477168312384;28193705737839 -52 22518477168312336;-12088673185453 -4\
    9 22518477168312329;-19120800340641 -51 22518477168312328;-16229910888617 -51 225184771683\
    12322;-80456460181029 -50 22518477168312321;19806405913 -48 22518477166219265;260194484739\
    55 -51 22518477166215240;-16193063579419 -51 22518477166215232;5343168661163 -50 225184771\
    66215177;-231545864917 -47 22518477166215170;-18164498097525 -49 22518477166215169;-139620\
    2288509 -50 22518477164122120;13388019858863 -52 22518477164122113;-7937649232971 -51 2251\
    8477164118529;52852760468401 -52 22518477164118528;2570055726747 -52 22518477164118088;246\
    38924788267 -52 22518477164118080;17120124307743 -52 22518477164118032;-6275904931409 -52 \
    22518477164118025;46836165650617 -52 22518477164118024;2822026065997 -50 22518477164118018\
    \x3b78652730359515 -51 22518477164118017;1001264607783 -51 22518477040390152;-418957507238\
    7 -51 22518477040390145;-727845380955 -47 22518477040386561;-5884472561745 -50 22518477040\
    386560;14864885785671 -52 22518477040386120;8861861672051 -52 22518477040386112;2767139603\
    937 -52 22518477040386064;-7087817678285 -52 22518477040386057;26480904776227 -51 22518477\
    040386056;2987019000627 -52 22518477040386050;-51850047893491 -52 22518477040386049;234290\
    3614845 -50 22518477038292993;-8830297662975 -51 22518477038289409;-8124167466119 -51 2251\
    8477038289408;2060005226415 -52 22518477038288905;-9185493987393 -52 22518477038288898;868\
    9531419093 -49 22518477038288897;3419914758829 -50 22518477034098689;8152463164351 -52 225\
    18477034095105;915485240871 -47 22518477034095104;-70678132293 -47 22518477034094601;77718\
    2648807 -49 22518477034094594;134551560913243 -52 22518477034094593;4612358278341 -51 2251\
    8477032001544;-955251115091 -51 22518477032001537;-538905169339 -48 22518477031997953;-416\
    25580998039 -52 22518477031997952;-788603938365 -49 22518477031997512;3092476649301 -50 22\
    518477031997504;-13944494751851 -51 22518477031997456;697766119819 -52 22518477031997449;-\
    13938463810403 -50 22518477031997448;10030960312829 -51 22518477031997442;-2806929370123 -\
    49 22518477031997441;246480330191 -48 22518477029904392;2372641801369 -51 2251847702990438\
    5;-12932142549195 -52 22518477029900801;25479317577639 -51 22518477029900800;376726838193\
    5 -51 22518477029900360;-1667617840023 -50 22518477029900352;4387138164433 -51 22518477029\
    900304;-2370733999919 -49 22518477029900297;8311854859129 -51 22518477029900296;-337982050\
    99205 -52 22518477029900290;-32423223122873 -51 22518477029900289;11713355997169 -52 22518\
    477027807233;-1461143935601 -50 22518477027803208;-4178295616803 -50 22518477027803200;317\
    728906793 -52 22518477027803145;-2752267658273 -52 22518477027803138;-16363366048857 -52 2\
    2518477027803137;7494279372233 -51 22518477025710081;7676330649169 -51 22518477025706497;-\
    381518767019 -50 22518477025706496;2696564686571 -51 22518477025705993;-2668036361253 -50 \
    22518477025705986;-1185613036177 -51 22518477025705985;10015288401373 -52 2251847294674944\
    0;-9377622239945 -50 22518472946745856;-24438771532715 -52 22518472946745345;-658201821935\
    1 -51 22518472944648704;24847951437393 -51 22518472944648193;-12511843207095 -52 225184729\
    38360832;-6524738720017 -52 22518472938357248;-14502803620315 -52 22518472938356737;647758\
    58666209 -52 22518472879636992;-2854453079009 -51 22518472879636481;-41366920058043 -52 22\
    518472877543424;-43307497891989 -52 22518472877539840;22361576730511 -51 22518472877539329\
    \x3b77319691772803 -52 22518472873345536;32784038246097 -51 22518472873345025;-37919592501\
    145 -52 22518472871251968;-3601989091695 -51 22518472871248384;-43620738386839 -50 2251847\
    2871247873;86425935597353 -52 22518472869151232;63633509866153 -52 22518472869150721;66119\
    16584539 -52 22518472745419264;4310100627791 -51 22518472745418753;-14829518457845 -52 225\
    18472737034240;-29167028172849 -52 22518472737030656;-18936235547667 -51 22518472737030145\
    \x3b23642635294915 -52 22518472734937088;40677621593131 -52 22518472734933504;-11485213117\
    585 -50 22518472734932993;1845415116739 -48 22518472730739200;-5454830882969 -52 225184727\
    30738689;-9762229587351 -52 22518443083300865;20495327055945 -52 22518443081203713;1026112\
    6333051 -52 22518442680648192;18390751984579 -52 22518442680647688;-12658483392599 -51 225\
    18442680647681;52370283996257 -52 22518442678551040;25743581762855 -52 22518442678550536;1\
    9042123624835 -51 22518442678550529;-8193180886911 -50 22518442672259080;-14908931007795 -\
    52 22518442672259073;10320057496317 -52 22518442668064832;9753601969483 -51 22518442668064\
    769;-12783086654061 -51 22518442665968128;19462710970593 -52 22518442665967624;-1748375304\
    9727 -52 22518442665967617;-9205682883527 -51 22518408585150976;31540490223799 -52 2251840\
    8585150472;18008049962145 -51 22518408583053376;62503048734109 -52 22518408515944512;-1410\
    5873710631 -51 22518408515944456;11323285774481 -52 22518408513847304;-4617878765595 -52 2\
    2518408320909824;-33604563989895 -52 22518408320909320;9374582455097 -50 22518408314618368\
    \x3b8225968209419 -51 22518408314617920;8786531190473 -52 22518408314617864;2198200911511 \
    -52 22518408312521216;3812488986345 -49 22518408312520712;13646250065421 -52 2251840830832\
    6464;-24332091981611 -52 22518408308326408;-7498160214593 -51 22518408306229760;1442957966\
    3 -44 22518408306229256;-2006558319529 -48 22518399995216384;-8737330472755 -51 2251839999\
    5215936;10706327503185 -51 22518399993118784;35535896844585 -52 22518399928107520;-5741681\
    8124901 -52 22518399928107072;-3257003308941 -51 22518399926009920;6696877087067 -49 22518\
    399923912768;21803371947887 -52 22518399730975232;-2146434324241 -50 22518399730974784;-87\
    12742113963 -52 22518399726780928;25457119365711 -52 22518399726780480;29106767643467 -52 \
    22518399724683776;-16982829704583 -52 22518399724683328;3027389545339 -51 2251839972258662\
    4;-55699658647741 -52 22518399722586176;7517616229231 -51 22518399718391872;-1933807497970\
    1 -52 22518399716295168;4874468600627 -52 22518399716294720;26848418477825 -52 22518395905\
    769480;-9005571025463 -50 22518395704442944;9920604967119 -52 22518395704442888;-112653240\
    04413 -50 22518395700248584;10316192726489 -50 22518395698151488;10146804833851 -51 225183\
    95698151432;105365133279209 -52 22518395637334024;-3534610658439 -50 22518395631042624;-20\
    451677376121 -51 22518395631042568;-119940297254809 -52 22518395436007432;14599264324135 -\
    51 22518395429716032;-5658538409929 -51 22518395429715976;4584756622669 -52 22518395427618\
    824;5608701036463 -50 22518395421327368;21867283547915 -52 22518133707244032;1147702711581\
    3 -51 22518133707243528;12604378937019 -51 22518133705146880;36895871668157 -51 2251813370\
    5146432;-10191935602059 -49 22518133638038016;-66340986355161 -51 22518133638037568;-11144\
    8857901777 -52 22518133638037512;36900645276285 -52 22518133635940864;38046400567073 -51 2\
    2518133635940360;5217453480097 -50 22518133505917440;15033015038807 -52 22518133505916992;\
    21608521995471 -52 22518133505916936;-4121093994227 -51 22518133503820288;907286239045 -5\
    1 22518133503819840;-52806948749697 -52 22518133501723136;-52504622754943 -52 225181335017\
    22688;1606041389181 -52 22518133501722632;-7082661589791 -51 22518133499625984;99894874746\
    7 -49 22518133499625480;19572861539057 -52 22518133497528832;20979897084187 -52 2251813349\
    7528384;-36570049080317 -52 22518133436711424;39170941806931 -52 22518133436710976;6946444\
    619415 -49 22518133436710920;10051904138121 -51 22518133434614272;-38635577068247 -51 2251\
    8133434613768;-12587790802635 -52 22518133430419968;19564475521707 -52 22518133430419520;-\
    4013821483467 -51 22518133430419464;29125355561975 -52 22518133428322816;21382075118605 -5\
    2 22518133428322312;459821090807 -47 22518125050204672;-7872893075399 -51 2251812505020108\
    8;4115058992781 -51 22518125050200640;-9377017988275 -50 22518125050200584;54417198526435 \
    -51 22518125050200577;64405004722177 -51 22518125050200576;-4116498294771 -51 225181250502\
    00192;25076125387477 -51 22518125050200129;-174530710663139 -52 22518125050200128;12611086\
    758349 -51 22518125050200073;-67889359526019 -51 22518125050200066;15821111124879 -50 2251\
    8125050200065;-53845097703301 -50 22518125050200064;84364459435325 -52 22518125046013952;6\
    584856534243 -51 22518125046010368;4033659392991 -50 22518125046009920;-151231856617 -45 2\
    2518125046009864;1017113426227 -48 22518125046009857;9331304481515 -51 22518125046009856;2\
    2992152669907 -50 22518125046006784;-4268556936523 -51 22518125046006336;43099287831513 -5\
    1 22518125046006280;-45675747421795 -51 22518125046006273;16013256009339 -52 2251812504600\
    6272;113160686210509 -52 22518125046005888;-11396624410547 -51 22518125046005832;-13552568\
    793027 -50 22518125046005825;105860303600739 -52 22518125046005824;299343911304451 -52 225\
    18125046005776;-78681873845269 -51 22518125046005769;51685612088469 -51 22518125046005768;\
    168919066860767 -52 22518125046005762;-103839832946703 -51 22518125046005761;2704704122057\
    1 -48 22518125046005760;-64948493315 -44 22518124915990528;4989130299105 -50 2251812491598\
    6944;105806473469 -49 22518124915986496;-3726685247765 -49 22518124915986440;48169219645 -\
    43 22518124915986433;-3452019074933 -49 22518124915986432;3093427026289 -50 22518124915983\
    360;-13138533851451 -51 22518124915982912;33748965805861 -51 22518124915982856;28301887167\
    87 -51 22518124915982849;-55813765600289 -50 22518124915982848;-96692643669 -50 2251812491\
    5982464;2058500108183 -51 22518124915982408;-1768328901971 -49 22518124915982401;120459617\
    258209 -51 22518124915982400;-21820768686389 -50 22518124915982352;5265920877433 -49 22518\
    124915982345;10196075135781 -49 22518124915982344;5812480268073 -51 22518124915982338;2675\
    2797249707 -51 22518124915982337;-11486055448659 -50 22518124915982336;-12732355542657 -5\
    1 22518124913889792;3419542188261 -50 22518124913886208;1742112967485 -49 2251812491388576\
    0;-4189111120869 -48 22518124913885704;1283165604259 -51 22518124913885697"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "20377373466203 \
    -52 22518124913885696;533405814973 -49 22518124913885312;9481893306759 -50 225181249138852\
    49;-34558191989649 -50 22518124913885248;-85355972207 -47 22518124913885193;-813573326402\
    1 -51 22518124913885186;-10688382454439 -51 22518124913885185;12905105869279 -50 225181249\
    13885184;1696308376205 -51 22518124911796224;-8373417382199 -50 22518124911792640;-5303775\
    351277 -50 22518124911792192;-2050513095013 -51 22518124911792136;1135135683109 -47 225181\
    24911792129;-7957337670361 -48 22518124911792128;-29431698114389 -51 22518124911789056;131\
    7374624315 -48 22518124911788608;-600928431329 -46 22518124911788552;-7460882959439 -50 22\
    518124911788545;-12000928954103 -51 22518124911788544;-1104602584609 -49 22518124911788160\
    \x3b8183950636235 -51 22518124911788104;-119440250117 -42 22518124911788097;1095224611259\
    3 -50 22518124911788096;-52375797856013 -51 22518124911788048;15674376908573 -50 225181249\
    11788041;-144739632014165 -51 22518124911788040;-46276960191 -47 22518124911788034;1567398\
    490119 -46 22518124911788033;-134482373504979 -51 22518124911788032;72632814555655 -52 225\
    18124907601920;1410267343123 -51 22518124907598336;-10504122716989 -51 22518124907597888;2\
    695496233509 -49 22518124907597832;-129965473029 -45 22518124907597825;71881083723417 -52 \
    22518124907597824;76573828192517 -52 22518124907594752;6022484066363 -50 22518124907594304\
    \x3b-5742438414537 -50 22518124907594248;-3291161557881 -50 22518124907594241;254806892730\
    05 -52 22518124907594240;13752584448295 -50 22518124907593856;-6184116205953 -51 225181249\
    07593800;-2671222349199 -51 22518124907593793;-19849578746167 -51 22518124907593792;844625\
    57900857 -52 22518124907593744;-743354981853 -49 22518124907593737;21850099172921 -51 2251\
    8124907593736;20568844616075 -51 22518124907593730"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1793).take 222) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0962Slice003.rows).drop 257).take 222 := by
  have h := PrefixCheckMain.one 257 222 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0962Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.leftWindowLength3 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 16448).take 336) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows).drop 64).take 336 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 64 336 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 558
    (certificateNumeral% "475546915149275908267411771422843295862470451009310411561804518629399\
    5324502633362931069486505346252918388760968503117627560758906028956524597662813449157615\
    80947625301")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0962.rows.drop 1793).take 222)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 16448).take 336) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3163504953547 -51 22518124907593729;\
    221223028831917 -52 22518124907593728;-11319105166587 -51 22518124844687360;-3130397101354\
    7 -51 22518124844683776;-21860766048153 -50 22518124844683328;-1265354109605 -46 225181248\
    44683272;4048103239113 -51 22518124844683265;-96896051892331 -51 22518124844683264;-414413\
    1430521 -50 22518124844680192;-34904830669505 -51 22518124844679744;5522917291859 -50 2251\
    8124844679688;-1265436811901 -49 22518124844679681;-12310497414981 -52 22518124844679680;1\
    549849167809 -51 22518124844679296;-35998442721509 -51 22518124844679240;-1006304730565 -4\
    8 22518124844679233;-219814612061813 -52 22518124844679232;-1049646207417 -49 225181248446\
    79184;-22680607605011 -51 22518124844679177;59159680663279 -51 22518124844679176;109879455\
    43827 -50 22518124844679170;-35449130517563 -50 22518124844679169;-14237404565591 -48 2251\
    8124844679168;2306653705997 -48 22518124840493056;-6576776717169 -50 22518124840489472;-64\
    4326437587 -50 22518124840489024;-12570031733153 -50 22518124840488968;7784883867561 -50 2\
    2518124840488961;116322473826025 -52 22518124840488960;-3821015694777 -50 2251812484048588\
    8;5884857631425 -51 22518124840485440;-19180144903457 -51 22518124840485384;-106665450265\
    1 -50 22518124840485377;27209062163627 -51 22518124840485376;-7154768553337 -50 2251812484\
    0484992;228472439233 -51 22518124840484936;-9434207939121 -50 22518124840484929;1394176395\
    40053 -52 22518124840484928;-29546162016997 -51 22518124840484880;2178968058109 -50 225181\
    24840484873;7942913201195 -51 22518124840484872;6978770780481 -51 22518124840484866;-34784\
    386047665 -51 22518124840484865;91563191197485 -51 22518124840484864;-2514006078129 -50 22\
    518124838392320;21204266922269 -50 22518124838388736;9343982984351 -51 22518124838388288;4\
    598153310585 -49 22518124838388232;8703677426821 -50 22518124838388225;14579759152239 -50 \
    22518124838388224;24133833135049 -52 22518124838387840;179778982809 -45 22518124838387777;\
    6228331466467 -52 22518124838387776;324453116803 -49 22518124838387721;14789530214973 -50 \
    22518124838387714;-14933946658449 -51 22518124838387713;152208564928971 -52 22518124838387\
    712;3136394837347 -51 22518064985669696;42928214584233 -52 22518064851451968;-516351140764\
    05 -52 22518064849354816;-3124311927211 -51 22518064847257664;-20097863012027 -52 22518064\
    717234688;-30543498029223 -51 22518064717234240;-9855479706741 -50 22518064713040384;-3323\
    6177118819 -52 22518064713039936;6058491255021 -48 22518064710942784;-11185063536277 -52 2\
    2518064708846080;1105561654723 -51 22518064708845632;-5410902351975 -52 18014430929355272;\
    32489726939799 -51 18014430929354824;7612092862669 -49 18014430929354768;58223236847823 -5\
    2 18014430929354761;385692414108679 -52 18014430929354760;14795833604297 -52 1801443086224\
    6408;-266313885532645 -52 18014430862245960;-341276483549071 -52 18014430862245904;-987755\
    6174627 -49 18014430862245897;-93633247562387 -50 18014430862245896;29398446908121 -52 180\
    14430860149256;-19472745442499 -50 18014430860148808;122387309602815 -52 18014430860148752\
    \x3b34372660226313 -51 18014430860148745;80759755294303 -49 18014430860148744;-17398583384\
    691 -52 18014430728028736;6287028667413 -50 18014430728028680;6942719002783 -52 1801443072\
    8028288;68398048613257 -51 18014430728028232;-54766192263487 -52 18014430728028225;-306673\
    950515695 -52 18014430728028224;23957841716051 -51 18014430728028176;15191762231415 -52 18\
    014430728028169;9842024886693 -50 18014430728028168;-9690297022311 -51 18014430725931584;-\
    18062588778355 -51 18014430725931528;-11349900911973 -50 18014430725931136;37905963511295 \
    -52 18014430725931080;89261460647815 -52 18014430725931073;8088834351411 -52 1801443072593\
    1072;-35285560684235 -51 18014430725931024;-4126988629117 -52 18014430725931017;-445911708\
    410735 -52 18014430725931016;-49783144916155 -52 18014430723834376;-97778575982715 -52 180\
    14430723833928;13883059507535 -50 18014430723833872;-10203724901171 -50 18014430723833865;\
    -137036184497997 -52 18014430723833864;11034277615123 -51 18014430721737280;8960835497933 \
    -50 18014430721737224;-106475967285 -47 18014430721736832;74765047085231 -52 1801443072173\
    6776;2947871757885 -51 18014430721736769;12469584161171 -48 18014430721736768;109673926032\
    41 -51 18014430721736720;-2294473145229 -51 18014430721736713;83748554787581 -51 180144307\
    21736712"
theorem prefixPageLength : rows.length = 115 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 16784).take 115) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows).drop 400).take 115 := by
  have h := PrefixCheckMain.two 400 115 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 115 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0963.rows.drop 16784).take 115) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3299736704335 -51 134217200;159034991\
    15955 -50 134217199;74407463039 -46 134216879;13057212362853 -50 134216874;3945991570527 -\
    49 134216869;626713610977 -51 134216816;-400769531305 -47 134216815;-3466655929223 -51 134\
    216810;-1464470351541 -47 134216809;66278591810845 -52 134216808;-7006252289843 -51 134216\
    805;966421380169 -48 134216804;19633225880871 -50 134216803;15546963490433 -50 134216783;2\
    358995877033 -50 134216778;864571759371 -51 134216776;62217052885877 -52 134216775;-625732\
    2700105 -51 134216773;-2001167927529 -48 134216771;19813875729603 -51 134216770;-784873269\
    7077 -51 134216719;-2491769685023 -49 134216718;3731815990847 -50 134216716;-262685535630\
    5 -50 134216715;2900695120403 -51 134216709;2797818962611 -49 134216707;-6396596559301 -5\
    1 134216706;29813160577321 -52 134216705;2922553464579 -49 134151664;42855705996043 -51 13\
    4151663;-19627655411611 -51 134151503;8965239861485 -50 134151502;-2215995898451 -49 13415\
    1498;-11293386704851 -50 134151440;-9056848323831 -51 134151439;-12557238705319 -51 134151\
    438;-8189684479405 -51 134151437;100367572454065 -52 134151436;-18296348043337 -50 1341514\
    34;-1081303587607 -49 134151433;718709134675 -47 134151432;-1056558986959 -51 134151407;46\
    36470921787 -51 134151406;-3769454073705 -49 134151404;51731660853823 -52 134151403;-22709\
    1277283 -50 134151402;-19333213580275 -51 134151400;654087736327 -51 134151399;91988080162\
    37 -51 134151343;100587738925 -45 134151338;-5779754508061 -49 134151336;8298149041707 -5\
    1 134151335;3945991570527 -49 134151333;14063345548359 -50 134151280;-794183209739 -50 134\
    151279;13934211011231 -51 134151274;-22474680693463 -50 134151273;17633711502287 -51 13415\
    1272;27494081589035 -51 134151271;-7006252289843 -51 134151269;966421380169 -48 134151268;\
    19633225880871 -50 134151267;27603090234723 -51 134151247;4134016767541 -50 134151242;1595\
    884258563 -48 134151240;11096964588747 -51 134151239;-6257322700105 -51 134151237;-2001167\
    927529 -48 134151235;19813875729603 -51 134151234;-11724339433771 -51 134151183;-478409353\
    649 -49 134151182;-1457160897209 -50 134151180;4188537021293 -51 134151179;3291962039075 -\
    50 134151178;-230405491349 -46 134151176;-765222798203 -49 134151175;2900695120403 -51 134\
    151173;2797818962611 -49 134151171;-6396596559301 -51 134151170;29813160577321 -52 1341511\
    69;40427751449 -48 134149616;80837949677795 -52 134149615;1901859241929 -49 134149583;2311\
    3443847493 -52 134149582;1333399778087 -50 134149520;1310695313059 -50 134149519;-61792518\
    52611 -51 134149518;-9905558736073 -51 134149517;77400194787133 -52 134149516;-21993829156\
    083 -51 134149487;7148378742609 -51 134149486;-1562058007199 -49 134149484;25989091752487 \
    -51 134149483;-1211810313071 -47 134149295;-1887988612615 -48 134149294;-24111185749665 -5\
    1 134149292;1016343614673 -49 134149291;16534291152613 -50 134149290;-2215995898451 -49 13\
    4149285;-4257713065609 -49 134149232;39525426377 -42 134149231;15212922295353 -50 13414923\
    0;26502914033 -49 134149229;590716125105 -45 134149228;-2381217049837 -51 134149227;531184\
    497075 -48 134149226;-4287134766155 -48 134149225;102899094120377 -52 134149224;-182963480\
    43337 -50 134149221;-1081303587607 -49 134149220;718709134675 -47 134149219;4023251439027 \
    -49 134149199;6353449103471 -49 134149198;-2995198693711 -49 134149196;5715706866885 -51 1\
    34149195;-12474333010595 -51 134149194;36299232410137 -51 134149192;30953537658259 -51 134\
    149191;-227091277283 -50 134149189;-19333213580275 -51 134149187;654087736327 -51 13414918\
    6;-1937803368347 -50 134149135;1006680165687 -48 134149134;-648622111007 -47 134149132;944\
    2247733903 -51 134149131;3291962039075 -50 134149125;-230405491349 -46 134149123;-76522279\
    8203 -49 134149122;-8067055142389 -51 134148592;58740534149529 -52 134148591;514179085601 \
    -50 134148271;9855501557921 -50 134148266;23113443847493 -52 134148261;-19277256782301 -5\
    1 134148208;27091311173571 -51 134148207;14419762307375 -50 134148202;-4483546231433 -51 1\
    34148201;109154354486023 -52 134148200;-6179251852611 -51 134148197;-9905558736073 -51 134\
    148196;77400194787133 -52 134148195;-1353427666873 -51 134148175;520176117471 -51 13414817\
    0;-595386754473 -49 134148168;3851871994053 -48 134148167;7148378742609 -51 134148165;-156\
    2058007199 -49 134148163;25989091752487 -51 134148162;-6627776738611 -49 132120048;2318150\
    8321027 -50 132120047;-8444123259611 -50 132120015;8751136264613 -50 132120014;16827406962\
    401 -51 132119952;6001129047463 -50 132119951;-1358737258091 -51 132119950;2054132574783 -\
    50 132119949;6368309725595 -49 132119948;-28606967185839 -50 132119727;-2988846228981 -49 \
    132119726;-9843794994097 -50 132119724;25063260734079 -51 132119722;321155395435 -47 13211\
    9717;-6574781994141 -51 132119664;-16454727999687 -50 132119663;7133118723993 -51 13211966\
    2;-4970012296363 -50 132119661;1539729934149 -49 132119660;27118630625055 -50 132119658;16\
    513954877865 -50 132119657;9678816771381 -49 132119656;-41512765522297 -51 132119653;-4791\
    533602261 -49 132119652;-21122227087371 -51 132119651;4995332932539 -51 132119631;33265578\
    13321 -49 132119630;24038356176559 -51 132119628;1524973816067 -51 132119626;168618626289\
    5 -51 132119624;2450067605991 -49 132119623;890287078693 -47 132119621;2273377567113 -50 1\
    32119619;2214394123745 -51 132119618;5758195784845 -50 132119599;478362560769 -48 13211959\
    8;1846540677369 -51 132119596;348281863335 -46 132119594;8484126445861 -51 132119592;25520\
    47350325 -49 132119591;3507600989897 -50 132119590;3614146871935 -51 132119589;-8525745510\
    737 -51 132119587;-9935682914257 -51 132119586;8149979952967 -51 132119567;-2798520639861 \
    -51 132119566;-2672699576287 -50 132119564;-47442541583 -46 132119557;-10855652629583 -50 \
    132119555;-8630592515537 -51 132119554;5646433838921 -51 132119553;-9749817888289 -50 1321\
    19024;38678125918597 -50 132119023;-1468395228481 -48 132118991;8751136264613 -50 13211899\
    0;33832072261073 -51 132118928;-4258381952629 -50 132118927;-1358737258091 -51 132118926;2\
    054132574783 -50 132118925;6368309725595 -49 132118924;-5872343844739 -50 132118703;658650\
    221985 -51 132118702;-3392714569019 -50 132118700;8339383075649 -51 132118698;835800294675\
    7 -50 132118693;-18133783441251 -50 132118640;13497684575821 -51 132118639;601689429485 -5\
    1 132118638;4124038244633 -51 132118637;22163056487317 -50 132118636;-28075411602885 -51 1\
    32118634;11597775599309 -51 132118633;47464882402803 -51 132118632;5074779495501 -51 13211\
    8629;-5956945964285 -51 132118628;-8850071328725 -51 132118627;5788281684501 -51 132118607\
    \x3b16627959581977 -51 132118606;11998259581905 -50 132118604;2091809633661 -51 132118602;\
    1644223673097 -48 132118600;9974276336287 -50 132118599;7008156263373 -50 132118597;107156\
    74817585 -50 132118595;4661361205527 -50 132118594;4663247354159 -50 132118575;47836256076\
    9 -48 132118574;1846540677369 -51 132118572;-11356243063527 -51 132118570;-5016698388511 -\
    51 132118568;3337919387689 -50 132118567;3507600989897 -50 132118566;711498086729 -49 1321\
    18565;-15283107843665 -51 132118563;726103107349 -49 132118562;35928900292859 -51 13205451\
    2;41556098768267 -51 132054511;-39548735076789 -50 132054479;5493340486405 -50 132054478;-\
    40692314020643 -51 132054416;-22299874352743 -51 132054415;-10294132511193 -50 132054414;-\
    8260811787037 -50 132054413;-11925069527007 -51 132054412;-32350461768053 -51 132054351;-3\
    926351224451 -50 132054350;35722725802137 -51 132054348;-14963539598759 -51 132054346;-270\
    90490875871 -51 132054288;-1528875131111 -49 132054287;6765608171939 -50 132054286;5176834\
    817973 -49 132054285;28161375913975 -51 132054284;-1871712506735 -51 132054282;-1303969168\
    561 -51 132054281;7762148367817 -51 132054280;-988142065721 -47 132054255;15772637498467 -\
    51 132054254;7136615083503 -51 132054252;-6172783504567 -50 132054250;-30595824376203 -51 \
    132054248;2166124403051 -49 132054247;-51787749508909 -51 132054191;2601328053903 -49 1320\
    54190;33335251006911 -51 132054188;136466458667 -45 132054186;2915575062065 -48 132054184;\
    2618595557595 -51 132054183;321155395435 -47 132054181;-31182296792411 -51 132054128;-3766\
    5194417799 -51 132054127;627478652261 -45 132054126;7346693321023 -51 132054125;-664304167\
    2679 -51 132054124;37192325673907 -50 132054122;20643128315937 -50 132054121;2076524557082\
    7 -51 132054120;7245483014015 -50 132054119;-41512765522297 -51 132054117;-4791533602261 -\
    49 132054116;-21122227087371 -51 132054115;36296847190025 -51 132054095;20673712887527 -5\
    1 132054094;-961225885753 -51 132054092;-9058044983533 -51 132054090;7706561869865 -51 132\
    054088;-11678310880497 -51 132054087;890287078693 -47 132054085;2273377567113 -50 13205408\
    3;2214394123745 -51 132054082;6378986067997 -50 132054063;1345005713797 -50 132054062;-309\
    9815268957 -51 132054060;20103104559701 -51 132054058;-4272162321259 -50 132054056;1127623\
    392215 -48 132054055;3614146871935 -51 132054053;-8525745510737 -51 132054051;-99356829142\
    57 -51 132054050;-6614524049581 -51 132054031;-8080175387787 -50 132054030;-2444627699666\
    9 -51 132054028;12396747059723 -51 132054026;3272844079249 -50 132054024;-6075588555559 -5\
    1 132054023;-47442541583 -46 132054021;-10855652629583 -50 132054019;-8630592515537 -51 13\
    2054018;5646433838921 -51 132054017;18082238943479 -51 132053488;13198509764291 -49 132053\
    487;-40306538389857 -50 132053455;5493340486405 -50 132053454;-35917217377329 -51 13205339\
    2;-34496709602885 -51 132053391;-10294132511193 -50 132053390;-8260811787037 -50 132053389\
    \x3b-11925069527007 -51 132053388;-34326117612741 -51 132053327;-21295401551119 -51 132053\
    326;2251243129607 -51 132053324;5491193865755 -51 132053322;-14185790711687 -49 132053264;\
    9373098542853 -51 132053263;13061341955295 -50 132053262;19663120778953 -51 132053261;3889\
    763744903 -50 132053260;6148179699401 -51 132053258;-7650934704161 -49 132053257;255571537\
    61171 -51 132053256;-13515675767863 -50 132053231;14165729348191 -51 132053230;49143477919\
    09 -51 132053228;32718652277137 -51 132053226;11943942402183 -50 132053224;4471846280277 -\
    50 132053223;5119307833 -45 132053167;1404991294641 -47 132053166;42141365604335 -51 13205\
    3164;574772324567 -51 132053162;-5995267569033 -50 132053160;-4658186486121 -51 132053159;\
    8358002946757 -50 132053157;-52674183461875 -51 132053104;9695387427855 -49 132053103;2990\
    4579529351 -51 132053102;-39431454215317 -51 132053101;63598630364687 -51 132053100;224373\
    15342979 -51 132053098;7876902793017 -51 132053097;31148623623181 -50 132053096;3312010036\
    3849 -51 132053095;5074779495501 -51 132053093;-5956945964285 -51 132053092;-885007132872\
    5 -51 132053091;-740825605933 -48 132053071;440513425499 -49 132053070;7200493709983 -50 1\
    32053068;-83590817387 -46 132053066;26324212108867 -51 132053064;-5704029055205 -50 132053\
    063;7008156263373 -50 132053061;10715674817585 -50 132053059;4661361205527 -50 132053058;5\
    284037637311 -50 132053039;1345005713797 -50 132053038;-3099815268957 -51 132053036;-11990\
    79065273 -50 132053034;-11022574738445 -50 132053032;2744318255899 -50 132053031;711498086\
    729 -49 132053029;-15283107843665 -51 132053027;726103107349 -49 132053026;27363827661097 \
    -51 132052464;192779067412153 -52 132052463;-101783353827147 -51 132052431;97012399853237 \
    -51 132052430;-101692051146757 -51 132052368;-38276716622227 -51 132052367;13009831698715 \
    -48 132052366;-3108620490965 -50 132052365;87901902978139 -51 132052364;-15108898884905 -4\
    9 132052143;12979395092071 -50 132052142;24845753730785 -50 132052140;71903058666375 -52 1\
    32052138;-14963539598759 -51 132052133;-38837858457199 -51 132052080;-32113007538367 -51 1\
    32052079;20516893800567 -50 132052078;33891827728773 -51 132052077;383014419421 -50 132052\
    076;11068387988313 -48 132052074;-256764844821 -49 132052073;94963728409467 -51 132052072;\
    -1871712506735 -51 132052069;-1303969168561 -51 132052068;7762148367817 -51 132052067;-678\
    8763481775 -50 132052047;6038341581675 -48 132052046;-15860018445465 -50 132052044;1750276\
    1254959 -51 132052042;27359847951655 -51 132052040;67968224243973 -52 132052039;-617278350\
    4567 -50 132052037;-30595824376203 -51 132052035;2166124403051 -49 132052034;-369112600063\
    7 -49 132051983;-13361830135713 -51 132051982;-19100877844095 -51 132051980;1239674705972\
    3 -51 132051973;3272844079249 -50 132051971;-6075588555559 -51 132051970;97012399853237 -5\
    1 132051406;29013814508095 -49 132051118;3030994634077 -49 132051116;76598169959133 -52 13\
    2051114;46696548421947 -50 132051109;49902630247001 -51 132051054;55602703982213 -51 13205\
    1050;-1625784882715 -48 132051049;9303419456701 -50 132051045;97142375951079 -51 132051044\
    \x3b25557153761171 -51 132051043;-67815006237191 -51 132051023;-83973608155757 -51 1320510\
    22;-74303366720343 -51 132051020;-97879337581317 -51 132051018;-893825350573 -48 132051016\
    \x3b53223555554629 -52 132051015;345515300619 -48 132051013;4662884985915 -48 132051011;17\
    1155862720775 -52 132051010;15770288124321 -51 131988976;9406173449817 -48 131988975;-9717\
    548221773 -51 131988815;61244564997 -50 131988814;-681600130151 -48 131988810;-27277692970\
    847 -51 131988752;-3759409809853 -49 131988751;-58388247746901 -51 131988750;-664196755848\
    9 -51 131988749;47358605619345 -51 131988748;8592180710995 -50 131988746;-11394769388919 -\
    51 131988745;14443699144035 -51 131988744;2393421302197 -50 131988687;-1796574717091 -50 1\
    31988682;-2185227193843 -50 131988680;29168448680833 -51 131988655;-4821222793517 -51 1319\
    88650;6532750438089 -50 131988648;1337916078263 -49 131988646;11185057310469 -50 131988645\
    \x3b-23311037924967 -51 131988592;35664728890379 -51 131988591;7224948164981 -50 131988586\
    \x3b-1948163483861 -51 131988585;9481450121355 -51 131988584;-7711378233269 -50 131988582;\
    13365157120047 -51 131988581;1691630103803 -51 131988580;73246847792815 -52 131988579;-971\
    707630159 -50 131988559;-17410095261387 -50 131988554;-1396553526113 -48 131988552;8008974\
    81089 -50 131988550;2420702434065 -49 131988549;926284986029 -50 131988547;28178580079539 \
    -52 131988546;790417710351 -50 131988495;-1609625290981 -47 131988494;-15588313601479 -51 \
    131988492;-7044304391323 -51 131988490;-3588958853899 -50 131988488;-709159569155 -49 1319\
    88486;-4563467555231 -51 131988485;10862555818735 -51 131988483;-42361107855 -45 131988482\
    \x3b21100914761513 -51 131988481;6279614045037 -51 131986928;66878023106425 -51 131986927;\
    -31577508587427 -49 131986895;7215472903957 -51 131986894;-37006085809877 -50 131986832;-1\
    0109081246535 -50 131986831;-36979843142319 -50 131986830;-26010170441905 -51 131986829;69\
    30998390357 -51 131986828;-77936082790791 -51 131986767;-43069450487971 -50 131986766;1771\
    6100805585 -50 131986764;-681600130151 -48 131986762;-33695143498727 -51 131986704;-628286\
    43099111 -51 131986703;-98972612320327 -51 131986702;7562176547581 -49 131986701;948086437\
    8673 -51 131986700;8592180710995 -50 131986698;-11394769388919 -51 131986697;1444369914403\
    5 -51 131986696;19851537542407 -51 131986639;-12868072901959 -50 131986638;-140323130639 -\
    49 131986636"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 725
    (certificateNumeral% "292377882413045915415219424569071029246852789714535208418296554666939\
    0206077715945713211043073612718503670697132678693043416691621140494714951504512646966731\
    3758999611824423471892428554931298301446748432364910627744406642911272644861200245013853\
    842977546352181731231488064314613147954534544905975731934549")
    (EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.take 268)
      (EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.take 457) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1796574717091 -50 131986634;-2185227\
    193843 -50 131986632;7360525081621 -50 131986607;1954650480261 -47 131986606;564962330380\
    5 -48 131986604;4237112504681 -49 131986602;46874773276619 -51 131986600;-833733748449 -4\
    7 131986598;-5796021714809 -50 131986597;-51118721460331 -51 131986544;-7105903023971 -51 \
    131986543;4972350583289 -49 131986542;17546124578267 -50 131986541;-7799506822615 -51 1319\
    86540;-3781485852105 -48 131986538;-6885957528071 -49 131986537;47105762302505 -51 1319865\
    36;-23511331648527 -50 131986534;199007444353 -48 131986533;-6847891260153 -51 131986532;-\
    4308214835847 -49 131986531;-86016455751133 -51 131986511;520287584321 -48 131986510;47944\
    80266751 -51 131986508;-88297833705667 -51 131986506;-83818246477065 -51 131986504;-146515\
    38445535 -51 131986502;3627959802925 -50 131986501;17191001801849 -51 131986499;-126449156\
    3247 -51 131986498;-1742429023059 -48 131986447;-38501073495175 -51 131986446;-37723574999\
    33 -48 131986444;-7044304391323 -51 131986442;-3588958853899 -50 131986440;-709159569155 -\
    49 131986438;1209522217953 -49 131986437;-1174721436873 -49 131986435;-6671355300743 -51 1\
    31986434;10135747307369 -51 131985904;28560626865973 -49 131985903;-144675516446393 -51 13\
    1985743;-47467322229111 -51 131985742;7215472903957 -51 131985738;-66890850395203 -51 1319\
    85680;-1621104451841 -49 131985679;-3893848906263 -51 131985678;20023293406359 -50 1319856\
    77;100433048400441 -52 131985676;-36979843142319 -50 131985674;-26010170441905 -51 1319856\
    73;6930998390357 -51 131985672;15064694938013 -51 131985615;-12868072901959 -50 131985610;\
    -140323130639 -49 131985608;-4764755873097 -47 131985583;15964302024107 -51 131985578;5219\
    4089757665 -51 131985576;-4672851072059 -49 131985574;25603380745113 -51 131985573;-321367\
    51530195 -51 131985520;-28033470374875 -51 131985519;-19025570357549 -51 131985514;-574448\
    8832405 -51 131985513;21982091065245 -51 131985512;-7899976707629 -49 131985510;4786753829\
    99 -45 131985509;-13587888692377 -51 131985508;103681901166947 -52 131985507;-224376826287\
    83 -49 131985487;-53739112058701 -51 131985482;-15042946679403 -48 131985480;-162533334077\
    13 -51 131985478;24037633337 -43 131985477;1060880671439 -49 131985475;218765705507 -45 13\
    1985474;31006925159265 -51 131984880;107392724596105 -51 131984879;182321478318223 -51 131\
    984559;133299623618903 -51 131984554;64073364285089 -52 131984549;53738639761457 -50 13198\
    4496;19922639150591 -48 131984495;70740072269727 -49 131984490;98914445564355 -51 13198448\
    9;252620258017347 -52 131984488;41417196651939 -51 131984485;19571094089703 -51 131984484;\
    98464059799117 -52 131984483;15012627363467 -50 131984399;2123147864693 -48 131984398;9287\
    202993359 -50 131984396;-569748475007 -49 131984389;7879530100007 -50 131984387;1081982386\
    3311 -51 131984385;-4299155441588555548907 -75 131923279;-1185777451016290784867 -76 13192\
    3278;1729147762719636010891 -76 131923274;-3742880673282338829751 -76 131923214;-954639762\
    826644191269 -75 131923213;-326284734337180314319 -74 131923210;-18711896899873936705 -70 \
    131923209;705078075408007532499 -76 131923208;8664144766513258770335 -77 131923023;-630362\
    66836421889561 -73 131923018;6696422817204183109221 -77 131923016;2420702434065 -49 131923\
    013;72918809321415 -52 131923010;2141815853979082886343 -77 131922959;-5283619058770640403\
    29 -73 131922958;-388093896492860525593 -77 131922956;502842850174860583665 -77 131922954;\
    973900387047835143635 -74 131922952;-2710897583173 -51 131922949;10862555818735 -51 131922\
    947;10654046217327 -51 131922946;5698136216329 -49 131922945;73246847792815 -52 131922944;\
    -11896675527377 -51 125828560;3784247253607 -50 125828558;-3253810904847 -49 125828496;-27\
    6604805275 -49 125828495;28344192583457 -51 125828494;-3311050631881 -49 125828492;-117693\
    163959 -51 125828462;188017178981 -51 125828460;-14103875609421 -51 125828240;355853088226\
    5 -50 125828239;7138089546945 -50 125828238;-16509226531459 -51 125828236;-10662791305307 \
    -50 125828235;-15745786266381 -51 125828234;12344869214517 -51 125828233;10701145848553 -5\
    1 125828229;-10901630110745 -51 125828228;-22593784854957 -50 125828206;-766555058415 -46 \
    125828204;674152023381 -50 125828203;-10186695214169 -51 125828201;857326794143 -50 125828\
    200;33361193228793 -51 125828196;2545386106915 -51 125828195;-9689224220377 -51 125828144;\
    -15570451179263 -51 125828143;10068533563387 -50 125828142;7572173722321 -49 125828140;213\
    33888378677 -51 125828139;-43987920288377 -51 125828138;-1354808972029 -49 125828137;-2176\
    77858155 -51 125828136;-564375657833 -46 125828135;13801551739141 -51 125828134;-556280748\
    1501 -51 125828133;-26080605859049 -51 125828132;31615791867595 -51 125828131;-99287184508\
    77 -50 125828130;-6590319414001 -50 125828129;-14107167667705 -51 125828110;-455758557109\
    3 -50 125828108;-4532928675531 -50 125828107;9147999803053 -51 125828100;1387361780737 -4\
    8 125828099;18686637994915 -51 125828097;3941303379341 -51 125827536;-1711549973651 -50 12\
    5827534;-24278600195007 -51 125827472;-11879985445681 -50 125827471;-10195370887477 -51 12\
    5827470;7546715205839 -51 125827468;18543353043659 -51 125827438;-2416314775635 -50 125827\
    436;453957801369 -47 125827216;5342125876173 -50 125827215;39252108690049 -51 125827214;11\
    85681049037 -48 125827212;515842692789 -50 125827211;-21089337305525 -51 125827210;-111165\
    0583397 -48 125827209;11876922742919 -50 125827205;486140985335 -50 125827204;-75224092547\
    3 -46 125827182;21693395278229 -51 125827180;-2063343123735 -51 125827179;40059718005225 -\
    51 125827177;-25919204254445 -51 125827176;-18798406629185 -51 125827172;-8216035578329 -5\
    0 125827171;3973290204139 -51 125827120;-1786686984761 -51 125827119;-4897304815735 -50 12\
    5827118;-8386431668069 -51 125827116;397558995131 -50 125827115;-7576204576443 -50 1258271\
    14;4433892327011 -50 125827113;1815900322051 -49 125827112;2248382547837 -49 125827111;-18\
    08824251193 -51 125827110;15990444998793 -51 125827109;-1977285537117 -48 125827108;-28074\
    554607651 -51 125827107;-1513893128979 -49 125827106;-72852266475 -49 125827105;6983951564\
    761 -50 125697552;88730148179001 -51 125697520;2778020996851 -46 125697519;2156839432183 -\
    47 125697488;6805498440697 -50 125697487;9853497020773 -51 125697486;-1020046146189 -47 12\
    5697424;5721517694093 -48 125697423;4493636801189 -49 125697422;-1389059454037 -49 1256974\
    20;2507540475263 -51 125697392;3160600781351 -51 125697391;-42203294013 -43 125697390;8250\
    56082339 -50 125697388;9964786147957 -50 125697360;-9420968031069 -49 125697359;5445206914\
    111 -51 125697358;20112887567669 -51 125697356;-60844203393 -50 125697355;3696012475931 -5\
    0 125697354;2264958868729 -50 125697328;24235420450113 -50 125697327;-4900658657865 -50 12\
    5697326;1209193186783 -49 125697324;20161886724387 -50 125697323;21039744917465 -51 125697\
    322;-5481102945359 -51 125697321;7884064724107 -50 125697296;-549562465419 -51 125697295;-\
    34104844272543 -51 125697294;3926325529851 -50 125697292;38246494061747 -51 125697291;2489\
    574655933 -50 125697290;-4439285906019 -51 125697289;-25385203488087 -51 125697288;5323073\
    910817 -51 125697232;-21211014379177 -51 125697231;692157728729 -51 125697230;361075409957\
    67 -51 125697228;8324622543745 -49 125697227;-20423584206223 -51 125697226;-688945463861 -\
    48 125697225;3845413156909 -51 125697224;-21657229209301 -51 125697222;-62548393521963 -5\
    1 125697200;-4551987744831 -48 125697199;-23281029775933 -51 125697198;-21427004267603 -5\
    0 125697196;-32662749184371 -51 125697195;27083582030439 -51 125697194;-2753896090103 -49 \
    125697193;621090151049 -50 125697192;-34673963912421 -51 125697190;-12144728953901 -51 125\
    697189;-39644802811067 -51 125697168;-24812184417229 -51 125697167;21707416049691 -51 1256\
    97166;-38729743218361 -51 125697164;-29740341465579 -51 125697163;-9487552845143 -51 12569\
    7162;-6915207961383 -51 125697161;-13493012064745 -51 125697160;-29234646483523 -50 125697\
    158;4030382485387 -51 125697157;-25345976150187 -51 125697156;-53701749490149 -51 12569713\
    6;-1945613547523 -48 125697135;-8508698446611 -50 125697134;3687692790699 -48 125697132;13\
    549483024295 -50 125697131;2823600445393 -50 125697130;-25341180669969 -51 125697129;-5607\
    956295951 -49 125697128;-13554943295499 -51 125697126;-11047166996635 -50 125697125;227911\
    16642425 -50 125697124;-4031223544469 -51 125697123;11097751167877 -50 125697104;182418158\
    0441 -50 125697103;-1673407873735 -49 125697102;18992982734535 -51 125697100;669865499280\
    5 -50 125697099;11601173753257 -50 125697098;-7227735190947 -50 125697097;-13310283889939 \
    -50 125697096;-17220065086871 -51 125697094;-8005731860139 -51 125697093;4367109306905 -5\
    1 125697092;-1883786847305 -49 125697091;-102936467561 -50 125697090;-9959757485051 -50 12\
    5697072;558657310995 -47 125697071;9236219038911 -50 125697070;1967379403931 -47 125697068\
    \x3b-847343319507 -50 125697067;-65488105219 -42 125697066;13980354102925 -51 125697065;-4\
    933128806371 -49 125697064;7385166887393 -51 125697062;-386167694291 -46 125697061;-409792\
    5399509 -48 125697060;20309090237545 -51 125697059;-8712306646711 -51 125697058;-659031941\
    4001 -50 125697057;452414139743 -48 125697040;-7397321645051 -49 125697039;-1613678802881 \
    -51 125697038;9724801359949 -50 125697036;4249757265755 -49 125697035;7552660477367 -51 12\
    5697034;55684193466245 -51 125697033;1366231989485 -47 125697032;2393005630237 -51 1256970\
    30;-418317230257 -49 125697029;-12631070285655 -51 125697028;13420715790231 -50 125697027;\
    31271094746653 -51 125697026;23000335257823 -51 125697025;63700684415801 -51 125696528;434\
    16884574801 -50 125696496;95041291632047 -51 125696495;1115135621813 -51 125696464;-883005\
    402153 -49 125696463;-1079568751 -45 125696462;-3229168754257 -51 125696400;1717933490422\
    5 -50 125696399;4170601919801 -51 125696398;3370533271561 -50 125696396;12156447664841 -5\
    1 125696368;-1000756378033 -49 125696367;499327798755 -47 125696366;-12408634947885 -51 12\
    5696364;-21752083462255 -49 125696336;-51889065430683 -50 125696335;-10855486579525 -49 12\
    5696334;-55579292323253 -51 125696332;-12108040887505 -49 125696331;30916142350255 -49 125\
    696330;-3950687967703 -48 125696304;-148197792001535 -51 125696303;-14602719453707 -51 125\
    696302;-17387918382991 -50 125696300;-20423938004237 -51 125696299;-46918604040871 -51 125\
    696298;16916721234149 -51 125696297;25315146021407 -51 125696272;-7691676250059 -51 125696\
    271;-22803969075125 -50 125696270;60558285735391 -51 125696268;901672618679 -50 125696267;\
    -155287781261 -51 125696266;24311744811763 -50 125696265;-6357672287687 -49 125696264;-129\
    58414356821 -51 125696208;8674282038693 -50 125696207;-37911414658345 -51 125696206;-60390\
    40039887 -50 125696204;-24056372219605 -51 125696203;-41364264973371 -51 125696202;-294896\
    43238087 -51 125696201;28233565817987 -51 125696200;-5527864692367 -51 125696198;-43448466\
    515019 -51 125696176;-45005268626107 -50 125696175;-26794272604487 -51 125696174;-54194523\
    8891 -51 125696172;4588860527397 -51 125696171;-9302139642569 -50 125696170;3381227082777 \
    -50 125696169;6178753553691 -50 125696168;-19394466492617 -51 125696166;-8796563810973 -5\
    1 125696165;-6388432218669 -50 125696144;-35619616016973 -50 125696143;-11646158670897 -5\
    1 125696142;-8351620855569 -51 125696140;49736413010751 -51 125696139;-4534297790751 -49 1\
    25696138;-19016699236661 -51 125696137;19850074901467 -51 125696136;-11969971644347 -51 12\
    5696134;2845494817987 -49 125696133;-3301780689275 -51 125696132;-20329746971151 -49 12569\
    6112;-3421779571659 -47 125696111;-8249341036845 -51 125696110;605792712367 -49 125696108;\
    25849625734801 -51 125696107;-3164351945567 -49 125696106;402313099615 -47 125696105;-3382\
    0472519003 -50 125696104;-4778055639521 -51 125696102;-18947830486923 -51 125696101;632979\
    6186829 -50 125696100;-51427756912507 -51 125696099;-49465875725711 -51 125696080;10780164\
    040153 -51 125696079;-18975008377059 -51 125696078;-9018515402659 -51 125696076;1667898805\
    1591 -51 125696075;2384065317471 -48 125696074;1798304646629 -49 125696073;-2170061073196\
    5 -51 125696072;3106147851747 -50 125696070;-5368874299761 -48 125696069;1372926861745 -4\
    9 125696068;-1412167033849 -46 125696067;-1030740412479 -51 125696066;-924190913341 -51 12\
    5696048;15637312902361 -51 125696047;-502713862893 -50 125696046;-1805488674203 -50 125696\
    044;-2518108380031 -50 125696043;-18089982376221 -50 125696042;49506097947221 -51 12569604\
    1;-5375907231791 -49 125696040;-1793942691063 -49 125696038;4117106921687 -51 125696037;16\
    16022006501 -51 125696036;-23122991328711 -50 125696035;-8042967853029 -50 125696034;-7285\
    2266475 -49 125696033;10104358945901 -49 125695440;35327734372607 -51 125695438;-417914532\
    595 -48 125695376;3126211919827 -47 125695375;78674189165573 -51 125695374;42228537486191 \
    -50 125695372;-9291698798581 -51 125695342;13877978191931 -51 125695340;-5834006314905 -5\
    1 125695152;-16748264236277 -50 125695151;-16988574929809 -50 125695150;798670656835 -50 1\
    25695148;-33804290453909 -51 125695147;-11007678276685 -51 125695145;-21672467973627 -51 1\
    25695141;-5279025090667 -48 125695120;-54648417868591 -51 125695119;1429631155453 -50 1256\
    95118;-2242160970035 -47 125695116;-14627894625631 -51 125695115;-6056782745533 -50 125695\
    114;17954266171863 -51 125695113;-25410309420105 -51 125695109;12040599476949 -50 12569510\
    8;-15136497927725 -51 125695088;10991780010589 -50 125695087;-398985930769 -46 125695086;3\
    0743194851049 -51 125695084;5632009621503 -51 125695083;5287832354445 -50 125695082;-34764\
    86050783 -49 125695081;-5151737283961 -49 125695080;-18198218963031 -51 125695077;57522746\
    65623 -50 125695076;-1855856401141 -50 125695075;2012335404527 -51 125695056;604839259713\
    5 -49 125695055;2502988650325 -50 125695054;-5901844591725 -51 125695052;-56889853973 -49 \
    125695051;-15742812495851 -51 125695050;-9845332563477 -51 125695049;-10393800048969 -50 1\
    25695048;839955963785 -51 125695046;-32650222017195 -51 125695045;-10605236146783 -50 1256\
    95044;6992110553107 -50 125695043;8052874458631 -51 125695042;-1010550718495 -48 125694990\
    \x3b-4992853575981 -51 125694988;1774851575887 -51 125694987;43624015406329 -51 125694981;\
    2645065025657 -49 125694980;5179874972137 -49 125694979;-1294113451563 -51 125694978;22208\
    243689197 -50 125694416;3240358437979 -51 125694414;48410652577483 -51 125694352;623352018\
    40835 -51 125694351;6519912393557 -47 125694350;126604702952269 -51 125694348;159047927197\
    23 -50 125694318;-600674530835 -51 125694316;-32188983044581 -50 125694128;-12360410077812\
    1 -51 125694127;-44973406544991 -50 125694126;-132777043792017 -51 125694124;-65051483843 \
    -48 125694123;-23223148761925 -51 125694121;3313598987803 -49 125694117;-117964167211169 -\
    51 125694096;-43753713168729 -50 125694095;-3197760338529 -46 125694094;-15560790657941 -4\
    8 125694092;300473961719 -49 125694091;-8192648724183 -50 125694090;-23764234546493 -50 12\
    5694089;-24355926694899 -50 125694085;123120793024701 -51 125694084;-47833258494993 -51 12\
    5694064;-32719522440849 -51 125694063;231675814299 -44 125694062;14525107460403 -51 125694\
    060;8992949477859 -51 125694059;-27312435162667 -51 125694058;-13346936571493 -50 12569405\
    7;-42056345378329 -51 125694056;26292663967997 -50 125694053"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 805
    (certificateNumeral% "119846208990821060515286975253412613692888224191844735472577195281725\
    6599370347969731605344758497806648953875793562215322958961169803202722490632450625739991\
    3647271062642309637492425804495424816532256221221800119795665830254620108475170638061574\
    9906068295204365910934601450776999499192232365866765745971079840")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 268).take 332)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 457).take 473) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5281828581929 -50 125694052;-9091168\
    200131 -49 125694051;-12055642190329 -50 125694032;-26196261812561 -51 125694031;454991285\
    3821 -51 125694030;5467072334727 -50 125694028;-3991270540569 -51 125694027;2968623534547 \
    -49 125694026;-18889747796323 -51 125694025;-36995219607965 -51 125694024;-1390617243927 -\
    50 125694022;-7188419433917 -51 125694021;-4350108535105 -48 125694020;23390555671081 -51 \
    125694019;404933191389 -51 125694018;38962354784261 -51 125693456;18348598516935 -50 12569\
    3424;18085371469093 -50 125693423;36459129783425 -51 125693392;-3077454085227 -49 12569339\
    1;2285002513559 -51 125693390;1407554850301 -50 125693328;9481635071675 -50 125693327;-103\
    69645378701 -51 125693326;480497794461 -47 125693324;-11245881816029 -49 125693296;-752306\
    469747 -50 125693295;-10686350103369 -51 125693294;1462094985697 -51 125693292;-2314267866\
    3111 -49 125693104;-119990208136031 -51 125693103;58042339680837 -51 125693102;30174508456\
    51 -51 125693100;-42036396540815 -50 125693099;-118830042205785 -51 125693098;-13121039600\
    363 -50 125693093;-17294228569275 -51 125693072;-75931092050867 -51 125693071;173959099917\
    59 -51 125693070;-23145296032391 -51 125693068;-30378010118579 -50 125693067;-771626672233\
    39 -51 125693066;-10535706650893 -51 125693065;13898642944317 -51 125693061;-651635324377\
    3 -51 125693060;-11727871854309 -50 125693040;-60905682588513 -50 125693039;-1171398765528\
    1 -49 125693038;-9423656731479 -51 125693036;696840064403 -45 125693035;-6580468361249 -4\
    7 125693034;-75989504061653 -51 125693033;-37109860947463 -51 125693032;-52846878924883 -5\
    1 125693029;-13147852325367 -51 125693028;-18103968810357 -51 125693027;-28754049527865 -5\
    1 125692976;-7267026672279 -50 125692975;-972471320223 -51 125692974;37296916569379 -51 12\
    5692972;10269915157289 -51 125692971;-47910973231349 -51 125692970;-4029458333265 -49 1256\
    92969;-35724510971787 -51 125692968;-1604096212937 -49 125692966;10196420905049 -51 125692\
    965;-4746426275327 -50 125692964;-9507536383923 -51 125692963;-21657229209301 -51 12569296\
    1;3503684750079 -51 125692944;-677662851119 -49 125692943;-548404675169 -50 125692942;3683\
    966958023 -51 125692940;6880283765815 -51 125692939;-588234683933 -47 125692933;9589584036\
    143 -49 125692932;461714254771 -49 125692931;22082310027855 -51 125692929;1887553580001152\
    8144567 -77 125692432;-4554358672415659620487 -76 125692400;-346097966749928984699 -75 125\
    692399;1747747623254831190865 -75 125692368;-15114622602431016668679 -77 125692367;2089515\
    983991 -51 125692366;-1769265006706591956081 -77 125692304;-902748223385274173147 -76 1256\
    92303;7694617506535 -51 125692302;-805648662717 -51 125692300;3347903242615878528759 -76 1\
    25692272;22035234743868385515385 -77 125692271;-3298188657729 -51 125692270;-273791652480\
    3 -51 125692268;-5796021714809 -50 125692267;-42733771294439860364827 -77 125692080;-37455\
    590054628711204463 -76 125692079;-5192550502683168692821 -76 125692078;-360579009001714039\
    4263 -75 125692076;-8600800430244247334239 -76 125692075;-10911105915160555214289 -77 1256\
    92074;4583576876925110986627 -76 125692069;8492356923338052334903 -77 125692048;-121451915\
    45421137984041 -77 125692047;595398024828587759473 -75 125692046;-795142219594831605117 -7\
    4 125692044;217820206590391673359 -77 125692043;-10615624565301521510991 -76 125692042;-54\
    76521234811200587019 -77 125692041;-9488310396093510366821 -77 125692037;85734323722770210\
    03605 -77 125692036;844008583358201254851 -73 125692016;-7522851960104876452619 -77 125692\
    015;-2719279663950997050153 -76 125692014;-750651797476814525375 -75 125692012;41177591597\
    73654943997 -76 125692011;-27062090697199115114931 -77 125692010;-2366549635330435249559 -\
    76 125692009;-338593340216036320443 -73 125692008;-7240320241180627510515 -77 125692005;31\
    2238932897647026033 -73 125692004;-2448687112810582016525 -76 125692003;335220925003615936\
    1375 -76 125691952;-84434899181312546149 -77 125691951;-2982807737703 -49 125691950;-12001\
    511507603 -51 125691948;-28295647415105 -51 125691947;55232177717527133343 -75 125691946;6\
    727190941196341662915 -77 125691945;68617381519199021203 -77 125691944;-3053709443303 -49 \
    125691942;-5892214999467698981357 -76 125691941;1397468511580869402961 -77 125691940;70780\
    88735929078820627 -76 125691939;-22760724035755 -51 125691937;2317950972881 -48 125631952;\
    5301320272259 -50 125631950;70382820774747 -50 125631888;51056178645515 -51 125631887;3286\
    8284358835 -49 125631886;36618807654191 -50 125631884;51642964088665 -51 125631854;6094863\
    19749 -49 125631852;-36028345103603 -51 125631792;30277461515521 -50 125631791;-1791104874\
    565 -46 125631790;-41001735451615 -51 125631788;-433932335997 -48 125631787;1715551950698\
    3 -49 125631786;1341105445595 -48 125631785;256911350783 -46 125631758;48687924420241 -51 \
    125631756;-3986916198865 -51 125631755;-20147733023857 -50 125631753;12960556183509 -51 12\
    5631752;-9119540430209 -50 125631632;-15138064555953 -50 125631631;-19896085934761 -51 125\
    631630;-7396906816385 -48 125631628;10870511602819 -51 125631627;78320678683325 -51 125631\
    626;122330870662545 -51 125631625;-981385475747 -46 125631624;-3335381681583 -50 125631621\
    \x3b-26589074993343 -51 125631620;11758574619465 -50 125631598;-2532997883055 -51 12563159\
    6;30616811632933 -51 125631595;-39333078488665 -51 125631593;-4929878003975 -49 125631592;\
    -9873293937213 -51 125631588;-822076206423 -48 125631587;-14134310226805 -51 125631536;-44\
    68354872113 -50 125631535;12927526134315 -51 125631534;10617063821411 -51 125631532;197503\
    59969755 -50 125631531;-191810131921 -48 125631530;15008893668427 -50 125631529;1077204985\
    6717 -50 125631528;-1213724714453 -50 125631525;-7354264598581 -50 125631524;-942092450963\
    5 -50 125631523;11145130255043 -51 125631522;-102936467561 -50 125631521;-32227546676871 -\
    51 125631502;-9978257293327 -51 125631500;-11042306323721 -51 125631499;-45918706852931 -5\
    1 125631497;4408081550093 -50 125631496;-2931542376217 -48 125631492;7871268667283 -50 125\
    631491;35584792009561 -51 125631489;2526474226735 -47 125630928;86370066801869 -51 1256309\
    26;32859944340405 -49 125630864;37719887073137 -51 125630863;97867796424871 -50 125630862;\
    40312909461463 -50 125630860;1748361240543 -48 125630830;5448984842561 -47 125630828;-1205\
    17624366185 -51 125630768;-142352602871909 -50 125630767;-304788012806997 -51 125630766;-7\
    6919669825483 -50 125630764;-193472303107475 -51 125630763;114799745136927 -51 125630762;2\
    11643151244745 -51 125630761;-110853020178349 -51 125630734;1767287525231 -48 125630732;-2\
    931567543989 -49 125630731;-131341444832731 -50 125630729;-2541130992091 -46 125630728;-47\
    239980616783 -50 125630608;-2687094606277 -48 125630607;-43569028020365 -51 125630606;-332\
    00675019519 -50 125630604;60677737699595 -51 125630603;900985099571 -50 125630602;68322485\
    063509 -50 125630601;-14860100030225 -49 125630600;-6185933106945 -50 125630597;-653531323\
    5459 -50 125630596;37812399837745 -51 125630574;75251084855143 -51 125630572;1201888219635\
    3 -49 125630571;69438517750699 -49 125630569;18675464384713 -51 125630568;781885532245 -4\
    7 125630564;-34995685755849 -51 125630563;-98139558864451 -51 125630512;-16124517075867 -5\
    0 125630511;-13849895914261 -48 125630510;39268079761587 -51 125630508;-639635049679 -45 1\
    25630507;-11790719978057 -51 125630506;12390053953475 -51 125630505;-29875264953239 -51 12\
    5630504;-3190815315063 -50 125630501;-25516688094651 -51 125630500;-63360773132939 -51 125\
    630499;-5015181595071 -50 125630498;-1030740412479 -51 125630497;184057157233981 -51 12562\
    7920;20426391031723 -51 125627888;21957500328549 -51 125627887;149278627419955 -51 1256278\
    56;53536756747253 -49 125627855;31962471787603 -51 125627854;5273270976613 -46 125627792;1\
    68178145717687 -51 125627791;15177147302739 -48 125627790;17199504595383 -49 125627788;213\
    4151724285 -49 125627760;44996935278781 -50 125627759;39843724814821 -51 125627758;1644415\
    336197 -48 125627756;5031711573211 -48 125627728;-15608184227447 -48 125627727;21672670849\
    39 -49 125627726;13294141012643 -49 125627724;-81516952987823 -50 125627723;2990567506425\
    9 -50 125627722;14707271416223 -50 125627696;-77852183916851 -50 125627695;-1403591509626\
    3 -51 125627694;-39230494568605 -51 125627692;-19639861948631 -49 125627691;11265990428244\
    7 -51 125627690;-9188733658313 -50 125627689;-27742864595523 -49 125627664;-12622119691551\
    3 -51 125627663;51481000090933 -51 125627662;22225141447471 -51 125627660;15087478748607 -\
    51 125627659;-43749651994017 -50 125627658;-131742017034391 -51 125627657;-52061796111871 \
    -51 125627656;-5843326291425 -48 125627568;-47686616081581 -49 125627567;236577151650585 -\
    51 125627566;47053270260213 -50 125627564;45688349732965 -50 125627563;-13848323548989 -4\
    9 125627562;15297131315487 -50 125627561;-142743238485657 -51 125627560;-4776452599345 -5\
    0 125627557;-1777106743471 -48 125627536;-145379195812465 -51 125627535;119041546131681 -5\
    1 125627534;-11940232427827 -50 125627532;-8764628811615 -51 125627531;8213224872879 -50 1\
    25627530;-4044107147005 -51 125627529;-130555002237931 -51 125627528;-32551411393253 -51 1\
    25627525;-22707718272041 -51 125627524;52365353109939 -51 125627504;-50073548891099 -50 12\
    5627503;75884339966983 -51 125627502;22491392330801 -51 125627500;73692478600233 -51 12562\
    7499;-82900281737901 -51 125627498;-24123737286281 -51 125627497;-95246601803263 -51 12562\
    7496;-46321478905503 -51 125627493;-26906785382379 -51 125627492;446190234431 -48 12562749\
    1;-6570383530043 -49 125627440;-25831772095525 -50 125627439;-453477549807 -47 125627438;3\
    1162271049069 -51 125627436;3234481317251 -48 125627435;-644355092879 -46 125627434;701224\
    8488717 -50 125627433;24722337086415 -51 125627432;4704766408853 -50 125627429;-3663151085\
    6961 -51 125627428;315635782691 -50 125627427;8052874458631 -51 125627425;-1139681408869 -\
    51 125627408;-9600749511451 -49 125627407;-16067050693165 -51 125627406;1517269267981 -51 \
    125627404;-15822001036505 -51 125627403;-44611781645083 -51 125627402;-5135270254843 -47 1\
    25627401;-41155404547 -51 125627400;-6384155317667 -51 125627397;1643634880291 -47 1256273\
    96;22082658621 -46 125627395;18395190946055 -51 125627393;33640027698949 -51 125626734;259\
    09740824047 -51 125626731;-14519514452578238606303 -76 125626704;-34491514410460080687685 \
    -76 125626702;-12201644862838219455565 -75 125626699;3859058896441157452573 -74 125626698;\
    -9184468839469788454057 -76 125626667;-13355815255470300590841 -76 125626666;7177886871452\
    75023073 -72 125626665;-70777498984375464365993 -77 125626544;-8409553163351588785855 -74 \
    125626543;13334449556057663246649 -76 125626542;16025830620110921122711 -77 125626539;-811\
    9552196114530257803 -77 125626538;-7926757332095522702363 -75 125626537;782314008815363649\
    0115 -76 125626533;-29864763635803920616703 -77 125626512;-28328301517956358658239 -76 125\
    626511;18613825291679674290387 -77 125626510;4129559870501838120859 -76 125626507;-6390896\
    456600949805341 -77 125626506;-2237452382212075330029 -76 125626505;-197174028668142764938\
    27 -77 125626504;-16462678306303392578107 -76 125626501;-214397444713782773227 -72 1256265\
    00;8571134258094345417559 -75 125626475;12500568434190416579821 -76 125626474;156532842840\
    96700589617 -77 125626473;-1657998007679709679441 -76 125626469;-2096882691399414429551 -7\
    7 125626468;-110020274971378442383 -71 125626467;-28508950858250607324023 -76 125626416;68\
    52300792710414266853 -77 125626415;2570766246619 -50 125626414;2291653908873 -51 125626412\
    \x3b37903380056359 -49 125626411;231163504361820714003 -72 125626410;-18553407606162102579\
    39 -75 125626409;-8171849147165176190015 -77 125626408;-2704176706711686219707 -75 1256264\
    05;2168371776768105739209 -77 125626404;19139686471439403601671 -77 125626403;112594163434\
    537 -51 125626401;100264560512183 -51 125625808;18136850306215 -48 125625806;1326347908769\
    79 -50 125625744;47508933492717 -50 125625743;-16270806002147 -51 125625742;-1421324260963\
    7 -51 125625740;6690016770157 -48 125625710;2859327609283 -46 125625708;155662870993211 -5\
    0 125625488;-32157030741619 -50 125625487;208884802289253 -51 125625486;-78761408724311 -5\
    0 125625484;13002619685141 -50 125625483;64226593745323 -51 125625482;-7816660558269 -48 1\
    25625481;44037826254515 -51 125625477;7676259811783 -49 125625476;45684186433033 -50 12562\
    5454;-6470558500711 -47 125625452;18979361058763 -49 125625451;-146735685026983 -51 125625\
    449;-20978379238073 -50 125625448;-178945854974711 -51 125625444;-16255588073845 -49 12562\
    5443;1150348340807 -46 125625358;-11956223090091 -50 125625356;3157514089899 -49 125625355\
    \x3b-10107174858705 -48 125625348;-8857318504733 -51 125625347;15803716855849 -51 12556625\
    6;98744219273 -45 125566254;-2574261418037 -51 125566252;-2616440783253 -50 125566250;5399\
    612077691 -51 125566249;-13755722436699 -50 125566159;-1124664812189 -49 125566154;7312260\
    19857 -48 125566153;6412048814149 -51 125566151;5151686036243 -49 125566062;-1488849820179\
    1 -50 125566060;3503099053971 -50 125566059;-9235343042407 -51 125566057;-13363184472697 -\
    51 125566054;-16578522944521 -50 125566052;-1424159182839 -51 125566051;13508112495381 -5\
    1 125565966;-2464014724429 -51 125565964;-9992768535099 -51 125565963;-5448979712151 -49 1\
    25565961;-4424454054855 -51 125565958;6671517708043 -50 125565956;-22774177950261 -51 1255\
    65955;-487138406733 -51 125565953;4251247781291 -50 125565952;45484865539857 -50 125562352\
    \x3b38157311087255 -50 125562351;24944370087109 -51 125562192;17594046396739 -51 125562191\
    \x3b-696868629075 -47 125562190;10811476665521 -51 125562186;1782553257367 -47 125562160;2\
    7228579255711 -51 125562159;-3452513272469 -49 125562158;-3945677744085 -51 125562156;6786\
    18917385 -49 125562154;-5893882892903 -51 125562153;34056649537769 -51 125562096;697080664\
    4061 -49 125562095;5984717953241 -49 125562094;5270180488493 -48 125562092;-7379459194075 \
    -51 125562091;21872112031331 -51 125562090;-1491694505669 -49 125562089;12764318355797 -5\
    0 125562063;10124987757865 -51 125562058;6312150761071 -50 125562057;-3769289782021 -51 12\
    5562055;-50037342546351 -51 125562031;-19549839256979 -51 125562026;-17142545504063 -51 12\
    5562025;3335850238363 -51 125562023;-429538089141 -46 125562022;1706842614595 -50 12556202\
    1;51960912063141 -51 125561968;10857400615739 -51 125561967;1114168884497 -47 125561966;60\
    08798100081 -49 125561964;3765439544587 -49 125561963;10512654950343 -50 125561962;1826139\
    2743369 -50 125561961;-1987115130625 -49 125561959;3825750804127 -51 125561958;14485490899\
    53 -50 125561957;-11640110028057 -49 125561956;20184970012181 -51 125561955;3229151646251 \
    -51 125561872;-27738561347323 -51 125561871;-17494544311801 -51 125561870;4709484472173 -5\
    1 125561868;14316649275577 -50 125561867;34357402354735 -51 125561866;-6593057067851 -50 1\
    25561865;-4547059217539 -51 125561863;-6551980091441 -51 125561862;-42732291202157 -51 125\
    561861;26168943906125 -51 125561860;4158482716229 -50 125561859;1151600949987 -48 12556185\
    7;16643035274407 -51 125561856;86194263246773 -51 125560272;42662997734513 -51 125560270;1\
    26290628656383 -51 125560208;16453214213771 -49 125560207;108498807184293 -50 125560206;40\
    945862304333 -50 125560204;879019219171 -46 125560174;28923160002295 -51 125560172;3842602\
    1648997 -51 125560112;122822522470671 -51 125560111;-684693678095 -47 125560110;5248696543\
    2751 -50 125560108;56560135407 -49 125560107;-5360456738409 -50 125560106;-21121357314507 \
    -51 125560105;-5759981236835 -50 125560016;4366376910921 -49 125560015;22543612966399 -50 \
    125560014;27901286887935 -51 125560012;4453556423113 -49 125560011;-1964378212711 -51 1255\
    60010;11006624312507 -50 125560009;-2847375939323 -51 125560007;-62354548925319 -51 125559\
    952;-16399286831981 -51 125559951;-84654461211495 -51 125559950;-15661114224573 -48 125559\
    948;-1162009119559 -47 125559947;-24969216348141 -50 125559946;-44116366499629 -51 1255599\
    45"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 600).take 422) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.rows).drop 88).take 422 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 88
    422 EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 930).take 434) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rows).drop 418).take 434 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418
    434 EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 856
    (certificateNumeral% "114224705109493903912587766642187557043604228635564510521815422575341\
    1447779217949020376325734315735889664230006493879317460244514713094261293397111351402516\
    4670775988869540073768178054623208188045638391800595341453823120142599553721537677850128\
    6925489320070373117346913847626634000757991969934865186574477994")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 600).take 422)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 930).take 434) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-16221494459271 -51 125559943;4338797\
    7676689 -51 125559942;-5584087242519 -47 125559941;-669298777815 -49 125559940;35583916585\
    273 -50 125559918;12070069505027 -48 125559916;12914451166907 -51 125559915;4951650344596\
    5 -51 125559913;44095442432075 -51 125559910;-130609347297917 -51 125559908;6704435800323 \
    -51 125559907;14041980391051 -51 125559822;2946698674205 -48 125559820;-18974243876121 -5\
    1 125559819;5604241378919 -51 125559817;-20665744899557 -51 125559814;6321994785641 -49 12\
    5559812;36530894375299 -51 125559811;4859771810405 -51 125559808;109483842611907 -50 12555\
    9088;62782836684419 -48 125559086;29236894352713 -49 125559084;16799303790167 -50 12555908\
    2;21289323633143 -50 125559081;60234441471515 -49 125558991;154053086737371 -51 125558986;\
    17840879721209 -50 125558985;54165264374457 -51 125558983;68905719600115 -50 125558894;187\
    26854836247 -48 125558892;113889339225963 -51 125558891;-125404279402023 -50 125558889;994\
    30303193973 -51 125558886;-59391690673429 -49 125558884;-77514506545475 -50 125558883;-161\
    51828224351 -51 123731408;5937718197111 -51 123731406;-11073965532095 -51 123731344;-99747\
    30781935 -51 123731343;10206874284881 -51 123731342;281044844505 -50 123731340;-2658043320\
    7995 -50 123731088;47103769890585 -51 123731087;524803750213 -47 123731086;-3965150103397 \
    -51 123731084;26173698865981 -51 123731082;-267412273147 -51 123731081;-409227602597 -49 1\
    23731077;6346593342693 -50 123731076;-2062233375119 -50 123731054;4860913270397 -51 123731\
    052;274369373811 -49 123731049;2792545933209 -51 123731048;-18343870510931 -50 123731044;-\
    1703757422347 -49 123731043;-43887098729439 -51 123730992;-5812369262385 -49 123730991;419\
    71897540677 -51 123730990;-15790384520941 -49 123730988;10175586733983 -50 123730986;-2164\
    036246095 -50 123730985;17853944033883 -51 123730984;11584320331207 -51 123730983;-9923544\
    578679 -50 123730982;-10152998251629 -51 123730981;7382389374643 -49 123730980;34467119056\
    85 -49 123730979;5522686016511 -50 123730978;-101768470005 -50 123730977;8789581549561 -5\
    0 123730958;1646573091203 -50 123730956;-14606709702975 -51 123730948;-2669015065449 -51 1\
    23730947;-6563225656025 -51 123730945;-7127033126697 -51 123730384;9478819989019 -50 12373\
    0382;2652686840805 -50 123730320;-16093028838741 -51 123730319;941300731445 -51 123730318;\
    -458130481163 -47 123730316;-17881712170811 -51 123730064;-26845452458169 -51 123730063;-1\
    0843100508657 -50 123730062;-3318148398307 -48 123730060;-11932211181441 -51 123730058;-38\
    473116882073 -51 123730057;-2203907151269 -48 123730053;1020924019089 -50 123730052;-23783\
    31150715 -50 123730030;1255661012979 -49 123730028;42608326016239 -51 123730025;7228860923\
    743 -50 123730024;11362559582669 -51 123730020;18119798911933 -51 123730019;2774586532317\
    5 -51 123729968;-35308253346783 -51 123729967;-19033451178245 -51 123729966;-1365797396446\
    5 -50 123729964;-21381994687447 -51 123729962;9498963322937 -50 123729961;6808988724319 -5\
    0 123729960;1193024979633 -49 123729959;-9247951469793 -51 123729958;-2492517660229 -49 12\
    3729957;-12923182599899 -51 123729956;8101761880413 -50 123729955;7805015837567 -49 123729\
    954;-501159321909 -49 123729953;27095330509173 -51 123600400;9271237825559 -49 123600368;2\
    3550405161479 -50 123600367;-7731050320359 -50 123600336;18885132059137 -50 123600335;1312\
    5848638753 -51 123600334;-786355459117 -51 123600272;10869207530957 -50 123600271;10216697\
    22699 -48 123600270;1977879122897 -49 123600268;-39920986293061 -51 123600208;-16318404836\
    081 -50 123600207;-15632257815865 -51 123600206;-3403689680305 -48 123600204;289338135814\
    9 -48 123600202;-18268674181877 -51 123600176;-3329946987111 -48 123600175;25608169165681 \
    -51 123600174;-14837053537573 -50 123600172;-8372298808533 -49 123600170;23339039862515 -5\
    1 123600169;-36690036318463 -51 123600144;-23088802823423 -51 123600143;36561811998435 -5\
    1 123600142;-39868966968787 -51 123600140;2641653951415 -49 123600138;-10171828584423 -51 \
    123600137;3931481885581 -51 123600136;23729632108483 -51 123600080;18208708494407 -50 1236\
    00079;42839653078967 -51 123600078;1123952900747 -49 123600076;-38046201059839 -51 1236000\
    74;3025063437819 -48 123600073;16008219852503 -51 123600072;2769766262871 -51 123600070;77\
    16499946679 -50 123600048;14515171625757 -50 123600047;-14148363482017 -51 123600046;-2725\
    655291801 -50 123600044;9441046163671 -49 123600042;92826832767 -46 123600041;-83912031028\
    5 -51 123600040;1970988636975 -51 123600038;-2273307171665 -50 123600037;33173989981657 -5\
    1 123600016;-11666964339353 -51 123600015;-9151130815223 -49 123600014;12499287580381 -50 \
    123600012;18480841201313 -51 123600010;38133216371575 -51 123600009;-22166255281895 -51 12\
    3600008;-7047741326149 -49 123600006;509663875469 -49 123600005;1066619406259 -50 12360000\
    4;-74783919608117 -51 123599984;496659525171 -47 123599983;-15604994349287 -51 123599982;1\
    0084505428639 -51 123599980;21351391728455 -50 123599978;1625083377315 -48 123599977;15304\
    860154837 -51 123599976;6629441561545 -51 123599974;-1531334879389 -49 123599973;-10919255\
    73595 -49 123599972;-11122946501841 -51 123599971;-16787740376431 -51 123599952;-781902342\
    4807 -50 123599951;-3263193620261 -48 123599950;-6128144871125 -49 123599948;-165780757343\
    31 -51 123599946;2379767027785 -51 123599945;-457018704813 -46 123599944;8667212850723 -5\
    1 123599942;-6920340703721 -51 123599941;-12029998011159 -51 123599940;767218926107 -47 12\
    3599939;2920672439777 -50 123599938;-2243456290509 -49 123599920;-6336955532813 -50 123599\
    919;1774374788005 -49 123599918;-2601194196095 -47 123599916;-1101892858327 -51 123599914;\
    -1576523205073 -50 123599913;3934790575551 -50 123599912;-26145575161671 -51 123599910;556\
    6176332251 -50 123599909;5270683871219 -48 123599908;10281257532237 -50 123599907;88932078\
    96949 -51 123599906;-101768470005 -50 123599905;31441800437457 -51 123599888;-192056163554\
    47 -50 123599887;5890455419219 -51 123599886;12786276356701 -51 123599884;-7824865159753 -\
    49 123599882;25330157417529 -51 123599881;-6650743286219 -51 123599880;19983441690949 -51 \
    123599878;964809246135 -48 123599877;5930427571623 -51 123599876;-1253142161819 -51 123599\
    875;1254206393693 -50 123599874;-9956458664415 -51 123599873;87331197619381 -51 123599376;\
    49774634486879 -51 123599344;17427101315131 -50 123599343;2607034512105 -48 123599312;-159\
    5320177079 -48 123599311;4863451509889 -50 123599310;66470792687767 -51 123599248;-1361039\
    634137 -51 123599247;22300447286581 -51 123599246;-11650190146631 -51 123599244;-797838663\
    4133 -50 123599184;-81698495752023 -51 123599183;-104347084928401 -51 123599182;-587567313\
    46543 -51 123599180;51584651955777 -50 123599178;11868697378975 -50 123599152;-84179887165\
    735 -51 123599151;-56121127320489 -51 123599150;-5601560334517 -48 123599148;-395661058738\
    71 -51 123599146;23251927880929 -50 123599145;-34335252885529 -49 123599120;-1012680270189\
    07 -51 123599119;-75704514634233 -51 123599118;-8069192597147 -49 123599116;2920647864860\
    1 -49 123599114;8719013224707 -51 123599113;11312372508319 -49 123599112;36362586734549 -5\
    1 123599056;-9038378793135 -51 123599055;-17482102893523 -50 123599054;-1008971690289 -47 \
    123599052;-48741975749495 -51 123599050;-17664994846929 -51 123599049;-4423739290767 -49 1\
    23599048;-5095272972577 -49 123599046;-4916909891155 -51 123599024;-780899749321 -49 12359\
    9023;7313874054529 -50 123599022;-12191107454175 -50 123599020;-8516089665661 -50 12359901\
    8;-29436405524441 -51 123599017;-15062468814133 -51 123599016;-2744089642165 -49 123599014\
    \x3b2069653530167 -48 123599013;643914974275 -46 123598992;22638179517841 -51 123598991;-5\
    6247393250213 -51 123598990;-24247293505301 -50 123598988;27618598373329 -51 123598986;-65\
    996283877717 -51 123598985;14426076484013 -50 123598984;29749299404375 -51 123598982;-3135\
    8805756961 -51 123598981;4175353879489 -50 123598980;-20077097244987 -51 123598960;-242744\
    12080225 -51 123598959;-394313097207 -48 123598958;2988382043027 -51 123598956;-1121031867\
    9903 -50 123598954;25144077638591 -51 123598953;529311963799 -49 123598952;-7901617854657 \
    -48 123598950;36873214547239 -51 123598949;11540462913809 -50 123598948;12464936615041 -5\
    0 123598947;4857176429809 -49 123598928;-13216777101473 -51 123598927;-24899904583301 -51 \
    123598926;-1699700161335 -50 123598924;2618009344859 -47 123598922;933997741359 -48 123598\
    921;7821532902313 -49 123598920;-4074181038675 -51 123598918;-3088962765987 -51 123598917;\
    7522716555155 -51 123598916;1482200200375 -50 123598915;-7306586021633 -51 123598914;66979\
    45251307 -49 123598896;21926529831853 -50 123598895;-12035325373053 -51 123598894;59997794\
    6487 -50 123598892;11165036056683 -51 123598890;-17091414707517 -51 123598889;112880735975\
    5 -49 123598888;-4744252284793 -51 123598886;-21625806702819 -51 123598885;-2135972851317\
    3 -51 123598884;29400655251263 -51 123598883;45219687836855 -51 123598882;-501159321909 -4\
    9 123598881;14517808930405 -50 123598288;-1530014322519 -50 123598286;41035323426097 -50 1\
    23598224;24185369183371 -51 123598223;26345978026423 -51 123598222;62567660503853 -51 1235\
    98220;-5355958930909 -51 123598000;673347345151 -48 123597999;1743101654769 -51 123597998;\
    -55541659131859 -51 123597996;-36030050066921 -51 123597993;10708056284499 -51 123597989;1\
    506652644913 -48 123597968;-33685200116613 -51 123597967;-21659192728779 -50 123597966;876\
    9286699361 -49 123597964;5700934432453 -50 123597962;53701661236781 -51 123597961;-3270240\
    106933 -48 123597957;14518111800941 -50 123597956;-13455611737907 -49 123597936;-442402640\
    0315 -50 123597935;-42847657940357 -51 123597934;9835848052997 -51 123597932;397755696112\
    9 -48 123597930;4369860373389 -51 123597929;4410532036161 -51 123597928;-19831679417487 -5\
    0 123597925;49173416721197 -51 123597924;2754834643657 -51 123597923;-13135660149169 -50 1\
    23597904;-10718614078499 -50 123597903;603827747097 -47 123597902;209233833589 -49 1235979\
    00;-29602724900433 -51 123597898;-26603075266605 -51 123597897;-1959845569067 -49 12359789\
    6;-729276870121 -49 123597894;3120017386485 -49 123597893;-22367113262443 -51 123597892;80\
    18444363005 -50 123597891;-8440033739793 -51 123597890;-709336414141 -48 123597838;-713556\
    5033543 -49 123597836;10174937353637 -51 123597829;-3320178031185 -50 123597828;6575425987\
    281 -51 123597827;18474926897723 -51 123597826;28229266430549 -51 123597264;3375838411844\
    5 -50 123597262;17690825954177 -49 123597200;7890721334237 -49 123597199;7439628849989 -5\
    1 123597198;48019813711833 -51 123597196;-9892673153911 -50 123596976;-37511706685539 -50 \
    123596975;32766591958891 -50 123596974;-89622235542697 -51 123596972;-739738852625 -49 123\
    596969;19012893927487 -50 123596965;-10541192859627 -48 123596944;-101101016758991 -51 123\
    596943;-24057892089717 -51 123596942;-45394701866853 -51 123596940;-6918511564147 -51 1235\
    96938;-49213498704249 -51 123596937;-18512696004823 -50 123596933;21242172086193 -49 12359\
    6932;-72600980186283 -51 123596912;-5813552377787 -50 123596911;-17460116870313 -48 123596\
    910;-120136490277691 -51 123596908;1484128750649 -48 123596906;27054623782555 -51 12359690\
    5;-4311995551183 -51 123596904;-1376154865039 -50 123596901;41582904178953 -50 123596900;5\
    1317291589427 -51 123596899;20601352423261 -51 123596880;-23083320305609 -51 123596879;-32\
    74624017631 -51 123596878;35628542780733 -51 123596876;537480659913 -48 123596874;-2692528\
    071147 -48 123596873;-28489965841193 -50 123596872;-8846280957207 -51 123596870;-224139677\
    92359 -50 123596869;-8132776227189 -48 123596868;-13960186379947 -50 123596867;26015807867\
    79 -51 123596866;5341774873191 -50 123596304;-39802747369495 -50 123596272;29318001215991 \
    -50 123596271;5616673126081 -49 123596240;18171673024613 -50 123596239;3594065220821 -50 1\
    23596238;12111552866615 -51 123596176;3836366223293 -50 123596175;-2033516503289 -51 12359\
    6174;3674713401289 -50 123596172;-75593280181465 -51 123595952;-47261293456421 -51 1235959\
    51;29524557246941 -50 123595950;11342149504873 -50 123595948;991392490415 -50 123595946;60\
    23666034439 -49 123595941;-23686790544083 -50 123595920;-108113231057 -42 123595919;112097\
    41328475 -50 123595918;11891818629809 -50 123595916;-15728071048511 -50 123595914;-2093947\
    0859831 -51 123595913;-26104935316365 -51 123595909;42659034767195 -51 123595908;-66010521\
    549413 -50 123595888;-17197532786893 -50 123595887;16557074792665 -49 123595886;-461347741\
    78061 -51 123595884;-74057890926475 -51 123595882;-12422260047431 -51 123595881;-662788980\
    0897 -49 123595880;-1047567965727 -50 123595877;-10990239923183 -50 123595876;353591290561\
    5 -50 123595875;9303696588263 -51 123595824;21521780598133 -51 123595823;3982627345155 -5\
    0 123595822;1627390159327 -47 123595820;8852253430433 -51 123595818;-38265458943873 -51 12\
    3595817;-15346463043797 -51 123595816;-6298486004313 -51 123595814;-13826658133485 -50 123\
    595813;-488752753685 -47 123595812;-2434087326983 -50 123595811;2769766262871 -51 12359580\
    9;-23441596428171 -51 123595792;-5791045377101 -51 123595791;-89928541721 -51 123595790;52\
    22380601501 -51 123595788;-7770463835261 -49 123595781;30785220044655 -51 123595780;-18953\
    364085219 -51 123595779;2904518540079 -49 123595777;66663855792437 -51 123534800;-27063362\
    70305 -50 123534798;-127229076117311 -51 123534640;-8555586392331 -49 123534639;5436812074\
    74637 -51 123534638;-47950781776625 -50 123534636;127174854204993 -51 123534634;3734230180\
    3201 -50 123534633;91899732556513 -51 123534606;177137199544147 -51 123534601;137478617566\
    45 -51 123534600;-46075101908035 -51 123534384;-13008766722413 -51 123534383;-504172482150\
    5 -47 123534382;-68466887813465 -51 123534380;-29084551348973 -50 123534378;11069069498344\
    7 -51 123534377;-941110711873 -48 123534376;2313838226243 -49 123534373;5715572767459 -51 \
    123534372;1523401776191 -51 123534370;-2316304334161 -49 123534369;-970072203619 -44 12353\
    4350;17054322608977 -50 123534348;-21778766481939 -50 123534345;13459698084709 -50 1235343\
    44;11826695375781 -49 123534340;707936451815 -50 123534339;12654939494461 -50 123534337;-4\
    307916812453 -51 123534336;-3285695564743 -51 123469264;-15776542994239 -51 123469262;-136\
    19107545157 -50 123469200;423434647579 -49 123469199;12149292052657 -50 123469198;-1440122\
    098339 -48 123469196;19481440286959 -51 123469104;-15025967346383 -50 123469103;1054071983\
    2581 -50 123469102;4292641364649 -51 123469100;-2616440783253 -50 123469098;5399612077691 \
    -51 123469097;-24721392482511 -51 123469008;-1648016096681 -50 123469007;15486744454915 -5\
    1 123469006;-2050675307097 -48 123469004;-1124664812189 -49 123469002;731226019857 -48 123\
    469001;6412048814149 -51 123468999;17414181261703 -51 123468944;-24832619116195 -51 123468\
    943;22050365709727 -50 123468942;8195207499857 -51 123468940;16322838541783 -50 123468938;\
    -1401916131341 -49 123468937;13531242607715 -51 123468935;57375096627 -50 123468934;-19341\
    020788391 -50 123468933;-87426077487 -43 123468932;7411744649955 -50 123468910;-2466834135\
    1715 -51 123468908;-1875404246093 -49 123468905;-21666161375763 -51 123468902;-17946825287\
    045 -50 123468900;16292727203385 -51 123468899"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 1022).take 321) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.rows).drop 510).take 321 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 510 321
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 1364).take 488) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rows).drop 340).take 488 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 340 488
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 809
    (certificateNumeral% "395766379354243332708344265466882206196529932759627418805562337136944\
    9794288566635768181866140978473472940572389562319444893198995225735443069901043215922138\
    3916279111069779086816216144623834074733030238715996800119320333128542844817355076683916\
    4461218538592140158722280208209524984490")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 1022).take 321)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 1364).take 488) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6792427190625 -49 123468848;201877438\
    27441 -51 123468847;18983852124891 -51 123468846;6233773017201 -50 123468844;3414015213617\
    9 -51 123468842;-14170517953561 -51 123468841;-389222146673 -49 123468839;-14331355987935 \
    -51 123468838;11659138041 -42 123468837;-70388462404229 -51 123468836;2262092514429 -50 12\
    3468835;11317998763909 -50 123468834;-8166252771949 -51 123468833;25486983657265 -51 12346\
    8814;4113954925197 -50 123468812;-5448979712151 -49 123468809;-4424454054855 -51 123468806\
    \x3b-15146322669445 -50 123468804;-7899930255705 -50 123468803;-12594198059239 -51 1234688\
    01;4251247781291 -50 123468800;-2903371910111 -49 123468240;8386207343763 -51 123468238;11\
    705352436047 -51 123468176;-1542570003873 -49 123468175;1321953246075 -49 123468174;106276\
    35932445 -50 123468172;16487201847197 -50 123468080;17091458388021 -51 123468079;-45424163\
    5523 -48 123468078;3478142409411 -47 123468076;45484865539857 -50 123468074;3815731108725\
    5 -50 123468073;19436145843859 -51 123467984;14837081384287 -50 123467983;7270289976117 -5\
    1 123467982;-5867096207179 -50 123467980;34056649537769 -51 123467978;6970806644061 -49 12\
    3467977;-7379459194075 -51 123467975;23660436771197 -51 123467920;-15099525727791 -50 1234\
    67919;1192376198283 -49 123467918;-11738907462859 -51 123467916;30004679757195 -50 1234679\
    14;3288892118041 -50 123467913;23721792740655 -51 123467911;-2034384992325 -50 123467910;-\
    35469182043599 -51 123467909;15798572333981 -51 123467908;5298586086439 -50 123467886;-775\
    4574835675 -51 123467884;-74435832871633 -51 123467881;-2591241728509 -48 123467878;-26506\
    982943473 -51 123467876;-1109277327427 -50 123467875;5725703010321 -50 123467824;-13573416\
    993491 -51 123467823;-36852721605 -49 123467822;-4030975772767 -51 123467820;-399273251482\
    3 -49 123467818;-1694397117097 -50 123467817;2392944919731 -47 123467815;768859183593 -48 \
    123467814;-1039543071363 -48 123467813;249780828871 -50 123467812;-1144356412333 -50 12346\
    7811;1166580303235 -48 123467810;2428704764257 -50 123467809;41422833156189 -50 123465232;\
    78799850198767 -51 123465200;4402666274331 -48 123465199;-527378317129 -50 123465168;26650\
    729183795 -51 123465167;-3990806677383 -50 123465166;21782984495435 -50 123465104;10320105\
    684535 -50 123465103;6945949224003 -51 123465102;-8406949823963 -50 123465100;-10527617697\
    09 -48 123465040;48767125515809 -51 123465039;-1924918431283 -50 123465038;8050210117719 -\
    51 123465036;10811476665521 -51 123465034;14499586669331 -50 123465008;830051494449 -49 12\
    3465007;1839552058667 -49 123465006;1156400416615 -47 123465004;678618917385 -49 123465002\
    \x3b-5893882892903 -51 123465001;13289635234187 -51 123464944;5752511519157 -51 123464943;\
    -4390978669731 -49 123464942;-8365243175327 -51 123464940;21872112031331 -51 123464938;-14\
    91694505669 -49 123464937;28955123633555 -51 123464912;-404686581411 -49 123464911;9312360\
    556343 -51 123464910;12007826224843 -51 123464908;10124987757865 -51 123464906;63121507610\
    71 -50 123464905;-3769289782021 -51 123464903;-23437718722341 -50 123464880;-742740094147\
    9 -49 123464879;2648590693517 -51 123464878;-78066723292797 -51 123464876;-14132030618005 \
    -50 123464874;-19078810953299 -51 123464873;-45876599863261 -51 123464871;-3089794646197 -\
    49 123464870;24960746671345 -51 123464869;8008178444581 -50 123464848;47584756584905 -51 1\
    23464847;6788397113315 -51 123464846;12574475566581 -51 123464844;6885666987413 -49 123464\
    842;3854025038479 -51 123464841;-27105492097337 -51 123464839;-1690470719857 -51 123464838\
    \x3b12660255720337 -49 123464837;-14610927058745 -51 123464836;-15425246006485 -50 1234648\
    16;-30823577409339 -51 123464815;-6690290967149 -49 123464814;2215941590939 -50 123464812;\
    4012402045655 -51 123464810;15132144221309 -50 123464809;-26630951468119 -50 123464807;-37\
    09227104331 -49 123464806;3715066963931 -49 123464805;-193382299181 -47 123464804;-2990585\
    5436005 -51 123464803;1365645925725 -49 123464752;-25691004645845 -51 123464751;2662917418\
    4311 -51 123464750;-13001494530253 -51 123464748;-2437892678997 -49 123464746;94743893803\
    1 -49 123464745;10658240070743 -51 123464743;-15610572863815 -51 123464742;-802318430171 -\
    50 123464741;-16112807358261 -51 123464740;14967520046275 -51 123464739;13072168196573 -5\
    1 123464737;4452348227807 -50 123464720;-1944923222675 -49 123464719;6437291331457 -51 123\
    464718;9833873272115 -49 123464716;34357402354735 -51 123464714;-6593057067851 -50 1234647\
    13;-4547059217539 -51 123464711;-6551980091441 -51 123464710;-19030100768521 -51 123464709\
    \x3b19968777657923 -50 123464708;6824936835281 -49 123464707;10729893851657 -50 123464705;\
    16643035274407 -51 123464704;39010842583871 -50 123464208;9568245026379 -51 123464176;1269\
    84077035771 -51 123464175;49928517022637 -50 123464144;67570929907825 -50 123464143;162846\
    9899559 -48 123464142;3833654094681 -46 123464080;33950717119141 -49 123464079;12186592123\
    303 -50 123464078;2828017177805 -51 123464076;149043455319097 -51 123464016;14822917476868\
    5 -51 123464015;8008332415621 -47 123464014;17361385803133 -50 123464012;42662997734513 -5\
    1 123464010;30677952521465 -49 123463984;55286880626185 -50 123463983;169505351983909 -51 \
    123463982;26524954159989 -49 123463980;108498807184293 -50 123463978;40945862304333 -50 12\
    3463977;8106237242923 -48 123463920;23598971333933 -51 123463919;2328705807051 -50 1234639\
    18;3182892722475 -47 123463916;879019219171 -46 123463914;28923160002295 -51 123463913;314\
    42070960197 -51 123463888;-3815571141275 -50 123463887;6123344242227 -50 123463886;-145479\
    6074115 -48 123463884;22543612966399 -50 123463882;27901286887935 -51 123463881;4453556423\
    113 -49 123463879;-136646141892261 -51 123463856;68639048708927 -50 123463855;932038644957\
    79 -51 123463854;-66808789625651 -51 123463852;-15571613892667 -51 123463850;2954667924065\
    5 -51 123463849;-22855936984953 -51 123463847;-8635823864883 -49 123463846;47051868676501 \
    -50 123463845;-28609235191441 -51 123463824;7135610101379 -50 123463823;41075036968879 -5\
    1 123463822;24271956001071 -50 123463820;14008529110509 -51 123463818;33307409754217 -51 1\
    23463817;-5304745910395 -50 123463815;5607851885825 -49 123463814;-150390593786113 -51 123\
    463813;-1941144228277 -48 123463812;-255301000630493 -51 123463792;-27059446614653 -49 123\
    463791;-26828290861615 -51 123463790;-105800306521255 -51 123463788;-52560603708561 -49 12\
    3463786;-193900485809107 -51 123463785;-88758135966873 -51 123463783;41462522624877 -51 12\
    3463782;57645574236067 -51 123463781;-58623072614465 -49 123463780;6317316767569 -51 12346\
    3779;15984826549395 -50 123463728;70451043422839 -51 123463727;-9641654173907 -51 12346372\
    6;-6002725471769 -51 123463724;67359646808905 -51 123463722;53978317606227 -50 123463721;-\
    689893513327 -51 123463719;6109559916371 -51 123463718;1561932799707 -47 123463717;4246762\
    7416415 -50 123463716;42674891997033 -51 123463715;-6289092634993 -50 123463713;1541389708\
    52501 -51 123463120;5015089684361 -46 123463118;130846175447465 -50 123463056;-25210200230\
    079 -49 123463055;-523249434455887 -51 123463054;16642376183129 -50 123463052;175567191968\
    89 -48 123462960;25648266218137 -49 123462959;-188864980719883 -51 123462958;8140008449530\
    9 -50 123462956;3278711009769 -51 123462954;-7106985834035 -49 123462953;63292184943419 -5\
    0 123462864;158479321306625 -51 123462863;116909488793301 -50 123462862;20953902182163 -5\
    1 123462860;-6097397719459 -51 123462858;10487739945753 -51 123462857;-4143731121533 -49 1\
    23462855;2858260995267 -48 123462854;45882098997503 -50 123462800;-489577885561855 -50 123\
    462799;14185299483739 -51 123462798;-377928384741433 -51 123462796;-157257281547357 -50 12\
    3462794;2933963714395 -47 123462793;20977531476013 -51 123462791;-122880671748965 -51 1234\
    62790;238888725635643 -51 123462789;-18387880603035 -49 123462788;6888521825659 -50 123462\
    766;47331734899937 -51 123462764;24272382562803 -50 123462761;-133209090908931 -51 1234627\
    58;-57328980970477 -51 123462756;-95288322244747 -51 123462755;-41218553204691 -51 1234626\
    70;20635199664025 -51 123462668;10882886635053 -50 123462665;27925835892631 -51 123462662;\
    -16440551707863 -49 123462660;-13426048988477 -51 123462659;5834923064277 -50 123462656;24\
    1114729301153 -51 123462096;187510375744105 -51 123462094;1642787706063391 -51 123461840;5\
    47258484334855 -50 123461838;154053086737371 -51 123461834;17840879721209 -50 123461833;87\
    763871954791 -51 123461831;21289323633143 -50 123461830;92780368618031 -48 123461776;18140\
    2502393927 -50 123461775;659678706681951 -50 123461774;503370496167369 -51 123461772;88316\
    6228218587 -51 123461770;355951273739255 -51 123461769;1298871398691457 -51 123461767;2072\
    45777910409 -49 123461766;138856550604069 -49 123461765;627669145015207 -51 123461764;5295\
    99503533749 -51 123461742;-161024553254083 -50 123461734;77255156720971 -51 123461732;-200\
    215005174185 -51 123461731;16542982697 -48 123338224;8049568546315 -51 123338223;-14058369\
    175485 -51 123338064;4824636832483 -51 123338063;-8115524378319 -51 123338062;-15776542994\
    239 -51 123338058;767988352967 -47 123338032;-12471652037305 -50 123338031;-8139825683931 \
    -49 123338030;1675830251755 -51 123338028;12149292052657 -50 123338026;-1440122098339 -48 \
    123338025;-505979802475 -51 123337935;15486744454915 -51 123337930;-2050675307097 -48 1233\
    37929;1014472474539 -51 123337903;25311436169635 -51 123337898;-9890212945337 -51 12333789\
    7;6525044499773 -51 123337894;11615657432135 -51 123337893;-5883316239105 -51 123337840;84\
    43923348677 -50 123337839;1606644720061 -50 123337838;11722816908463 -51 123337836;1731161\
    9041517 -51 123337834;997233876067 -48 123337833;-2047056677453 -49 123337830;-11159584007\
    449 -49 123337829;-9567677400393 -50 123337828;-7026218222987 -49 123337827;-427760193229\
    7 -50 123337807;-1619624496811 -47 123337802;14589310377337 -51 123337801;8435879948407 -5\
    1 123337798;968242455009 -47 123337797;-12813038827707 -50 123337795;8791519215289 -51 123\
    337794;5406554848911 -49 123337744;8468513767499 -50 123337743;6282074451307 -49 123337742\
    \x3b-11142347257137 -51 123337740;18983852124891 -51 123337738;6233773017201 -50 123337737\
    \x3b-14331355987935 -51 123337734;-2972217024961 -51 123337733;-21794935193235 -51 1233377\
    32;-48422520822353 -51 123337731;991676928953 -48 123337730;830407045207 -49 123337729;-81\
    66252771949 -51 123337728;-5468232751871 -51 123336208;144127435587 -48 123336176;-6662594\
    773073 -51 123336175;15495996543789 -50 123336144;28034204242617 -51 123336143;41422833156\
    189 -50 123336142;-296014459779 -47 123336080;-2627859982811 -50 123336079;78799850198767 \
    -51 123336078;4402666274331 -48 123336076;12372565791161 -51 123336016;2727275119263 -51 1\
    23336015;63063637477833 -51 123336014;8037222983095 -49 123336012;8386207343763 -51 123336\
    010;14099332478749 -51 123335984;-10583455498833 -51 123335983;4783486616523 -49 123335982\
    \x3b1594814676859 -46 123335980;1321953246075 -49 123335978;10627635932445 -50 123335977;-\
    5914311861657 -50 123335888;-7772635309853 -49 123335887;13289635234187 -51 123335886;5752\
    511519157 -51 123335884;7270289976117 -51 123335882;-5867096207179 -50 123335881;-14042225\
    44247 -50 123335856;1016063272723 -51 123335855;34996399231819 -51 123335854;4209455812224\
    9 -50 123335852;-4089404202219 -51 123335850;-8633163810089 -49 123335849;-9222728767515 -\
    50 123335846;-16691397536255 -50 123335845;-13221062267899 -50 123335824;-11457282076627 -\
    49 123335823;-54172874506021 -51 123335822;-7967620684525 -51 123335820;366985908479 -49 1\
    23335818;-5990668772115 -50 123335817;-2185699497803 -46 123335814;22737101126371 -51 1233\
    35813;23521826829939 -51 123335812;-2154962350263 -47 123335792;22587818420917 -51 1233357\
    91;-46109031038393 -51 123335790;-16449279248417 -51 123335788;-15434174644679 -51 1233357\
    86;-27726797373829 -51 123335785;-12345553099597 -49 123335782;41800847877905 -51 12333578\
    1;996097174361 -48 123335780;-15109471608709 -51 123335779;-8427002887563 -50 123335760;21\
    12234306353 -50 123335759;20087200516003 -50 123335758;16591546758177 -51 123335756;492473\
    0676677 -50 123335754;2797110796987 -49 123335753;20312060235285 -51 123335750;-2368491459\
    13 -48 123335749;-36757242326925 -51 123335748;8012699392157 -50 123335747;19076888348157 \
    -51 123335746;9205600799927 -51 123335696;49149400390955 -51 123335695;13339711140413 -51 \
    123335694;9752871354887 -50 123335692;-36852721605 -49 123335690;-4030975772767 -51 123335\
    689;768859183593 -48 123335686;3213209846333 -50 123335685;-29361950710597 -51 123335684;-\
    5042919374655 -51 123335683;-15721075601555 -51 123335682;2428704764257 -50 123335680;-133\
    96550444825 -51 123335152;-2030859714027 -51 123335151;160495070629477 -51 123334992;52363\
    283140823 -50 123334991;21165442021233 -50 123334990;39010842583871 -50 123334986;92712185\
    742501 -50 123334960;107735817240777 -50 123334959;133569586520975 -51 123334958;171919734\
    7939 -47 123334956;9568245026379 -51 123334954;126984077035771 -51 123334953;2767872731603\
    7 -50 123334863;8106237242923 -48 123334858;23598971333933 -51 123334857;41569473407991 -5\
    1 123334831;-14183789052811 -49 123334826;-29660284681119 -50 123334825;-23523942987697 -5\
    1 123334822;-124904499475 -44 123334821;-25327428662399 -50 123334768;92845129524997 -51 1\
    23334767;-16725601248755 -48 123334766;-5113451712295 -49 123334764;-26436614109151 -48 12\
    3334762;7325191534733 -49 123334761;-46510963519441 -50 123334758;-230017618358247 -51 123\
    334757;58567164377645 -50 123334756;116069489388239 -51 123334755;28676425811303 -51 12333\
    4735;112142379214137 -51 123334730;38198273054107 -49 123334729;9142175181397 -50 12333472\
    6;39832674410825 -51 123334725;8120445863809 -49 123334723;2211029526631 -49 123334722;179\
    2039956447 -51 123334128;48290678800027 -51 123334127;5673258610591 -51 123333968;46364716\
    27831 -49 123333967;25533814129439 -51 123333966;-3990806677383 -50 123333962;-26880307749\
    65 -51 123333936;10639307424137 -49 123333935;39107951812051 -51 123333934;2448537881527 -\
    51 123333932;6945949224003 -51 123333930;-8406949823963 -50 123333929;1807740596317 -51 12\
    3333839;9312360556343 -51 123333834;12007826224843 -51 123333833;-36071153849623 -51 12333\
    3807;102707164313 -50 123333802;-58878606423383 -51 123333801;346510066931 -49 123333798;1\
    7397594175397 -50 123333797;-15914239788143 -50 123333744;-1623605769057 -46 123333743;-26\
    990916787065 -51 123333742;204203585759 -51 123333740;-15295657183255 -49 123333738;-10221\
    021891249 -51 123333737;-5088282485327 -49 123333734;2828702597429 -51 123333733;-33987930\
    11763 -49 123333732;-480817038019 -49 123333731;-31669443605783 -51 123333648;-13040858258\
    471 -50 123333647;13754324711277 -51 123333646;726991269101 -45 123333644;26629174184311 -\
    51 123333642;-13001494530253 -51 123333641;-15610572863815 -51 123333638;11171139577447 -4\
    9 123333637;4812329747697 -49 123333636;-18750865789611 -51 123333635;810270389263 -46 123\
    333633;13072168196573 -51 123333632;-29032635834429 -51 123272494;2919259866295 -51 123272\
    492;-1066828890697 -51 123272490;8049568546315 -51 123272489;-4888245603481 -49 123272206;\
    -71536129507631 -51 123272204;7112931030663 -49 123272201"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 1343).take 349) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.rows).drop 319).take 349 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 319 349 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 1852).take 444) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rows).drop 316).take 444 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 316 444 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 793
    (certificateNumeral% "182519213275918484114827010397201263223868006847540629612761498819769\
    6979485561368615031961351627877207662443227051475859681821642190698436805061361592725287\
    4374254773239653432653398317592836735299382410846481982274702684709021418331104846973456\
    67164048686233514024993662296160082323204417413713067595093")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 1343).take 349)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 1852).take 444) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4312803206121 -49 123272196;30483503\
    423169 -51 123272195;-5407234707903 -49 123272193;-758376698519 -49 123272192;91507569625 \
    -48 117439888;8579784766635 -51 117439887;3388904908391 -50 117439885;-3297072887261 -51 1\
    17439884;-6935138510029 -50 117439852;34853289976047 -51 117439660;5597057285547 -51 11743\
    9659;772870818101 -50 117439658;-110278395639 -48 117439653;9751777511573 -50 117439597;-4\
    171791518945 -50 117439596;6925751752011 -51 117439595;4872093954141 -51 117439594;4033996\
    8433 -46 117439593;-1238365481945 -51 117439592;16584394553271 -51 117439589;-449889629144\
    5 -50 117439588;-7771787953087 -51 117439587;12709077009137 -51 117439535;9561019794103 -4\
    9 117439532;-21558065058745 -51 117439531;14884373996151 -51 117439530;-731593372759 -51 1\
    17439528;-6375587418059 -50 117439527;-7728530541589 -51 117439526;1302205514143 -49 11743\
    9525;-10968366433365 -50 117439523;-1147547432403 -51 117439522;-5208349439733 -50 1174395\
    21;15311376349195 -51 117439500;-2773783882791 -51 117439499;-1936645484783 -50 117439493;\
    4569537133619 -50 117439491;-12884703964751 -51 117439489;-76900441421 -48 117438864;-1029\
    820896575 -51 117438863;793405652373 -47 117438861;210861733871 -48 117438860;-95307151657\
    5 -48 117438828;4757693933221 -50 117438636;-5142664297409 -50 117438635;-4953905973 -48 1\
    17438634;-2943766560997 -51 117438629;8754750973263 -50 117438573;-35290480928225 -50 1174\
    38572;3490844850149 -51 117438571;-2616715081867 -50 117438570;-2010059864421 -51 11743856\
    9;-301734741811 -46 117438568;5145506829223 -50 117438565;-7556217495197 -51 117438564;-15\
    986902707645 -51 117438563;4741674800993 -49 117438511;32850673564253 -51 117438508;230336\
    8566651 -51 117438507;3046318661753 -50 117438506;21675469520709 -51 117438504;-7428530329\
    647 -51 117438503;-964003286543 -47 117438502;2990732142047 -50 117438501;6824793578989 -5\
    0 117438499;4913064542675 -51 117438498;10018044448545 -50 117438497;48007942789755 -51 11\
    7308912;39255360265611 -51 117308911;1716230898111 -49 117308816;-2686153203105 -51 117308\
    815;-2914230808333 -50 117308813;48821382363 -47 117308812;-16074584093423 -51 117308783;-\
    256525649301 -47 117308780;2254914660357 -49 117308751;26161121236635 -51 117308748;-98455\
    54598817 -50 117308747;98951559025 -49 117308746;9652194932151 -50 117308688;2092941963644\
    5 -50 117308687;2470255751263 -48 117308685;-5589872316059 -49 117308684;7645187717269 -5\
    0 117308683;-16315383277741 -51 117308682;2400232461703 -51 117308681;-5178496858701 -50 1\
    17308680;22552638052285 -51 117308623;2554620471179 -48 117308620;-9299963370019 -51 11730\
    8619;-3866177995651 -49 117308618;6306703472769 -49 117308616;15284418539553 -51 117308614\
    \x3b1961049994665 -50 117308591;50676394795211 -51 117308588;4578593836035 -49 117308587;2\
    765533778323 -50 117308586;5803813930375 -51 117308584;-1304849263465 -49 117308582;-14522\
    54696185 -50 117308581;39770573161145 -51 117308528;3102241977565 -51 117308527;4112639000\
    115 -49 117308525;5981054193319 -50 117308524;-108365623881 -49 117308523;2458333567129 -4\
    8 117308522;-8057997235275 -49 117308521;-571852587795 -47 117308520;13275934849053 -51 11\
    7308518;1455942763757 -49 117308517;44167216091 -49 117308516;-224433323803 -48 117308515;\
    2190290538419 -50 117308495;419808378185 -47 117308492;-44460499631 -46 117308491;-5434885\
    838589 -51 117308490;-8292450216119 -50 117308488;-10305407490403 -51 117308486;6674523103\
    857 -50 117308485;16744978480911 -51 117308483;828138012379 -50 117308482;1200806522357 -5\
    0 117308463;11998286895245 -50 117308460;-3910092412495 -51 117308459;7742745469981 -51 11\
    7308458;-155241033227 -48 117308456;-78295106293 -49 117308454;-7398302350403 -51 11730845\
    3;-1527651351589 -49 117308451;1416880425319 -51 117308450;-5208349439733 -50 117308449;24\
    52328640675 -50 117308431;-1135320119823 -49 117308428;-19797787450749 -51 117308427;-1644\
    9911610551 -51 117308426;-4145083910759 -49 117308424;-224297667925 -50 117308422;-8290143\
    095839 -51 117308421;22608036427955 -51 117308419;1246207337977 -51 117308418;-10371859150\
    091 -51 117308417;75671980986869 -51 117307888;44015989168611 -51 117307887;1893618700663 \
    -50 117307792;-18037920654343 -51 117307791;14565206467641 -51 117307789;7352019125417 -5\
    0 117307788;-5203379714095 -48 117307759;-347476930313 -48 117307756;-67137420201541 -50 1\
    17307727;44135705484209 -51 117307724;-19629847449029 -51 117307723;55752240182315 -51 117\
    307722;-17289540816635 -50 117307664;-42757412714197 -51 117307663;6361195029949 -51 11730\
    7661;-8774544271171 -48 117307660;-4291410063419 -50 117307659;-35899555507783 -50 1173076\
    58;-2774561872763 -47 117307657;-34506261845307 -51 117307656;5600554368289 -48 117307599;\
    5756890589471 -49 117307596;1208711404353 -50 117307595;-2988532338613 -51 117307594;-5610\
    303293325 -51 117307592;8531836806751 -51 117307590;-13668166258907 -50 117307567;57343003\
    573 -45 117307564;303844180869 -50 117307563;6258320840447 -51 117307562;2631021756089 -5\
    0 117307560;10329965018671 -51 117307558;-1697283418505 -51 117307557;-15853740385755 -50 \
    117307504;-53529459547807 -50 117307503;6546117525097 -49 117307501;-15367215689639 -51 11\
    7307500;10466743743933 -49 117307499;13383244921431 -50 117307498;-7880948435029 -51 11730\
    7497;-50718744129949 -51 117307496;40490882366439 -51 117307494;41009568591513 -51 1173074\
    93;5437036484019 -51 117307492;-7322696384277 -50 117307491;-43844406433977 -51 117307471;\
    90047299619 -50 117307468;-11357307161043 -51 117307467;1009655114419 -49 117307466;127031\
    51509237 -51 117307464;-19805864584685 -51 117307462;-844403341885 -48 117307461;-62040403\
    97865 -50 117307459;2366675961279 -50 117307458;7914828775 -39 117307439;36929426475557 -5\
    1 117307436;9256020498463 -51 117307435;13234705218553 -50 117307434;2437947548915 -50 117\
    307432;-10956261987417 -50 117307430;754159241309 -49 117307429;2853992887051 -50 11730742\
    7;305420572135 -46 117307426;10018044448545 -50 117307425;-16076161219223 -51 117306768;-1\
    7622365125155 -51 117306767;64260216394065 -51 117306765;4940302960735 -48 117306764;-1241\
    0179263119 -50 117306732;-557456966069 -50 117306543;-21359442362067 -51 117306540;1125722\
    462585 -50 117306539;4773828819055 -49 117306538;1180688824329 -50 117306533;1209758010394\
    3 -50 117306480;-13954115902305 -49 117306479;12736178977581 -49 117306477;35385187309333 \
    -51 117306476;27271045348173 -51 117306475;10670019541759 -51 117306474;-1627694671987 -4\
    8 117306473;-9078327920405 -51 117306472;-2746416218599 -48 117306469;7397310556283 -50 11\
    7306468;-2449798112459 -50 117306467;-5182402747597 -51 117306447;25505257087689 -51 11730\
    6444;-4233843115189 -50 117306443;10381352712845 -50 117306442;-14597423985045 -51 1173064\
    40;2445767345715 -51 117306438;-628292362603 -50 117306437;-1736584308961 -51 117306435;-5\
    89881063951 -47 117306434;-903620372237 -51 117306380;-9443768674205 -51 117306379;-346643\
    848079 -50 117306373;102897919883 -48 117306371;-21564257652071 -51 117306370;-52477586942\
    99 -51 117305744;-934086589095 -47 117305743;81604510025927 -51 117305741;17778981315399 -\
    50 117305740;-36263786458775 -51 117305708;-47604623334505 -51 117305519;-100743896374007 \
    -51 117305516;1516986054955 -51 117305515;-11226712605613 -51 117305514;71726131584073 -5\
    1 117305509;818043677501 -49 117305456;-32702618982853 -51 117305455;-9194234559891 -50 11\
    7305453;1559920368601 -50 117305452;11567027808089 -50 117305451;2980938267021 -47 1173054\
    50;1723307509425 -50 117305449;-10703271781663 -50 117305448;-66806806163305 -51 117305445\
    \x3b-39621619841627 -51 117305444;-21411283312329 -51 117305443;-49667351717305 -51 117305\
    423;14071623015849 -50 117305420;-307998176883 -47 117305419;5806185018707 -49 117305418;7\
    657123851601 -51 117305416;-6188667127519 -50 117305414;1151734611453 -49 117305413;-22416\
    139103535 -51 117305411;2157174046915 -50 117305410;38387518679089 -50 117304816;248494269\
    9347 -46 117304815;2628697778777 -49 117304720;-5042914960309 -49 117304719;-157578392918\
    1 -48 117304717;4078215005069 -51 117304716;-301964562939 -51 117304687;4882933315621 -50 \
    117304684;33858937210849 -51 117304495;-3347606392799 -51 117304492;14118936175415 -49 117\
    304491;-11895446667251 -51 117304490;-13531343490899 -51 117304485;13671305055235 -51 1173\
    04432;34655765645673 -50 117304431;-27712311250725 -51 117304429;-40649013088881 -51 11730\
    4428;44000481457065 -51 117304427;-13441247524185 -51 117304426;-18492821254685 -51 117304\
    425;-1014873807333 -50 117304424;7915075431191 -51 117304421;21710353396749 -51 117304420;\
    21065147997399 -51 117304419;24645344131183 -51 117304367;3094729191755 -50 117304364;8348\
    009276231 -51 117304363;-5101307238121 -51 117304362;14709449526637 -51 117304360;74153501\
    16417 -51 117304358;-16729713994495 -51 117304357;37507871481955 -51 117304355;15284418539\
    553 -51 117304353;7838843189601 -50 117304335;-20861841263271 -51 117304332;-682229959685\
    5 -50 117304331;-827833162361 -47 117304325;183786853097 -50 117304323;4131345641213 -50 1\
    17304321;2354907730138318831903 -77 117303792;1054396584655965363185 -74 117303791;1532334\
    062671542047077 -77 117303696;-2712767034794878285359 -76 117303695;1586317486623 -48 1173\
    03693;6508572189933 -50 117303692;22915426434339005785987 -77 117303663;641440697517 -49 1\
    17303660;64073364285089 -52 117303659;8831894901343219450973 -77 117303471;648413590718289\
    3169549 -77 117303468;-8814396336335798457725 -77 117303467;-170687463455947319591 -71 117\
    303466;757292638936545596225 -73 117303461;13609195450171556665005 -76 117303408;-47100632\
    16723066004475 -77 117303407;412959545904134417265 -74 117303405;-3353587642062838258537 -\
    77 117303404;17718005522857046295939 -76 117303403;4024235514902428951967 -77 117303402;-4\
    96785055797010833027 -75 117303401;-7279586226547151586735 -77 117303400;30367190907200794\
    38551 -74 117303397;2445663947604728479209 -77 117303396;1050362851922439763775 -77 117303\
    395;23194595846996057540285 -76 117303343;21432687734601 -50 117303340;50787271392457 -51 \
    117303339;-565940962542577015783 -77 117303338;17013047720432307048829 -77 117303336;13082\
    622699557 -51 117303334;-4313260480856131329715 -77 117303333;18619495601653134099453 -77 \
    117303331;115527733412619 -52 117303329;29183952655751 -51 117243280;-5118467757283 -50 11\
    7243279;5714973420185 -48 117243277;19116197192769 -50 117243276;-6749120758447 -51 117243\
    244;66469549469335 -50 117243212;433790557661 -49 117243211;18711535115675 -51 117243210;-\
    6724374451613 -50 117243149;47444305462567 -51 117243148;-16928808789641 -51 117243147;501\
    3288674469 -50 117243146;23146135195029 -51 117243145;5116392144839 -49 117243144;25806717\
    088113 -51 117243052;-729009567049 -47 117243051;-28017107476175 -51 117243050;-1119078637\
    8435 -51 117243048;-1011141113629 -50 117243045;5937533973561 -49 117242989;4084325167968\
    9 -51 117242988;-5663251221745 -51 117242987;-33192998997543 -51 117242986;-5794100888533 \
    -51 117242985;-605216703133 -47 117242984;-10760623498243 -51 117242981;4587230723627 -50 \
    117242980;5976321362663 -51 117242979;6793402324319 -51 117242927;-2439514369199 -50 11724\
    2924;2417641701505 -49 117242923;-18757597910903 -51 117242922;5054103547679 -50 117242920\
    \x3b741921800739 -51 117242917;32571105941285 -51 117242915;1282213928861 -50 117242914;82\
    8138012379 -50 117242913;28777712639571 -51 117242892;-297023628187 -50 117242891;54174113\
    60125 -51 117242890;9292352091191 -51 117242888;-4416852126273 -51 117242885;1346896216071\
    7 -51 117242883;3759052152637 -51 117242881;40917700742329 -51 117242256;3425259257845 -5\
    1 117242255;55733215351801 -51 117242253;2560368362109 -46 117242252;-3669379126115 -50 11\
    7242220;59350716346619 -50 117242188;21806823698153 -51 117242187;-85330504718331 -51 1172\
    42186;2658836467803 -49 117242125;26627758783931 -51 117242124;33409489940755 -51 11724212\
    3;-206778570588873 -51 117242122;-76451627325659 -51 117242121;-40508447289755 -50 1172421\
    20;-7613324382271 -47 117242028;-895371063867 -49 117242027;-37760942764325 -51 117242026;\
    -2115736248793 -48 117242024;311620785623 -49 117242021;-46101061002635 -50 117241965;-186\
    490274791671 -51 117241964;980464217967 -48 117241963;-23036405290695 -50 117241962;160211\
    8408645 -50 117241961;-8329032572243 -50 117241960;30718554933067 -51 117241957;8120783737\
    01 -47 117241956;1341509939091 -51 117241955;25581052507785 -50 117241903;9369032390667 -5\
    1 117241900;-5138951509391 -51 117241899;-24120686486459 -51 117241898;-13186119697969 -5\
    0 117241896;-4860027026969 -50 117241893;-10174841089803 -50 117241891;4860393765645 -51 1\
    17241890;2366675961279 -50 117241889;84390965654535 -51 117239280;140669782777181 -51 1172\
    39279;-22694572390563 -50 117239184;-13790474859019 -50 117239183;30986030482895 -50 11723\
    9181;38499457805807 -51 117239180;481483939933 -51 117239151;-7747447595631 -50 117239148;\
    177907166116575 -51 117239119;17370162755295 -50 117239116;8052494838403 -49 117239115;598\
    087165113 -48 117239114;8595381126613 -50 117239056;11283281554891 -51 117239055;-65811194\
    413443 -51 117239053;13909989594665 -51 117239052;13490366434671 -50 117239051;19634320811\
    947 -51 117239050;3877610720617 -49 117239049;-4311398046499 -51 117239048;-2852053177096\
    3 -49 117238959;-118436866058241 -51 117238956;14565497022401 -50 117238955;-657737546106\
    3 -49 117238954;-91390938826343 -51 117238952;-11565772078341 -51 117238949;-1057667637196\
    9 -50 117238896;20656296868327 -51 117238895;-132293227690095 -51 117238893;-1193493456654\
    55 -51 117238892;-15491023895401 -51 117238891;-29944088356619 -50 117238890;653830372289\
    5 -50 117238889;-478034520235 -45 117238888;564782240035 -49 117238885;8526185511903 -49 1\
    17238884;26522545489883 -51 117238883;37981895404369 -51 117238831;-14442012562833 -51 117\
    238828;1312808281917 -50 117238827;14699711695285 -51 117238826;1754941639149 -48 11723882\
    4;-2521586737097 -51 117238821;5272236640959 -50 117238819;-589881063951 -47 117238817;669\
    16674875473 -51 117238799;-44248794696641 -51 117238796;-6154235567341 -50 117238795;25745\
    166183269 -51 117238794;9736134739785 -51 117238792;2511293316617 -51 117238789;8885546354\
    147 -50 117238787;-12852971033795 -51 117238785;-6627129907437168307063 -76 117238256;1384\
    7079430202510772693 -77 117238255;-9843271853427729288613 -77 117238160;-64874153869003625\
    6675 -77 117238159;66169443575859 -51 117238157;53092669159367 -51 117238156;-435877965203\
    7912294519 -77 117238127;-29941586980099 -51 117238124;-2307684239565 -49 117238123;-31131\
    940466135012440357 -77 117238095;-11834805995028438491691 -77 117238092;922265760626205976\
    265 -75 117238091;-11835928700489472458965 -77 117238090;-2110189701557851202789 -74 11723\
    8032;-1791610665080586757393 -75 117238031;-376298849203515325919 -74 117238029;-120343097\
    750196483847 -73 117238028;4463334357048365067277 -77 117238027;-33843910974876490509171 -\
    77 117238026;-8092435100092185646377 -77 117238025;-1186623127646418652411 -76 117238024;-\
    28640799800162079970407 -76 117237935;-45434373841820684451693 -77 117237932;-402939596680\
    05181409 -71 117237931;-6788909026099579431935 -76 117237930;-1700701969776926486601 -77 1\
    17237928;12175035708162657690749 -77 117237925;-22040322143613037848775 -77 117237872;-121\
    2648916061737101633 -77 117237871;-743186685198122742929 -74 117237869;-813230260606579743\
    2861 -77 117237868;1049734486677745993777 -77 117237867;-17066792101882307442697 -76 11723\
    7866;-767509000538996076579 -74 117237865;-1165306354718474415315 -73 117237864"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 1692).take 364) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.rows).drop 156).take 364 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 156 364 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 2296).take 483) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rows).drop 248).take 483 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 248 483 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 847
    (certificateNumeral% "119846208990815941184891568565176959321324697850832033339401332290976\
    5167783139007986309055351657649816967689431905583955478308318768597236472003356798190219\
    1065483165639104732093391721738253438720237253326761943421480942489974757260914202427176\
    0549672119604384163586704985884104610502352976914999250873832789")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 1692).take 364)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 2296).take 483) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2854071388943188160383 -77 117237861;\
    2132094535701785513031 -76 117237860;-279405992090193937939 -75 117237859;-158781958612716\
    65209233 -77 117237807;15918443884619 -51 117237804;5662382844165 -49 117237803;4494800914\
    258719799977 -77 117237802;-23770722072284082931 -77 117237800;-4422429626829259088981 -7\
    7 117237797;-2519632009499936037595 -77 117237795;-5754354193 -51 117237793;-3143943214865\
    9 -50 117237136;9184072793179 -51 117237135;7615928296357 -51 117237133;61151616398077 -5\
    1 117237132;97931062859 -48 117237100;-131728307378999 -51 117236908;5568983474683 -51 117\
    236907;-753468528301 -50 117236906;-13926837794771 -51 117236901;-197683259495123 -51 1172\
    36845;-127111293281659 -51 117236844;-7314649158227 -49 117236843;-83525713667911 -51 1172\
    36842;4215554758487 -49 117236841;-2214242804077 -48 117236840;9607743463009 -51 117236837\
    \x3b-7635692312561 -51 117236836;-24776966625855 -51 117236835;-7485028375785 -50 11723674\
    8;-5650059578351 -51 117236747;2540969352893 -48 117236741;221891324297 -50 117236739;1048\
    775375099 -52 116915632;-20969295399 -44 116915629;5277353176267 -49 116915600;54099319994\
    163 -51 116915599;-11010639661653 -50 116915597;56320793437 -50 116915596;1582767968057 -5\
    0 116915565;-1091188663169 -49 116915564;-1945112524193 -50 116915533;7754852049435 -51 11\
    6915532;10607807072131 -51 116915531;33471968075239 -51 116915530;-6272263674315 -50 11691\
    5469;-24458209039163 -51 116915468;7014764463615 -50 116915467;-16336330658225 -51 1169154\
    66;32588784541123 -51 116915464;3184579657509 -49 116915408;-7561327187469 -50 116915407;7\
    64785227129 -49 116915405;2558705359985 -48 116915404;-12753686309743 -51 116915403;-19933\
    12954031 -49 116915402;-12083300701835 -51 116915400;61667541863095 -52 116915399;17434569\
    217647 -51 116915373;-16185952233901 -50 116915372;424249838885 -49 116915371;105776385262\
    9 -51 116915370;4790155756109 -51 116915368;-14628998844011 -51 116915366;114359651908345 \
    -52 116915365;11609938482811 -51 116915341;-8487290063419 -51 116915340;102346450519 -49 1\
    16915339;-3353919913295 -50 116915338;-15981049802921 -51 116915336;-3448701237015 -50 116\
    915334;-20611232319403 -51 116915333;86972188516139 -52 116915332;-1923357280723 -48 11691\
    5309;-31436665027277 -51 116915308;-122480735365 -50 116915307;13615825036655 -51 11691530\
    6;-14953928375617 -51 116915304;6062393115713 -50 116915302;-7962496129711 -49 116915301;-\
    5712966378949 -49 116915300;125723305464867 -52 116915299;4261654446043 -48 116915248;3890\
    5628697783 -51 116915247;-3546002314617 -51 116915245;-4255825298463 -49 116915244;-275082\
    8510023 -49 116915243;6548500571297 -50 116915242;12332942779035 -51 116915240;-2685985568\
    8171 -51 116915239;-11596651255135 -51 116915238;-12852320561109 -50 116915237;11935530169\
    39 -50 116915236;-138947251981 -46 116915235;24610664621455 -51 116915234;18329973558257 -\
    51 116915233;-6355832255959 -51 116915213;-23775989242253 -51 116915212;13373117639165 -5\
    1 116915211;-4532001667891 -50 116915210;-1390189245663 -50 116915208;6428362233017 -51 11\
    6915206;-40817091723 -49 116915205;1495540661969 -51 116915204;6230025084313 -50 116915203\
    \x3b21778258836993 -51 116915201;38895649239179 -51 116915200;77162180292245 -52 116914608\
    \x3b-7723240593723 -51 116914605;161538844405 -45 116914576;10198295311385 -49 116914575;4\
    50073478889 -45 116914573;-4571182557061 -51 116914572;-8200929463981 -51 116914541;-38143\
    45868185 -51 116914540;1085827239709 -49 116914509;20699066184015 -51 116914508;1074608957\
    097 -49 116914507;107813220442269 -52 116914506;4236314648695 -49 116914445;2948943148337\
    7 -50 116914444;-733882918853 -51 116914443;35724257395525 -50 116914442;132543570834455 -\
    51 116914440;1845659207983 -48 116914384;-6235714699335 -51 116914383;-300337139615 -46 11\
    6914381;1925751613041 -49 116914380;-1134970568111 -49 116914379;15238927021477 -51 116914\
    378;-6660733044201 -51 116914376;113918280168583 -52 116914375;24911759363205 -51 11691434\
    9;3888822619949 -48 116914348;-4335430541625 -51 116914347;34042014242187 -51 116914346;56\
    442601632549 -51 116914344;12755832710859 -50 116914342;20398356294269 -50 116914341;-2662\
    9650767815 -50 116914317;-6220327229685 -51 116914316;4748415204591 -51 116914315;-2971644\
    6186163 -51 116914314;8432203442703 -51 116914312;-703256076043 -47 116914310;-10182119255\
    891 -51 116914309;33482231717049 -50 116914308;-17783699085833 -51 116914285;-253807018413\
    85 -51 116914284;19815721931 -48 116914283;-980687744833 -48 116914282;-16130116621651 -5\
    1 116914280;-17829364527729 -50 116914278;-1634261554591 -47 116914277;23959911822627 -50 \
    116914276;154760995590991 -52 116914275;-10710650712379 -51 116914224;-7284301059997 -50 1\
    16914223;-3900383977541 -50 116914221;-16578755300997 -50 116914220;1115420853981 -49 1169\
    14219;13294467251909 -51 116914218;12013770436997 -51 116914216;-5512027767335 -51 1169142\
    15;-35402425425843 -51 116914214;-3611356960505 -48 116914213;9010638371033 -51 116914212;\
    -3333398219947 -50 116914211;25524067467621 -50 116914210;-2674503123121 -51 116914209;722\
    8116984541 -48 116911632;201963052727611 -51 116911600;100294533982711 -51 116911599;-2439\
    215260845 -50 116911536;1103609838789 -49 116911535;1781558594087 -50 116911533;-790310732\
    483 -48 116911504;-3084930782147 -50 116911503;245566248209 -46 116911501;179891279319 -5\
    0 116911500;-6622297680991 -51 116911472;-3332821363799 -51 116911471;-2163701788727 -51 1\
    16911469;-3878360492663 -51 116911468;13700478448239 -50 116911440;1873650556047 -51 11691\
    1439;-2961160495431 -49 116911437;-4089930811169 -51 116911436;7039736218131 -51 116911435\
    \x3b-5405067339017 -50 116911434;20191016663571 -50 116911376;60131504139 -42 116911375;-7\
    83771880151 -48 116911373;-2079800165437 -48 116911372;-17814767764019 -51 116911371;24469\
    13497199 -49 116911370;-4779807664247 -50 116911368;-23811979683361 -51 116911344;67408620\
    0203 -48 116911343;-32014538812113 -51 116911341;-8579767481949 -51 116911340;983823475161\
    9 -51 116911339;1390374855963 -49 116911338;-12097600412143 -51 116911336;-13978950001423 \
    -50 116911312;-491432301039 -48 116911311;375446098911 -49 116911309;-2593733190729 -51 11\
    6911308;6125589876567 -51 116911307;-9135716222315 -51 116911306;-3246378653603 -50 116911\
    304;924273346517 -48 116911303;-8516915936215 -48 116911280;-58394556764357 -50 116911279;\
    23183915121695 -50 116911277;-1768317271075 -49 116911276;-6043234160117 -49 116911275;-13\
    526356684559 -50 116911274;-19948077493969 -50 116911272;-12677148045173 -51 116911271;833\
    0925006369 -51 116911270;29832019475625 -51 116911269;-13802813501 -45 116911248;358447945\
    73797 -50 116911247;-982272617585 -48 116911245;6121707885491 -51 116911244;-139237500710\
    7 -48 116911243;-6906788530615 -51 116911242;1520505061417 -50 116911240;-4077820384017 -4\
    9 116911239;-22051210217941 -51 116911238;-85863998676187 -51 116911237;17467425881939 -5\
    1 116911236;16761298308839 -51 116911216;19259166932645 -51 116911215;-1429245286837 -47 1\
    16911213;6601435757473 -50 116911212;-16578665649073 -50 116911211;13426086303079 -50 1169\
    11210;42938771521099 -51 116911208;20792075668409 -51 116911207;20526277141313 -51 1169112\
    06;-3050125395335 -50 116911205;5032239424677 -50 116911204;11369526689659 -51 116911203;7\
    516203373121 -51 116911152;8229269756569 -49 116911151;-3343508015437 -50 116911149;-12361\
    928905189 -50 116911148;-2755440076541 -51 116911147;-15530795361065 -50 116911146;-166155\
    69851473 -51 116911144;-7311908076517 -51 116911143;9514987913127 -51 116911142;-172735959\
    86827 -51 116911141;-569063173913 -48 116911140;215727012261 -47 116911139;-3386370754769 \
    -50 116911137;43409152277 -50 116911120;-11559569717425 -50 116911119;-10456047798155 -50 \
    116911117;-34982460046011 -51 116911116;-2282170250431 -51 116911115;-2137262666387 -50 11\
    6911114;-10163590269771 -51 116911112;-547075881037 -47 116911111;9660737151567 -51 116911\
    110;17341700824685 -51 116911109;45416868727553 -51 116911108;-6089746928343 -50 116911107\
    \x3b-17246756506265 -51 116911105;4701192048171 -50 116911104;85561441334935 -50 116910608\
    \x3b14471734684811 -48 116910576;69093503239743 -51 116910575;46152923191393 -51 116910512\
    \x3b-1926416798399 -49 116910511;-23838157054823 -51 116910509;100614478323133 -51 1169104\
    80;1338806942277 -46 116910479;26070791881567 -51 116910477;5733217368469 -51 116910476;97\
    845420171401 -51 116910448;1429812015233 -48 116910447;-384930758639 -48 116910445;-237579\
    505715 -47 116910444;98263064488373 -50 116910416;72133537440737 -50 116910415;27885279426\
    515 -50 116910413;24265787560095 -50 116910412;28030637409047 -49 116910411;942255258715 -\
    46 116910410;204466219649805 -51 116910352;74914931417595 -50 116910351;2881425740627 -50 \
    116910349;89817734544627 -51 116910348;125202728518203 -51 116910347;201845980935167 -51 1\
    16910346;138111567137769 -51 116910344;67548999186331 -51 116910320;37719157187769 -51 116\
    910319;17791824987525 -50 116910317;74933725275 -42 116910316;51142643761575 -51 116910315\
    \x3b55951037972711 -51 116910314;4570739184857 -49 116910312;23314862405761 -51 116910288;\
    12594184316687 -50 116910287;-23028319099453 -51 116910285;5009315394503 -50 116910284;-21\
    60636704427 -51 116910283;-16127563370667 -49 116910282;10957318523821 -48 116910280;15052\
    084517273 -49 116910279;-54773961072705 -51 116910256;-131006213788785 -51 116910255;57020\
    823703335 -51 116910253;59501054256607 -50 116910252;93981237948999 -51 116910251;-2657461\
    1393889 -49 116910250;-86694119314079 -51 116910248;-16753399731141 -51 116910247;18434006\
    380827 -49 116910246;57649828874401 -50 116910245;-29906975949963 -51 116910224;-698403097\
    39289 -51 116910223;-1859506987125 -46 116910221;41524029289481 -50 116910220;813913871574\
    73 -51 116910219;-18822214176071 -49 116910218;-28233325153153 -49 116910216;-171415174534\
    95 -49 116910215;-89507857159749 -51 116910214;-62758660520167 -51 116910213;285299950638\
    3 -48 116910212;27167952096401 -51 116910192;9286977902913 -49 116910191;-2652046881311 -4\
    9 116910189;47735373628577 -51 116910188;-5587742349799 -50 116910187;111290795342343 -51 \
    116910186;133144921025051 -51 116910184;-67143227919907 -51 116910183;28109254104529 -51 1\
    16910182;8915552371317 -50 116910181;32778971108769 -50 116910180;59307721377779 -51 11691\
    0179;20329254533115 -51 116910128;8761269987579 -50 116910127;3203353462249 -50 116910125;\
    21651527481579 -51 116910124;-6781844404699 -50 116910123;17197761838751 -49 116910122;690\
    40707163833 -51 116910120;-1205650851449 -50 116910119;15485040815957 -51 116910118;-50012\
    924209811 -51 116910117;-2565660201633 -48 116910116;2880599483825 -48 116910115;-88392988\
    69587 -50 116910113;82755206138039 -51 116909488;57987431264335 -51 116909485;159328329136\
    347 -51 116909456;37040173290357 -50 116909455;9863485092171 -47 116909453;10235842966142\
    9 -51 116909452;-21238741359267 -51 116909421;68130956979 -50 116909420;19270892428565 -5\
    0 116909389;-4789139624035 -48 116909388;-4046012155293 -51 116909387;84619220951295 -52 1\
    16909386;22481231698909 -50 116909325;5293777699939 -49 116909324;-6014731152113 -51 11690\
    9323;11234024601285 -51 116909322;67060307200591 -52 116909320;-21910802285329 -50 1169092\
    64;21951570360209 -51 116909263;-19268666025557 -50 116909261;118680104505 -49 116909260;-\
    9053949973727 -51 116909259;-72364711381 -48 116909258;3698397119653 -49 116909256;3540726\
    2330291 -51 116909255;101053492971583 -51 116909229;17647166949043 -48 116909228;504614661\
    2707 -49 116909227;11042804245745 -50 116909226;-4814562050741 -51 116909224;288960085143\
    1 -50 116909222;3477201244511 -48 116909221;66561800583601 -50 116909197;43080741197911 -5\
    0 116909196;-4647265247079 -50 116909195;-257986297453 -50 116909194;6451702699579 -48 116\
    909192;68704874484883 -51 116909190;-18691117108965 -51 116909189;104070589231951 -52 1169\
    09188;21587480598181 -48 116909165;185655988015439 -51 116909164;2179368150373 -50 1169091\
    63;80500693337 -45 116909162;35263562144289 -51 116909160;8374832817435 -49 116909158;-208\
    26514025417 -51 116909157;18614896306005 -50 116909156;16818493733963 -50 116909155;-18632\
    599060099 -51 116909069;-1292857790667 -46 116909068;-6188515238335 -51 116909067;-7306542\
    23645 -49 116909066;-5994183390805 -51 116909064;3544144147689 -50 116909062;569741378151\
    1 -51 116909061;7634366232323 -51 116909060;14319926281755 -50 116909059;16215046774489 -5\
    0 116909056;378385932419877 -51 116908464;104684016485009 -51 116908461;200270073269749 -5\
    1 116908432;294948139753141 -51 116908431;-3891318652645 -50 116908429;64101600328869 -51 \
    116908428;-148112824759 -50 116908397;-970672062423 -47 116908396;48834801593357 -49 11690\
    8365;141526022409175 -50 116908364;2530698853855 -51 116908363;344035685245565 -51 1169083\
    62;4752482864797 -46 116908301;53670165399791 -50 116908300;-7647953342389 -50 116908299;1\
    03730577749687 -51 116908298;342762493265837 -52 116908296;155074943487979 -51 116908240;6\
    6759409780833 -51 116908239;-3615904820407 -48 116908237;2166473053971 -49 116908236;-1717\
    839200667 -51 116908235;30311544071837 -50 116908234;30845538566875 -50 116908232;17242315\
    4579253 -51 116908231;143019131492055 -50 116908205;-51337131578887 -50 116908204;25538275\
    492575 -51 116908203;64301657693881 -49 116908202;224603086941809 -51 116908200;3400110898\
    3729 -49 116908198;129951811106211 -51 116908197;188979960700927 -51 116908173;27949563150\
    5171 -51 116908172;18627926322631 -51 116908171;567587624245603 -51 116908170;721355224556\
    99 -51 116908168;32804191315745 -49 116908166;134072455114771 -51 116908165;24568556021514\
    7 -50 116908164;86032610080467 -49 116908141;250981593841905 -51 116908140;-1592053919895\
    3 -50 116908139;259711568632549 -51 116908138;310846134878477 -51 116908136;13581774392470\
    5 -51 116908134;196449289815615 -51 116908133;39900548591703 -48 116908132;46360404165693\
    9 -52 116908131;9509743453663 -50 116784656;-981566755439 -47 116784624;1842390145819 -51 \
    116784623;4463200898253 -50 116784560;6310543871237 -49 116784559;-20969295399 -44 1167845\
    57;19268144216545 -51 116784528;14591321679957 -51 116784527;-11010639661653 -50 116784525\
    \x3b56320793437 -50 116784524;-6931536942085 -51 116784496;185006673051 -45 116784495;1582\
    767968057 -50 116784493;-1091188663169 -49 116784492;-1789019556155 -48 116784464;27876382\
    08187 -50 116784463;-26615411235881 -51 116784461;-15469947558407 -51 116784460;1883521701\
    1009 -51 116784459;-8983971733071 -51 116784458;7942690225873 -51 116784400;-1490760558756\
    7 -50 116784399;-5193263576525 -49 116784397;1950728196979 -49 116784396;12604311302127 -5\
    0 116784395;-3483294180829 -50 116784394;-13791152767555 -51 116784392;1725539287287 -51 1\
    16784336;181418888215 -48 116784335;764785227129 -49 116784333;2558705359985 -48 116784332\
    \x3b-12753686309743 -51 116784331;5171934413605 -50 116784330;602865937669 -48 116784328;-\
    4926616684725 -50 116784304;-17265238825649 -51 116784303;-1621380084943 -49 116784301;-21\
    228843894547 -50 116784300;27370138748441 -51 116784299;-17590971933847 -51 116784298;-941\
    496051507 -48 116784296;-1832827183211 -49 116784294;14901460721005 -50 116784293;82622038\
    95427 -50 116784272"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 2056).take 321) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.rows).drop 8).take 321 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 8 321 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 2779).take 391) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rows).drop 219).take 391 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 219
    391 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 712
    (certificateNumeral% "761298883833007743628530532118916896704252400584902202521272248606876\
    0909316591942681748554163387186250913956189156144899211536816525693982446926641840431867\
    1490317797613253054022395198464984063336680215120897575270961748291255246693539781301453\
    8922666")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 2056).take 321)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 2779).take 391) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4747556613807 -51 116784271;13409502\
    575845 -51 116784269;16924790665127 -51 116784268;-1456953838633 -50 116784267;22063411397\
    203 -51 116784266;-11181803509185 -51 116784264;-6640795267381 -51 116784262;-599427186239\
    5 -49 116784261;10776335904559 -51 116784260;-4674047335579 -49 116784240;3410308143255 -5\
    0 116784239;4014243210111 -49 116784237;-39209954560371 -51 116784236;1651160218299 -50 11\
    6784235;-4659921726191 -51 116784234;-219130213601 -48 116784232;21932479142507 -51 116784\
    230;-3534610477911 -48 116784229;8920646154069 -50 116784228;5669537896635 -49 116784227;-\
    36524854677027 -51 116784208;-229140270921 -47 116784207;11778633140297 -50 116784205;1287\
    253361467 -47 116784204;13623283593607 -51 116784203;9952865567751 -50 116784202;514497607\
    255 -45 116784200;-9681303686667 -51 116784198;-3576845248893 -50 116784197;-456977228383\
    7 -50 116784196;-9726216030113 -51 116784195;4379099415585 -51 116784194;42888286443 -48 1\
    16784176;5815219091657 -50 116784175;-3546002314617 -51 116784173;-4255825298463 -49 11678\
    4172;-2750828510023 -49 116784171;-27452825443581 -51 116784170;50180439263171 -51 1167841\
    68;-11596651255135 -51 116784166;3162188263279 -48 116784165;16573683857195 -51 116784164;\
    -7750359249637 -50 116784163;-401216129579 -50 116784162;18329973558257 -51 116784161;-205\
    8509710061 -51 116784144;-2302807227501 -51 116784143;369726088467 -51 116784141;761855864\
    4525 -50 116784140;4982604452913 -51 116784139;23415464100061 -51 116784138;-167179884182\
    7 -50 116784136;-10664629940687 -51 116784134;26601021204245 -51 116784133;-1239857842205\
    3 -51 116784132;-1675038837815 -50 116784131;-5757628060089 -50 116784130;-1152516566193 -\
    51 116784129;-6389005129821 -50 116784128;8786210161447 -51 116783632;7788060213653 -50 11\
    6783600;362388296307 -51 116783599;23566336945097 -51 116783536;12656497194599 -49 1167835\
    35;-7723240593723 -51 116783533;12097262946819 -51 116783504;8320271930943 -51 116783503;4\
    50073478889 -45 116783501;-4571182557061 -51 116783500;-1263343292237 -50 116783472;-14662\
    082203879 -51 116783471;-8200929463981 -51 116783469;-3814345868185 -51 116783468;61018603\
    26179 -51 116783440;18774493898553 -51 116783439;1237290377339 -51 116783437;-785582637390\
    5 -50 116783436;6777469477591 -50 116783435;8798600609585 -50 116783434;8482129222463 -51 \
    116783376;49455109204349 -51 116783375;-38200978571753 -51 116783373;25627688676163 -51 11\
    6783372;1825125047489 -51 116783371;71478823836527 -51 116783370;24420984412531 -50 116783\
    368;9345068200865 -50 116783312;-273625312977 -51 116783311;-300337139615 -46 116783309;19\
    25751613041 -49 116783308;-1134970568111 -49 116783307;27832236823771 -51 116783306;105488\
    2768875 -47 116783304;-894939856581 -48 116783280;33791342980695 -51 116783279;34135186486\
    5 -48 116783277;7786519404747 -51 116783276;-1260357510041 -50 116783275;50355423256721 -5\
    1 116783274;-2415814663767 -48 116783272;12903441965703 -51 116783270;-8338740026035 -50 1\
    16783269;-2603793161845 -48 116783248;-19779242637311 -51 116783247;-19124753049925 -49 11\
    6783245;-5206341568565 -50 116783244;7073115623793 -51 116783243;-16001510460749 -50 11678\
    3242;-2777114750631 -51 116783240;-3740631486769 -50 116783238;-25217737788699 -51 1167832\
    37;54057972797065 -51 116783236;-1485011748771 -51 116783216;174072013753 -48 116783215;-1\
    2727757735785 -50 116783213;-22839181590941 -49 116783212;1404904671699 -50 116783211;8371\
    508881139 -51 116783210;-16974990472309 -49 116783208;6553444249503 -51 116783206;-8589384\
    968961 -50 116783205;16486872541233 -51 116783204;48354163373557 -51 116783203;-3316678013\
    6579 -51 116783184;7169510099731 -50 116783183;11505929097465 -50 116783181;2332743241264\
    7 -51 116783180;211548911535 -51 116783179;923568856747 -46 116783178;2875639377735 -47 11\
    6783176;6217681067983 -51 116783174;-6577483983259 -51 116783173;56170601616517 -51 116783\
    172;4094894660677 -50 116783171;-8861693486353 -51 116783170;-4301222086203 -50 116783152;\
    -2610241410923 -51 116783151;-3900383977541 -50 116783149;-16578755300997 -50 116783148;11\
    15420853981 -49 116783147;-10103768149425 -49 116783146;9453301565975 -51 116783144;-35402\
    425425843 -51 116783142;-15014857869725 -50 116783141;-7801442516909 -49 116783140;1262790\
    3919461 -51 116783139;14150939307947 -49 116783138;-2674503123121 -51 116783137;2654415944\
    963 -51 116782608;-1059163303217 -50 116782576;6642222575551 -50 116782575;-4683346681699\
    3 -51 116782512;-3647687727001 -50 116782511;7228116984541 -48 116782509;28276834708827 -5\
    1 116782480;-21992474501903 -51 116782479;201963052727611 -51 116782477;100294533982711 -5\
    1 116782476;15666081650187 -51 116782448;300458853049 -49 116782447;-6622297680991 -51 116\
    782445;-3332821363799 -51 116782444;-5183203095659 -49 116782416;12537535318639 -50 116782\
    415;15187718084849 -51 116782413;17432040615217 -51 116782412;-2430202477549 -51 116782411\
    \x3b-8825128928749 -50 116782410;-18462344097073 -50 116782352;-3164258185727 -51 11678235\
    1;51799254311487 -51 116782349;25633808573939 -51 116782348;-508879752751 -49 116782347;83\
    92982960545 -51 116782346;-5797729538203 -51 116782344;-6091734310641 -49 116782288;142096\
    93467065 -51 116782287;-23811979683361 -51 116782285;674086200203 -48 116782284;9838234751\
    619 -51 116782283;461010844011 -47 116782282;12843101615147 -51 116782280;9698347704643 -5\
    0 116782256;3837405732925 -48 116782255;-46493683516943 -51 116782253;-48271304277415 -50 \
    116782252;-14454959767699 -51 116782251;3412982295825 -50 116782250;-17269049068127 -50 11\
    6782248;-1449182814997 -48 116782246;45232002347363 -51 116782245;-20829677272431 -51 1167\
    82224;-15227511836863 -51 116782223;-15539950369351 -51 116782221;15643319537625 -50 11678\
    2220;1371269467391 -51 116782219;-806918265081 -49 116782218;5918788863251 -51 116782216;2\
    615292645413 -51 116782214;-9612446097011 -50 116782213;25051620285521 -51 116782212;-7526\
    731471835 -50 116782192;134861599107 -48 116782191;-3018060802521 -50 116782189;1173173175\
    3877 -50 116782188;-46300412104377 -51 116782187;11772249328839 -51 116782186;236565858474\
    47 -51 116782184;-1063299531915 -47 116782182;-14184569810969 -50 116782181;-153738273532\
    3 -50 116782180;11993340293277 -51 116782179;2021053432703 -50 116782160;138756877457 -50 \
    116782159;4796074251223 -51 116782157;57447572332589 -51 116782156;-1555317333833 -50 1167\
    82155;-7078092382411 -50 116782154;18297191739655 -51 116782152;-4304793914951 -50 1167821\
    50;-56238729672635 -51 116782149;-8887231797457 -51 116782148;5794908546457 -48 116782147;\
    -9130356035185 -50 116782146;-305801194897 -45 116782096;-18103249083001 -51 116782095;-24\
    58836325805 -50 116782093;-10947155175637 -50 116782092;-203571302479 -46 116782091;-71050\
    15700081 -51 116782090;1663455524321 -50 116782088;6752461360369 -51 116782086;-2376354754\
    5283 -51 116782085;2462461895381 -48 116782084;13284976859179 -50 116782083;1651872605747 \
    -50 116782082;2556219976277 -51 116782080;-1782414698285 -49 116781584;349868042121 -49 11\
    6781552;9593564508401 -51 116781551;91806890694797 -50 116781488;13752720027079 -48 116781\
    487;85561441334935 -50 116781485;2205105431125 -46 116781456;25340239204201 -50 116781455;\
    14471734684811 -48 116781453;69093503239743 -51 116781452;1084239838563 -48 116781424;2671\
    086758429 -51 116781423;97845420171401 -51 116781421;1429812015233 -48 116781420;116253779\
    530739 -51 116781392;-227854241493 -47 116781391;6660144861987 -47 116781389;6809630946641\
    1 -50 116781388;113962717866003 -51 116781387;24199531167119 -50 116781386;43500482945843 \
    -51 116781328;39561788548597 -51 116781327;178702079323493 -51 116781325;12550911597397 -4\
    8 116781324;63467046362147 -50 116781323;92968279677451 -51 116781322;14525492836591 -49 1\
    16781320;51258763485173 -51 116781264;1405385153529 -47 116781263;67548999186331 -51 11678\
    1261;37719157187769 -51 116781260;51142643761575 -51 116781259;-20436655598845 -50 1167812\
    58;48907135209661 -51 116781256;27569133669375 -49 116781232;22218018605937 -49 116781231;\
    -52216933811771 -51 116781229;-85946837908241 -50 116781228;85992611533835 -51 116781227;9\
    090284870901 -51 116781226;-52396343198739 -51 116781224;-2599565755271 -49 116781222;3560\
    1368643207 -50 116781221;-6991387823171 -51 116781200;63145057296069 -51 116781199;2363049\
    4588267 -49 116781197;27426368397821 -50 116781196;85716055628723 -51 116781195;3852391444\
    763 -48 116781194;-11103509107471 -48 116781192;-8512046825141 -49 116781190;2884728296046\
    5 -51 116781189;758091623731 -51 116781188;-17076674480081 -49 116781168;12150555713899 -4\
    9 116781167;-11058108439609 -51 116781165;11275782464617 -50 116781164;3380787609451 -51 1\
    16781163;-15554779230223 -51 116781162;-1268355648415 -48 116781160;-46536896020309 -51 11\
    6781158;409587748507 -46 116781157;-7813512017709 -48 116781156;16070195616643 -50 1167811\
    55;-5708054932139 -51 116781136;-6902023954883 -50 116781135;144803586058281 -51 116781133\
    \x3b16209726453847 -49 116781132;10503505476153 -51 116781131;107414818254377 -51 11678113\
    0;13406277305009 -48 116781128;8937108876691 -48 116781126;61472656657631 -51 116781125;-1\
    764448243771 -50 116781124;35803660258275 -50 116781123;-3290296525021 -51 116781122;-3162\
    894890171 -50 116780560;52330623375047 -51 116780528;6808916993369 -49 116780527;192668614\
    8773 -48 116780464;5056953566253 -51 116780463;1781558594087 -50 116780461;1027335875579 -\
    51 116780432;-4985372579583 -49 116780431;245566248209 -46 116780429;179891279319 -50 1167\
    80428;2447032268841 -51 116780400;187179419155 -49 116780399;-2163701788727 -51 116780397;\
    -3878360492663 -51 116780396;10567619074525 -50 116780368;48993319575215 -51 116780367;217\
    1988499859 -50 116780365;-2724773010969 -49 116780364;45146478433881 -51 116780363;-421459\
    503339 -46 116780362;37350513297711 -51 116780304;36478176613103 -51 116780303;-1116357621\
    6545 -51 116780301;-26709717700563 -51 116780300;-1079473822227 -49 116780299;247827251979\
    13 -51 116780298;-3012129323753 -49 116780296;6169782473131 -50 116780240;-35239975109 -4\
    9 116780239;375446098911 -49 116780237;-2593733190729 -51 116780236;6125589876567 -51 1167\
    80235;392200070177 -50 116780234;-3914975356551 -50 116780232;-21095167638081 -50 11678020\
    8;-359241238499 -50 116780207;63430826408329 -51 116780205;17849009718035 -51 116780204;50\
    66593635549 -49 116780203;-7588343604585 -50 116780202;-33201111366119 -51 116780200;39277\
    1931177 -49 116780198;18205381432645 -50 116780197;11187225396493 -51 116780176;-125149837\
    20185 -51 116780175;-10125208213729 -49 116780173;-4699766250417 -50 116780172;-3317081671\
    6045 -51 116780171;27180635645463 -51 116780170;9818503699845 -49 116780168;-1423427351791\
    3 -50 116780166;-5910392939763 -51 116780165;13794995027807 -51 116780164;-1414942698085 -\
    50 116780144;4321172111061 -51 116780143;-18380110737781 -51 116780141;44669086814811 -51 \
    116780140;-22497611335647 -51 116780139;18668739916887 -51 116780138;14440794215535 -49 11\
    6780136;3744434661677 -49 116780134;-2218053151943 -51 116780133;-833346192279 -49 1167801\
    32;-18532628765783 -51 116780131;10319751709283 -50 116780080;17418047799177 -50 116780079\
    \x3b-3343508015437 -50 116780077;-12361928905189 -50 116780076;-2755440076541 -51 11678007\
    5;7631427651051 -50 116780074;-23305840803337 -51 116780072;9514987913127 -51 116780070;-6\
    930299314601 -51 116780069;-8424802983445 -50 116780068;-14654103773617 -51 116780067;-338\
    6370754769 -50 116780065;4583409025171 -49 116780048;7223567679195 -49 116780047;102584195\
    4607 -51 116780045;20071294938153 -51 116780044;1131554437127 -47 116780043;3161073648525 \
    -49 116780042;-3782480311741 -49 116780040;-8172712929679 -51 116780038;-7933552976565 -5\
    0 116780037;-10037713221815 -50 116780036;2111382608473 -48 116780035;6205255897359 -51 11\
    6780033;1568897545003 -50 116780032;-25995159158929 -51 116779536;59301536957631 -51 11677\
    9504;11124751701735 -51 116779503;128109856381933 -50 116779440;49271057679761 -50 1167794\
    39;-4034773849327 -48 116779437;1068724150767 -44 116779408;88934958408083 -51 116779407;3\
    6180351248657 -51 116779405;5733217368469 -51 116779404;827709867406157 -51 116779376;1948\
    59808402403 -51 116779375;-7526837269343 -50 116779373;-5112011427921 -50 116779372;149919\
    18437223 -50 116779371;911974091234969 -51 116779344;161903471101523 -50 116779343;-359669\
    95239861 -50 116779341;-31947797906901 -49 116779340;277204570637003 -51 116779339;5600621\
    3165723 -50 116779338;386970523598273 -50 116779280;530097211704965 -51 116779279;56697848\
    64823 -51 116779277;17576276754165 -51 116779276;2181303788707 -50 116779275;-258999185594\
    87 -49 116779274;-7901051532485 -48 116779272;527804962696205 -51 116779216;-934038784150\
    7 -50 116779215;-42568801115025 -51 116779213;25648630769769 -51 116779212;-5234574410531 \
    -49 116779211;-173804830460245 -51 116779210;73212540673555 -51 116779208;30028051189179 -\
    51 116779206;47514225022247 -47 116779184;55462505663155 -50 116779183;8221638542851 -48 1\
    16779181;-2577563481955 -48 116779180;-47770712222971 -51 116779179;-361535901001519 -51 1\
    16779178;-304188194146267 -51 116779176;-24658130733189 -51 116779174;22636696109399 -48 1\
    16779173;-161813542321089 -50 116779152;-124299516037971 -51 116779151;-44336758546719 -5\
    1 116779149;150158388180855 -51 116779148;646576026655439 -51 116779147;839288937267875 -5\
    1 116779146;80645995000075 -50 116779144;390939032038341 -51 116779142;256302829536501 -5\
    1 116779141;41768609192431 -50 116779140;3556676795773 -46 116779120;147892038443417 -51 1\
    16779119;-11791326933313 -51 116779117;23996821615189 -50 116779116;-184736163475803 -50 1\
    16779115;93659663354651 -51 116779114;17633948027823 -47 116779112;-139518874271821 -51 11\
    6779110;-24362728858103 -51 116779109;6543784825193 -47 116779108;64949702978975 -51 11677\
    9107;453790968752583 -51 116779056;-10948873055203 -50 116779055;1567201144039 -51 1167790\
    53;3981083167465 -49 116779052;22947976174685 -51 116779051;-778391996185 -47 116779050;19\
    2450987214169 -51 116779048;-562296395015 -45 116779046;-982711632073 -50 116779045;232326\
    153485901 -51 116779044;-64843267386029 -50 116779043;-2945854792467 -49 116779041;9828318\
    539963 -49 116778512;3609830467419 -50 116778480;53760394450507 -51 116778479;632468620673\
    51 -51 116778416;-36754086272713 -51 116778415;57987431264335 -51 116778413;14017275400559\
    7 -51 116778384;53874287941343 -51 116778383;9863485092171 -47 116778381;102358429661429 -\
    51 116778380;-5833043308389 -49 116778352;1281882508947 -49 116778351;-21238741359267 -51 \
    116778349;68130956979 -50 116778348;9343770821941 -51 116778320;-1409639719679 -46 1167783\
    19;4046923851617 -50 116778317;-268090049809 -50 116778316;-4680912319301 -51 116778315;-1\
    0369311225547 -50 116778314;1792743645049 -47 116778256;29084650835721 -51 116778255;63859\
    379344561 -51 116778253;782727646365 -50 116778252;-3060593981143 -51 116778251;1454864258\
    459 -51 116778250;4803762090057 -51 116778248;-75198471965573 -51 116778192;2812006663413 \
    -48 116778191;-19268666025557 -50 116778189;118680104505 -49 116778188;-9053949973727 -51 \
    116778187"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 2377).take 367) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.rows).drop 329).take 367 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 329
    367 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 3170).take 457) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rows).drop 98).take 457 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 98 457 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 824
    (certificateNumeral% "181224563082398508441727566492048901319627859833766389575247834060000\
    4313664779360911839111590579749274362547270753984196530468712180632216215431446568038702\
    8772261625278602734930643236196565398259295322757052417093237950513190095543122399137497\
    59699887640390137130947508857345979520574017219121369721427285")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0964.rows.drop 2377).take 367)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0965.rows.drop 3170).take 457) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007
end
end
