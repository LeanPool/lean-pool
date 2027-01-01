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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0480
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0119Slice013
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0476Slice010

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge02Part0240Slice015 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice015.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice015.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 7680).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 7680).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice016.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice016.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 8192).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 8192).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice017.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice017.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 8704).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 8704).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice018.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 9216).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 9216).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice019.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 9728).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 9728).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice020.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 10240).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 10240).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice021.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 10752).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 10752).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice022.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 11264).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 11264).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice023.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 11776).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 11776).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice024.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 12288).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 12288).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice025.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 12800).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 12800).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge08Part0000Slice026.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 13312).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 13312).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027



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
    27039187806978056;1189858173043 -47 27039187804880904;54076517323871 -52 27039119913779208\
    \x3b-4103876634925 -51 27039119645343752;22402993528927 -50 27039119643246600;-32100142824\
    49 -50 27039119636955144;16558966032747 -51 27039119511126080;16159157031907 -51 270391195\
    11126024;-2436636184693 -51 27039119509028928;-14373418870173 -51 27039119509028872;334735\
    6989745 -50 27039119506931720;-6714986716397 -52 27039119504834624;10494847081979 -50 2703\
    9119504834568;4298981452555 -51 27039119502737472;-568102786731 -49 27039119502737416;-209\
    22049194117 -51 27039119500640264;-13202608418889 -51 27039119498543168;-219591124849 -50 \
    27039119498543112;-2206970604965 -48 27039119376908296;16193682672035 -51 2703911936851968\
    8;20504211369377 -50 27039119364325440;-20556324242323 -51 27039119364325384;1398820001938\
    7 -50 27039119360131080;-1491844373839 -49 27039119242690624;8650453271607 -50 27039119242\
    690568;2310661309997 -51 27039119234302016;1790921455715 -51 27039119234301960;45672556989\
    99 -50 27039119232204864;-27321498963023 -51 27039119232204808;-44417305729 -49 2703911923\
    0107712;18393985082209 -51 27039119230107656;-1060876490661 -49 27039119225913408;12407907\
    14097 -49 27039119225913352;4339350118829 -51 27039119223816200;13945240605013 -51 2703911\
    9221719104;13980722848241 -51 27039119221719048;-6111419819175 -51 27039119108472840;78496\
    79867319 -50 27039119106375688;-724575910845 -48 27039119102181440;-11075139678351 -51 270\
    39119102181384;5065653696287 -50 27039119100084232;16827888303789 -51 27039119095889984;36\
    02945346587 -50 27039119095889928;1281123275587 -51 27039119091695624;-3961339092695 -50 2\
    7039119087501376;-676766715385 -48 27039119087501320;1189858173043 -47 27039119085404168;2\
    7748925012883 -52 27039115549605896;-6250929113237 -51 27039115079876608;-2022109182481 -5\
    1 27039115079847936;42708988950701 -51 27039115079843848;3457997020259 -49 270391150756496\
    00;-24116102489621 -51 27039115075649544;1221669632057 -50 27039115073556480;152473618323\
    1 -48 27039115073552392;31329081634079 -52 27039115065196544;32066325603765 -52 2703911506\
    5167872;-3210014282449 -50 27039115065163784;-18747815640575 -51 27039114945626176;2077014\
    5895471 -51 27039114945626120;7957774908767 -51 27039114939367424;-16878251124989 -51 2703\
    9114939338752;20132718912657 -51 27039114939334720;-4661424532891 -50 27039114939334664;-1\
    8038912042377 -50 27039114937237512;-2000686594029 -50 27039114930978816;772548182245 -48 \
    27039114930950144;4298981452555 -51 27039114930946112;-568102786731 -49 27039114930946056;\
    8158772200361 -51 27039114928881664;10364014814949 -52 27039114928852992;-20922049194117 -\
    51 27039114928848904;-13202608418889 -51 27039114926751808;-219591124849 -50 2703911492675\
    1752;-4300776566037 -51 27039114813505544;-621531245671 -49 27039114811412480;214519365006\
    1 -51 27039114811408392;-4209466649377 -51 27039114807218176;-1788747932073 -51 2703911480\
    7214144;8469656719575 -51 27039114807214088;3833503897433 -50 27039114796761088;-285059785\
    3741 -51 27039114796732416;5065653696287 -50 27039114796728328;1608900657309 -48 270391147\
    92566784;27179930243609 -51 27039114792538112;16827888303789 -51 27039114792534080;3602945\
    346587 -50 27039114792534024;62503648460311 -52 27039114788343808;-3571250040911 -51 27036\
    989542891584;-251576554399 -47 27036989542891521;21482044779819 -51 27036989540794880;1479\
    3120063247 -51 27036989540794369;5366933995203 -51 27036989406577152;554506571077 -47 2703\
    6989406576641;2051431448933 -48 27036989006021120;15432478743525 -51 27036989006020672;-42\
    12405482017 -50 27036989006020616;21948217356233 -51 27036989006020609;3388694398301 -51 2\
    7036989003923968;120174734203 -47 27036989003923520;5131649642101 -51 27036989003923464;-4\
    98824965597 -46 27036989003923457;-5681080353603 -50 27036988999729664;-18854501596919 -5\
    1 27036988999729216;15504413682453 -50 27036988999729160;-38977745456231 -51 2703698899972\
    9153;-3888794986173 -50 27036988997632064;-7089908256613 -51 27036988997632001;59645565006\
    21 -50 27036988995535360;354799559921 -51 27036988995534912;3292002041617 -51 270369889955\
    34856;657269862711 -48 27036988995534849;79125001775 -46 27036988989243456;585666144311 -4\
    8 27036988989243393;2719275528493 -49 27036988987146752;2278565357653 -50 2703698898714630\
    4;191977286699 -51 27036988987146248"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 13824).take 506) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows).drop 0).take 506 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 506 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 594
    (certificateNumeral% "292042822384521851209505901358754119822484207232583735503567156751116\
    3122078638375741912914609797012504059185908258574343255572544432233155126640479199713588\
    0584734531299973150157419170586590838215654362150918924614699004252526936249582128958120\
    634728733678991200375557143674921278378981753125401637393093973")
    (EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.take 88)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 13824).take 506) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "16772195361051 -51 27036988987146241;\
    6511725746475 -50 27036988871803392;1157065417757 -48 27036988871802944;2646256191643 -50 \
    27036988871802888;-4488984145693 -50 27036988871802881;688022229807 -51 27036988869706240;\
    10881664269973 -51 27036988869705729;-950193338489 -47 27036988865511936;2103696982037 -4\
    7 27036988865511425;-6221568404769 -51 27036988863414784;-96663385845 -50 2703698886341433\
    6;-4865960651227 -50 27036988863414280;-2597681752779 -50 27036988863414273;2308646407659 \
    -51 27036988861317632;911977296771 -50 27036988861317184;718767187237 -49 2703698886131712\
    8;1179611114515 -51 27036988861317121;-2810296166385 -50 27036988859220032;10252961764387 \
    -51 27036988859219969;-6613706364491 -51 27036988857123328;8148618404723 -50 2703698885712\
    2817;-6942539621793 -50 27036988855026176;3059035454729 -50 27036988855025728;168303223167\
    5 -51 27036988855025672;-4515418330737 -50 27036988855025665;667054559333 -50 270369888529\
    29024;147218250819 -48 27036988852928576;612035745125 -49 27036988852928520;-580841937308\
    7 -51 27036988852928513;-3072165245385 -50 27036988850831424;-5978027423181 -51 2703698885\
    0831361;-6449990952373 -50 27036988848734720;8243875469653 -51 27036988848734209;249494752\
    811 -49 27036988802597376;4072892117905 -51 27036988802596928;98583994943 -50 270369888025\
    96872;3697099535731 -51 27036988802596865;-2833986442689 -51 27036988798402624;-9525481491\
    351 -51 27036988798402561;-222375640373 -50 27036988785820160;83268907327 -49 270369887858\
    19712;-10203788911 -49 27036988785819656;-3802294981221 -51 27036988785819649;-11612059387\
    85 -50 27036988781625856;452731825877 -49 27036988781625408;-1526240024379 -49 27036988781\
    625352;-466917734585 -49 27036988781625345;6018953156511 -51 27036987395407936;12400522613\
    345 -51 27036987395407873;3543238600003 -49 27036987393311232;1905393647697 -48 2703698739\
    3310721;-3120992203841 -49 27036987259093504;-3395272304865 -51 27036987259092993;-8934278\
    59795 -47 27036986858537472;2635092816119 -51 27036986858537024;-1707257925641 -51 2703698\
    6858536968;6241712271045 -51 27036986858536961;3273735291065 -51 27036986856440320;-133882\
    90517211 -51 27036986856439872;-4661620039839 -51 27036986856439816;16902369291517 -51 270\
    36986856439809;2306336933179 -51 27036986852246016;-1521841999289 -51 27036986852245568;-5\
    6471711579593 -51 27036986852245512;-4691742413095 -51 27036986852245505;-6025964642379 -5\
    1 27036986850148416;8164126985291 -51 27036986850148353;10032700395017 -51 270369868480517\
    12;112734001709 -46 27036986848051264;-10698707535259 -50 27036986848051208;-111771649904\
    7 -49 27036986848051201;-2125696795327 -50 27036986841759808;5912773826663 -49 27036986841\
    759745;-4147851821091 -50 27036986839663104;-1744428716397 -51 27036986839662656;-10624688\
    386483 -51 27036986839662600;-9249301943497 -51 27036986839662593;3849916530269 -50 270369\
    86724319744;5979331474747 -51 27036986724319296;9758430730465 -50 27036986724319240;-87373\
    98073957 -50 27036986724319233;3454916928161 -48 27036986722222592;24807736432437 -51 2703\
    6986722222081;1453444664841 -49 27036986718028288;1857970827149 -50 27036986718027777;-233\
    12528827 -43 27036986715931136;1411073508039 -48 27036986715930688;2310623192927 -50 27036\
    986715930632;7504163975163 -51 27036986715930625;5146313292241 -49 27036986713833984;-1847\
    613651051 -51 27036986713833536;-824425044637 -49 27036986713833480;-2291981997387 -49 270\
    36986713833473;5379727316545 -51 27036986711736384;1364138582341 -49 27036986711736321;144\
    53042270253 -51 27036986709639680;5719366674983 -51 27036986709639169;-16812230569795 -51 \
    27036986707542528;-182778587417 -50 27036986707542080;2586774092973 -50 27036986707542024;\
    1626120692967 -50 27036986707542017;1611164313399 -50 27036986705445376;-3184183690343 -5\
    0 27036986705444928;-5602263254013 -51 27036986705444872;-13628261174895 -51 2703698670544\
    4865;2398332648085 -51 27036986703347776;-6289816778597 -51 27036986703347713;117647995548\
    83 -51 27036986701251072;-346591433423 -50 27036986701250561;8779464545825 -51 27036852171\
    046920;1256917759269 -49 27036851902615552;-12380769707055 -51 27036851902611968;-19796962\
    6597 -49 27036851902611520;-6118375340155 -50 27036851902611464;-6025869430539 -51 2703685\
    1902611457;4575989386223 -51 27036851900514816;12541951263857 -51 27036851900514312;574563\
    9980381 -50 27036851900514305;10794578489559 -50 27036851894226944;1096007644271 -49 27036\
    851894223360;23484831488461 -51 27036851894222849;12773263488777 -51 27036851835503104;-10\
    394140434835 -51 27036851835502656;9150341709873 -51 27036851835502600;11501368912523 -51 \
    27036851835502593;-6896304894477 -50 27036851833409536;-916581362981 -48 27036851833405952\
    \x3b3368409511285 -51 27036851833405504;525526198555 -50 27036851833405448;-8138557862479 \
    -50 27036851833405441;6804033033519 -49 27036851829211648;-2606926502519 -51 2703685182921\
    1144;349975231879 -48 27036851829211137;-27552877612157 -51 27036851827118080;-80347240431\
    7 -51 27036851827114496;-54545486056359 -51 27036851827113985;11635362829205 -51 270368518\
    25017344;13393131604259 -51 27036851825016833;-10846957588555 -51 27036851701285376;-12890\
    68925537 -50 27036851701284865;-14316775795305 -51 27036851692900352;-11054157564559 -51 2\
    7036851692896768;1447997443887 -50 27036851692896257;-1651485304747 -51 27036851690803200;\
    -9231015170559 -51 27036851690799616;17134031332971 -50 27036851690799105;8571205488131 -5\
    1 27036851686605312;1452869352531 -48 27036851686604801;-692992890885 -47 2703685163417651\
    2;-5394079806505 -49 27036851634176008;1169514612329 -49 27036851634176001;1483412296047 -\
    50 27036851625791488;-5954785583211 -51 27036851625787904;1164690152147 -49 27036851625787\
    456;6627206621967 -49 27036851625787400;-12494040638767 -50 27036851625787393;-15923702046\
    641 -51 27036851623694336;-30442253884513 -51 27036851623690752;-19479817018677 -51 270368\
    51623690304;-15745128905801 -51 27036851623690248;526608486715 -48 27036851623690241;-1315\
    7677009731 -51 27036851619496448;-288889238179 -49 27036851619495937;2278565357653 -50 270\
    36851617399296;-1432969813203 -51 27036851617398792;191977286699 -51 27036851617398785;218\
    11795301717 -51 27036851499962368;-10647128637811 -51 27036851499958336;-4625447714505 -5\
    1 27036851499958280;17988301311903 -51 27036851499958273;5830229750713 -51 270368514978652\
    16;1157065417757 -48 27036851497861632;-2747046876159 -49 27036851497861184;-42927096197 -\
    49 27036851497861128;-3871054603221 -49 27036851497861121;16813575471117 -50 2703685149367\
    0912;-271863982409 -50 27036851493666880;9564740331815 -51 27036851493666824;1005212092984\
    9 -50 27036851493666817;-4127354210905 -51 27036851491573760;911977296771 -50 270368514915\
    70176;1411410516803 -50 27036851491569728;13125698513295 -51 27036851491569672;-5633998017\
    73 -51 27036851491569665;-583394818455 -50 27036851489476608;-96663385845 -50 270368514894\
    73024;-8403126785499 -49 27036851489472576;-8485114748157 -50 27036851489472520;-180973606\
    54183 -50 27036851489472513;281083287933 -46 27036851485282304;-2810296166385 -50 27036851\
    485278720;16124190900255 -51 27036851485278209;79125001775 -46 27036851483185152;147218250\
    819 -48 27036851483181568;-4014207417165 -50 27036851483181120;-7612391927853 -51 27036851\
    483181064;1783368033747 -49 27036851483181057;3059035454729 -50 27036851481084416;50007266\
    91731 -50 27036851481083912;1683032231675 -51 27036851481083905;2719275528493 -49 27036851\
    478990848;-6994960478729 -50 27036851478986816;5359865243329 -51 27036851478986760;1677219\
    5361051 -51 27036851478986753;10127176264649 -51 27036851365744640;23545171926861 -51 2703\
    6851365741056;5814905636511 -51 27036851365740608;7731142968849 -51 27036851365740552;-162\
    8762059849 -50 27036851365740545;-2066883581907 -51 27036851363647488;13262676794859 -51 2\
    7036851363643904;-4272084040005 -50 27036851363643456;9654302311929 -51 27036851363643400;\
    19144337806299 -50 27036851363643393;-1042485702127 -51 27036851359453184;-211419788543 -5\
    1 27036851359449600;-207065327785 -48 27036851359449152;-10181895415143 -51 27036851359449\
    096;-34435090781207 -51 27036851359449089;-10173973388099 -51 27036851357356032;9747759924\
    253 -51 27036851357352448;-7175047803525 -50 27036851357351937;-1402091812021 -51 27036851\
    355258880;4435106836229 -50 27036851355255296;6778176171483 -49 27036851355254785;-1041418\
    627415 -51 27036851351064576;4627734271439 -50 27036851351060992;8522529294189 -51 2703685\
    1351060481;-6942539621793 -50 27036851348967424;83268907327 -49 27036851348963840;-1251751\
    1072105 -51 27036851348963392;5922231959165 -51 27036851348963336;-4535825908559 -50 27036\
    851348963329;-3072165245385 -50 27036851346870272;-222375640373 -50 27036851346866688;5329\
    9965259 -45 27036851346866240;-3178333555769 -50 27036851346866184;-4890161202201 -50 2703\
    6851346866177;667054559333 -50 27036851344773120;452731825877 -49 27036851344769536;406506\
    3093997 -51 27036851344769088;6572604987267 -51 27036851344769032;-11913379470603 -51 2703\
    6851344769025;-1161205938785 -50 27036851342672384;2718716825267 -50 27036851342671880;-46\
    6917734585 -49 27036851342671873;-6449990952373 -50 27036851340578816;8243875469653 -51 27\
    036851340574721;5807763485127 -51 27036847808974848;152414946135 -46 27036847808970816;-14\
    427891721869 -51 27036847808970753;-1870146679109 -51 27036847806877696;-134913789257 -49 \
    27036847806874112;-365664018497 -47 27036847806873601;-4198683123133 -50 27036847672688640\
    \x3b6564313261905 -50 27036847672659968;-507468204119 -51 27036847672656384;4789268140783 \
    -50 27036847672655880;4020547333943 -51 27036847672655873;-3724623571049 -49 2703684766846\
    5664;-5075536467815 -51 27036847668461569;-15515227145667 -51 27036847339241472;-523233382\
    6671 -50 27036847339212800;-18692802620895 -50 27036847339209216;-1496417915827 -49 270368\
    47339208768;-3669146887641 -51 27036847339208712;-3379547912979 -50 27036847339208705;7182\
    41876661 -48 27036847337115648;-6668548045631 -51 27036847337112064;597878322899 -49 27036\
    847337111616;-1566921123549 -50 27036847337111560;-26927789325023 -51 27036847337111553;-3\
    431627237323 -51 27036847332950016;-17505950182093 -51 27036847332921344;-8165673339731 -4\
    9 27036847332917760;15093980296487 -51 27036847332917312;-1008366529813 -49 27036847332917\
    256;11099023241231 -51 27036847332917249;-185380606689 -48 27036847328727040;-375231782333\
    41 -51 27036847328723008;-28053403629143 -50 27036847328722945;-1744428716397 -51 27036847\
    322435584;1707466550453 -48 27036847322431552;3136020761321 -49 27036847322431496;-1062468\
    8386483 -51 27036847322431489;481702084161 -48 27036847272132608;-8484006874831 -51 270368\
    47272100352;3426489849233 -51 27036847272099904;29457655226335 -50 27036847272099848;56076\
    38670507 -51 27036847272099841;3310008905885 -49 27036847270035456;-1847613651051 -51 2703\
    6847270006784;-809235480039 -50 27036847270003200;1291277837413 -50 27036847270002752;-728\
    5161036737 -50 27036847270002696;-396032401455 -49 27036847270002689;2517728086019 -51 270\
    36847265841152;1411073508039 -48 27036847265812480;5275609549577 -51 27036847265808896;-71\
    2108765945 -48 27036847265808448;10556855558145 -50 27036847265808392;16238279156877 -51 2\
    7036847265808385;5979331474747 -51 27036847263715328;2235750961869 -50 27036847263711296;3\
    908831587685 -49 27036847263711233;5912043432639 -51 27036847261646848;12257713895433 -51 \
    27036847261614592;592548276365 -49 27036847261614144;6986029140595 -50 27036847261614088;4\
    783292961727 -50 27036847261614081;-2845095915225 -51 27036847255355392;-3184183690343 -5\
    0 27036847255326720;-13605906750493 -51 27036847255322688;-12336916396455 -51 270368472553\
    22632;-5602263254013 -51 27036847255322625;9678398128443 -51 27036847253258240;-3264009470\
    7 -51 27036847253225536;6853714658573 -51 27036847253225480;-5856864760637 -51 27036847205\
    023744;-2988116024015 -49 27036847204995072;2554936994841 -51 27036847204991040;-449080037\
    1349 -50 27036847204990984;-5495717715025 -51 27036847204990977;21637657307921 -51 2703684\
    7202926592;8694754707467 -51 27036847202897920;-4543066611489 -49 27036847202893888;298242\
    5194339 -51 27036847202893832;-11190917730445 -50 27036847202893825;29364996295751 -51 270\
    36847198732288;13861801635017 -51 27036847198703616;-11675576088647 -51 27036847198699584;\
    -4897245842157 -50 27036847198699528;-4313442953205 -51 27036847198699521;5379727316545 -5\
    1 27036847196635136;-590688726187 -48 27036847196606464;5640421707123 -50 2703684719660243\
    2;4758259569185 -50 27036847196602376;12418343788795 -51 27036847196602369;-6282542759269 \
    -51 27036847194537984;1769975498783 -51 27036847194509312;-1003360185233 -48 2703684719450\
    5280;-11568875352009 -51 27036847194505224;7742762366453 -51 27036847194505217;13215234382\
    37 -47 27036847190315008;8535302243861 -51 27036847190310913;1252810867001 -47 27036847188\
    246528;-2125696795327 -50 27036847188217856;3361065707315 -51 27036847188213824;-359376511\
    09 -50 27036847188213768;5912773826663 -49 27036847188213761;31529203525151 -51 2703684718\
    6149376;-182778587417 -50 27036847186120704;-7540918447127 -51 27036847186116672;-51503396\
    56625 -51 27036847186116616;2586774092973 -50 27036847186116609;7964360635243 -51 27036847\
    184052224;-4147851821091 -50 27036847184023552;1119173382069 -48 27036847184019520;-119335\
    521557 -47 27036847184019464;-9249301943497 -51 27036847184019457;8600828460897 -49 270368\
    47068708864;-7190668708335 -51 27036847068680192;-5796273137751 -51 27036847068676608;-238\
    6515593857 -50 27036847068676160;-15560628537133 -51 27036847068676104;25704325828521 -51 \
    27036847068676097;21114851475979 -51 27036847064485888;5663337538289 -51 27036847064481856\
    \x3b-12536884780543 -51 27036847064481793;-1342799229995 -50 27036847054028800;-1681223056\
    9795 -51 27036847054000128;-13391841125847 -51 27036847053996096;-5168511667913 -50 270368\
    47053996040;1626120692967 -50 27036847053996033;7128915827141 -51 27036847051931648;239833\
    2648085 -51 27036847051902976;-2257119338535 -51 27036847051898944;26710026616557 -51 2703\
    6847051898888;-6289816778597 -51 27036847051898881;7921696688525 -51 27036847049834496;161\
    1164313399 -50 27036847049805824;3008435317815 -49 27036847049801792;-5072446541849 -51 27\
    036847049801736;-13628261174895 -51 27036847049801729;11764799554883 -51 27036847045611520\
    \x3b-346591433423 -50 27036847045607425;12916248107873 -50 27036845181239360;1329863857248\
    5 -49 27036845181239297;2639199187011 -48 27036845174947848;5245279535117 -51 270368450554\
    10184;-540809246653 -47 27036845055410177;-974636810425 -47 27036845047025664;246230227197\
    09 -51 27036845047021632;9014594976533 -51 27036845047021576;-560785858335 -49 27036845047\
    021569;-111369219455 -48 27036845042831360;15262258068765 -51 27036845042827328;-289896874\
    7451 -49 27036845042827265;-21936975832843 -51 27036845040762880;5117686736879 -51 2703684\
    5040734208;24876736045263 -51 27036845040730624;-27686803456313 -51 27036845040730176;4050\
    146697361 -50 27036845040730120;-216856638381 -48 27036845038665728;-3707705201373 -51 270\
    36845038633472;-21418173262365 -51 27036845038632968;6239626087447 -51 27036845036535872;4\
    35338630443 -48 27036845036535816;129586945361 -50 27036783109734912;-14843677182829 -51 2\
    7036783109734408;3368409511285 -51 27036783109734401;9150341709873 -51 27036783107641344;1\
    2541951263857 -51 27036783107637312;-10394140434835 -51 27036783107637249;8779464545825 -5\
    1 27036783105540104;-5575086830829 -48 27036782644170752;-4965111634645 -50 27036782644167\
    168;-28023985098687 -51 27036782644166720;9482593927141 -51 27036782644166664;-92390865274\
    65 -51 27036782644166657;1411410516803 -50 27036782639976448;-5808210462075 -49 2703678263\
    9972416;367975387269 -48 27036782639972353;-11190856602629 -51 27036782635782144;116469015\
    2147 -49 27036782635778560;6627206621967 -49 27036782635778112;-4625447714505 -51 27036782\
    635778056;9564740331815 -51 27036782635778049;-12517511072105 -51 27036782627389952;911196\
    567981 -49 27036782627389448;9333429735741 -51 27036782627389441;-3963351740333 -51 270367\
    82623195648;-2174958277319 -51 27036782623195144;6572604987267 -51 27036782623195137;-6994\
    960478729 -50 27036782621102080;-1432969813203 -51 27036782621098048;5359865243329 -51 270\
    36782621097985;-4940794497899 -51 27035890031263745;2268876663287 -51 27035890029166593;-9\
    905757664487 -51 27035889360175616;21296085815927 -51 27035889360175112;-5596283665833 -5\
    0 27035889360175105;8481657103431 -51 27035889358078464;-5758009800005 -51 270358893580779\
    60;5111217845831 -51 27035889358077953;-15204285422969 -51 27035889351786504;1378043400599\
    1 -51 27035889351786497;11789770232713 -51 27035889347592256;15967632957623 -50 2703588934\
    7592193;6155991861183 -51 27035889345495552;5869049861133 -51 27035889345495048;7997469405\
    947 -51 27035889345495041;-13623024345435 -50 27035889343397896;-157774010793 -45 27035889\
    343397889;3484693272735 -49 27035889339203648;-13947237948807 -51 27035889339203585;-44981\
    64606287 -51 27035889337106944;-885477419671 -49 27035889337106440;1784554151263 -51 27035\
    889337106433;1275860506447 -51 27035889290969096;-3399939896499 -51 27035889290969089;-522\
    1611899075 -51 27035889269998080;-23167878299759 -51 27035889269997576;6866330463513 -51 2\
    7035889269997569;-265427944173 -48 27035887883780097;8687348987 -48 27035887881682945;6090\
    57621543 -46 27035887212691968;17818831965591 -50 27035887212691464"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-2654191228129 -51 270\
    35887212691457;176165410077 -48 27035887210594816;-10451072129141 -51 27035887210594312;18\
    604580697385 -51 27035887210594305;-11129737896597 -50 27035887204302856;1775201259485 -5\
    0 27035887204302849;44146288383663 -51 27035887200108608;5974939531947 -50 270358872001085\
    45;18646540339159 -51 27035887198011904;-9957893403645 -51 27035887198011400;694024823027\
    1 -51 27035887198011393;2663406864371 -51 27035887195914248;1720296947883 -51 270358871959\
    14241;-816524912265 -46 27035887191720000;-12916526042521 -51 27035887191719937;-252496791\
    9723 -49 27035887189623296;-322460055821 -50 27035887189622792;-2672665625073 -50 27035887\
    189622785;-11449894327749 -52 27034790381224448;12951028656363 -52 27034790381223944;49434\
    71966107 -52 27034790379126848;24892276089287 -52 27034790043582528;-8485306173291 -52 270\
    34790043582472;-2447025977665 -52 27034790041485320;13128048387987 -52 27034790033096712;5\
    412782865015 -50 27034789848547840;-6950711483755 -51 27034789848547336;21723290368535 -5\
    2 27034789842256384;7880765699133 -51 27034789842255936;3262309063679 -50 2703478984225588\
    0;11698018991159 -52 27034789840159232;4935311706033 -52 27034789840158728;770782107337 -5\
    2 27034789835964480;5686498501995 -52 27034789835964424;3436043823277 -51 2703478983386777\
    6;26350302794881 -52 27034789833867272;6886869704713 -52 27034789831770624;2843010429969 -\
    51 27034789831770120;7795750882565 -51 27034789827575872;-7791195336377 -52 27034789827575\
    816;1023747802201 -49 27034789825479168;1467191184753 -49 27034789825478664;-29637646697 -\
    52 27034789775147072;-3804842411103 -52 27034789775147016"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 14330).take 403) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows).drop 506).take 403 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 506 403 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 854
    (certificateNumeral% "328649616430607788822551888810325013645871614785575587648025073806967\
    7264180890552795593518578036913456605872960372061023328951055451762608761399694309743199\
    9629379591928093115197134535703535502976338095689799572134905743697503166282827879176794\
    1257311470314637980012245503374615254767977")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 88).take 451)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 14330).take 403) = rows
      := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-2728562260439 -52 27034789764661256;\
    2131260061913 -52 27034789758370304;-8156158418539 -51 27034789758369800;-7437826857901 -5\
    2 27034788233740800;8550654511813 -52 27034788233740296;5837852941033 -50 2703478823164320\
    0;771227499815 -51 27034787896098880;1264870784799 -50 27034787896098824;6921629940855 -5\
    2 27034787894001672;-4275502234471 -52 27034787885613064;-2514655496533 -49 27034787701064\
    192;-2775961234827 -50 27034787701063688;13577517448431 -52 27034787694772736;55067419031\
    1 -48 27034787694772288;-2799619308797 -52 27034787694772232;1986257082757 -50 27034787692\
    675584;3207183818169 -51 27034787692675080;16687660930413 -52 27034787688480832;-483146485\
    569 -49 27034787688480776;550593614007 -51 27034787686384128;5224297158291 -51 27034787686\
    383624;-3578196086121 -51 27034787684286976;6257036554697 -51 27034787684286472;-104769838\
    973 -46 27034787680092224;910721782967 -50 27034787680092168;-4585525225103 -52 2703478767\
    7995520;-300865044117 -52 27034787677995016;45581500201659 -52 27034515574624256;433955193\
    3273 -51 27034515574620224;-5844939300781 -51 27034515574620168;38129964990645 -52 2703451\
    5574620161;2409665587357 -49 27034515570426368;12620334078731 -52 27034515570425864;-21891\
    655510093 -52 27034515503317504;1695046908141 -50 27034515503317056;1769076199215 -50 2703\
    4515503317000;4860723994313 -51 27034515501219904;-8625774549131 -51 27034515436212224;343\
    29512909745 -52 27034515436208640;-13457539220401 -52 27034515436208192;11167663691623 -5\
    1 27034515436208136;3914747269425 -51 27034515436208129;11064054698537 -52 270345154341110\
    40;2255533199489 -52 27034515434110984;46225573473785 -52 27034515432017920;6166724222699 \
    -52 27034515432013888;9535451534639 -50 27034515432013825;-22034115974387 -51 270345152390\
    79936;6537273752569 -51 27034515239076352;-9388984234145 -52 27034515239075904;-3289788267\
    253 -51 27034515239075848;3832443204397 -51 27034515239075841;-907418131591 -50 2703451523\
    4882048;6625766380183 -52 27034515234881600;3718200263899 -52 27034515234881544;8039134453\
    93 -48 27034515232784896;4948934303803 -52 27034515232784448;8461221067063 -51 27034515232\
    784392;6731646167601 -51 27034515230691328;1989451150499 -51 27034515230687744;-4362384248\
    853 -51 27034515230687296;-1945366909109 -50 27034515230687233;44315494549681 -52 27034515\
    226497024;1200019052925 -49 27034515226492992;85284343769483 -52 27034515226492929;6286396\
    157229 -51 27034515224396288;1931119436201 -52 27034515224395840;-2248027241469 -51 270345\
    15167776768;-1979375353559 -50 27034515167773184;-38843246064895 -52 27034515167772736;237\
    93728157313 -52 27034515167772680;3214616122875 -50 27034515167772673;3377613840329 -51 27\
    034515165675584;1798823199477 -52 27034515165675528;101077958713 -47 27034515163582464;110\
    92940209931 -52 27034515163578432;-3896706047291 -52 27034515163578376;-954575216149 -51 2\
    7034515163578369;-5993306255937 -51 27034515157291008;22728291331 -48 27034515157287424;11\
    966627596173 -52 27034515157286976;-12792408118881 -52 27034515157286920;11291779274883 -5\
    1 27034515157286913;11438458842491 -51 27034515155193856;17443831867697 -52 27034515155189\
    824;3068882375841 -51 27034515155189768;6096622706467 -49 27034515155189761;1844896488925 \
    -49 27034515100667904;19051768146177 -52 27034515100664320;7467115964403 -52 2703451510066\
    3872;-5040847304739 -52 27034515100663816;16884893196649 -51 27034515100663809;-8124067658\
    721 -51 27034515098566720;5643834742125 -52 27034515098566664;398449536609 -46 27034515096\
    473600;6788204744245 -52 27034515096469568;5225232587 -42 27034515096469512;1408841797347 \
    -49 27034515096469505;-3996374617253 -51 27034515090182144;-16713731897029 -52 27034515090\
    178560;5686498501995 -52 27034515090178112;-278741478791 -51 27034515090178056;-1382877569\
    2543 -51 27034515090178049;-426905339941 -49 27034515088084992;-37907425101 -47 2703451508\
    8080960;3687859748541 -51 27034515088080904;-4528451807649 -51 27034515088080897;299551943\
    57897 -52 27034515085987840;-2093365235413 -50 27034515085983808;2020565489443 -51 2703451\
    5085983752;36028788201913 -52 27034515085983745;4331080232103 -51 27034514970644480;612551\
    9652293 -52 27034514970640896;-5347328677865 -51 27034514970640448;6502264317063 -52 27034\
    514970640392;2008564863131 -51 27034514970640385;-5867982580987 -52 27034514966446592;-947\
    251162597 -52 27034514966446144;1845599870475 -52 27034514966446088;-2163472959773 -51 270\
    34514964349440;7747363868259 -51 27034514964348992;496309771193 -52 27034514964348936;3964\
    761835163 -51 27034514962255872;21290539550757 -52 27034514962252288;-6759023225647 -51 27\
    034514962251840;-7229761012019 -52 27034514962251784;7402118846211 -50 27034514962251777;6\
    137119797047 -51 27034514958061568;9939618247709 -52 27034514958057984;3677188234201 -50 2\
    7034514958057536;-25793342956617 -52 27034514958057480;-5179242836755 -51 2703451495805747\
    3;1156242582823 -51 27034514955960832;31331021855931 -52 27034514955960384;-139884994321 -\
    48 27034514955960328;452153363365 -50 27034514953867264;4455724480687 -51 2703451495386368\
    0;10551404387779 -52 27034514953863232;2055810323525 -49 27034514953863176;5716006513827 -\
    50 27034514953863169;1154666458463 -49 27034514951770112;-141885412131 -49 270345149517665\
    28;-15190316775787 -51 27034514951766080;-7392190515823 -52 27034514951766024;477153763089\
    5 -51 27034514951766017;23301489250959 -52 27034514949672960;827850059523 -48 270345149496\
    68928;-5938555813203 -52 27034514949668872;5936448903271 -50 27034514949668865;14120764234\
    41 -52 27034514947572224;1467191184753 -49 27034514947571776;15607260041123 -52 2703451494\
    7571720;269312163109 -50 27034514899341312;211797103211 -47 27034514899337728;-69777698663\
    73 -51 27034514899337280;1997383502041 -52 27034514899337224;-1479733463845 -50 2703451489\
    9337217;-18099610484279 -52 27034514897240128;443825714231 -47 27034514897240072;-28904804\
    8429 -51 27034514895147008;-939273993635 -52 27034514895142976;6745465819341 -51 270345148\
    95142913;1166122127743 -51 27034514888855552;-6987563298487 -51 27034514888851968;93911407\
    1131 -51 27034514888851520;4687157133709 -51 27034514888851457;1001064723533 -50 270345148\
    86758400;-1187825538909 -50 27034514886754368;-3593292305045 -52 27034514886754312;-391962\
    684387 -46 27034514886754305;9580530504737 -51 27034514884661248;24211831457 -48 270345148\
    84657216;-36271296855 -46 27034514884657160;1241947549637 -48 27034514884657153;3227182065\
    725 -49 27034514880466944;-620682092487 -50 27034514880463360;-12287925249499 -52 27034514\
    880462912;5888961607741 -52 27034514880462856;1320711185309 -49 27034514880462849;32710173\
    445977 -52 27034514878369792;24918346133587 -52 27034514878365697;-1577396285783 -49 27034\
    513427169280;-8025852983915 -52 27034513427136576;-1808613145771 -48 27034513427136520;109\
    6007644271 -49 27034513422974976;-2840501135297 -51 27034513422942720;16756940353951 -52 2\
    7034513422942216;9747759924253 -51 27034513355866112;-8227834196833 -52 27034513355833856;\
    913662841617 -50 27034513355833408;-1473480156933 -52 27034513355833352;19557974207743 -5\
    1 27034513353736256;-25391451708463 -51 27034513288757248;11495440533089 -52 2703451328872\
    4992;-802737750827 -52 27034513288724544;-18179053276907 -52 27034513288724488;48680699522\
    39 -49 27034513286660096;14358759408745 -52 27034513286627392;3468454054459 -50 2703451328\
    6627336;-3891817178279 -51 27034513284530240;-8417217080727 -50 27034513091624960;-9284198\
    244275 -51 27034513091592704;1334176368367 -52 27034513091592256;-43575104030249 -52 27034\
    513091592200;-803472404317 -51 27034513087430656;14208635704907 -52 27034513087398400;1034\
    2355421651 -52 27034513087397952;-23126982042465 -50 27034513087397896;4435106836229 -50 2\
    7034513085333504;10461309447 -45 27034513085301248;-1697009096633 -50 27034513085300800;10\
    41017161183 -47 27034513085300744;9086803599515 -50 27034513083236352;-4675885065739 -51 2\
    7034513083204096;-325211225745 -51 27034513083203648;7541452868193 -51 27034513083203592;8\
    4757960707 -43 27034513079042048;-17901927420239 -52 27034513079009344;7423041479005 -50 2\
    7034513079009288;11635362829205 -51 27034513076944896;-10079672168027 -52 2703451307691264\
    0;-101749096211 -48 27034513076912192;13393131604259 -51 27034513076912136;-2715452559669 \
    -49 27034513020321792;5341366327669 -52 27034513020289536;-5837021287411 -51 2703451302028\
    9088;-10890968214189 -51 27034513020289032;1311283327073 -50 27034513018224640;24903808451\
    473 -52 27034513018191936;-10619525514167 -51 27034513018191880;9492273615573 -52 27034513\
    016094784;-64680927245 -50 27034513016094728;9352875801093 -49 27034513009836032;587924008\
    481 -51 27034513009803776;6544521515713 -52 27034513009803328;25278734186413 -52 270345130\
    09803272;415652307709 -52 27034513007706176;5540418570795 -52 27034513007706120;-986208095\
    651 -48 27034512953212928;-1202234751645 -51 27034512953180672;360558636117 -52 2703451295\
    3180224;-3045816279945 -50 27034512953180168;12264697783615 -51 27034512951115776;-1054129\
    6315461 -52 27034512951083072;49866401944237 -52 27034512951083016;8598921077987 -51 27034\
    512949018624;-6927133900813 -52 27034512948985920;7123924766717 -52 27034512948985864;-742\
    4349756527 -50 27034512942727168;-573941677067 -50 27034512942694912;-483146485569 -49 270\
    34512942694464;-2909015184125 -49 27034512942694408;-514372056365 -45 27034512940630016;-3\
    142399902061 -51 27034512940597312;-55229478339883 -52 27034512940597256;107112199299 -51 \
    27034512938532864;-2197392420989 -52 27034512938500160;10572676683715 -52 2703451293850010\
    4;-9002992186869 -51 27034512823189504;-26374809941397 -52 27034512823157248;318072606278\
    7 -50 27034512823156800;41984152325801 -52 27034512823156744;-11054157564559 -51 270345128\
    18995200;19785506518011 -52 27034512818962944;-726886352521 -49 27034512818962496;-3958760\
    8740017 -52 27034512818962440;4627734271439 -50 27034512816898048;3421521604463 -50 270345\
    12816865792;-25567978919 -51 27034512816865344;-6751732895623 -52 27034512816865288;-17179\
    04102107 -48 27034512814800896;13585776838801 -52 27034512814768640;170393702483 -46 27034\
    512814768192;-35719095211529 -52 27034512814768136;2821766552035 -50 27034512810606592;110\
    3738309099 -50 27034512810574336;1280508047891 -49 27034512810573888;-18312375290831 -52 2\
    7034512810573832;-9231015170559 -51 27034512808509440;6027717416917 -52 27034512808477184;\
    951222415769 -49 27034512808476736;22819728682523 -51 27034512808476680;759344768691 -47 2\
    7034512806412288;-18331414359737 -52 27034512806380032;16336957443793 -52 2703451280637958\
    4;-44379703800935 -52 27034512806379528;-25178771413211 -51 27034512804315136;-16573420178\
    1 -49 27034512804282880;-1205032623377 -50 27034512804282432;-12430806621299 -51 270345128\
    04282376;1393071934269 -49 27034512802217984;-8720018608359 -52 27034512802185280;-2166051\
    4643167 -52 27034512802185224;8571205488131 -51 27034512800120832;-4140550364059 -52 27034\
    512800088576;-300865044117 -52 27034512800088128;21192857371039 -52 27034512800088072;3221\
    648986795 -50 27034506917609472;-3067721374169 -52 27034506917577216;-806203716545 -52 270\
    34506917576768;4422951320997 -50 27034506917576705;-22253329118283 -52 27034506913382912;-\
    1713808706689 -52 27034506913382408;13067644767401 -52 27034506911285760;199931680201 -46 \
    27034506911285312;19500574953623 -51 27034506582065152;-2607864157657 -51 2703450658203648\
    0;-12383326885323 -51 27034506582032896;2963869684487 -52 27034506582032448;4662583903445 \
    -51 27034506582032392;-862092972397 -49 27034506582032385;-1432524454651 -51 2703450657784\
    2176;1281407018219 -49 27034506577838592;-2992534303377 -51 27034506577838144;-66413223797\
    7 -48 27034506577838088;-7903736316363 -50 27034506577838081;2297095517807 -50 27034506575\
    773696;-9232499578857 -52 27034506575741440;5612771939747 -52 27034506575740992;-857589123\
    8867 -52 27034506575740936;3410766740699 -51 27034506575740929;1125291625711 -49 270345065\
    73647872;6530095702611 -52 27034506573644288;3281576688205 -51 27034506573643784;-31533010\
    78325 -51 27034506573643777;-6065718256271 -51 27034506565287936;3040266604927 -51 2703450\
    6565259264;1095414122691 -49 27034506565255680;1397493756551 -51 27034506565255176;-302523\
    5417675 -51 27034506565255169;5830373742997 -50 27034506514927616;-139067234761 -49 270345\
    06514924032;822683658123 -48 27034506514923528;2611120423765 -51 27034506514923521;1217429\
    523047 -48 27034506510733312;-15683850124833 -52 27034506510729728;-7356997167521 -50 2703\
    4506510729224;2525604749229 -49 27034506510729217;-441222189841 -50 27034506508664832;-790\
    57613517 -46 27034506508632576;27725384886291 -52 27034506508632072;2215472785723 -50 2703\
    4506508632065;-6931573379111 -50 27034506506567680;126366788313 -48 27034506506539008;-608\
    49743203 -45 27034506506535424;-1835602715395 -52 27034506506534920;-240080762963 -50 2703\
    4506506534913;5265451581109 -51 27034506502344704;10674745805927 -51 27034506502340609;-12\
    031080963363 -51 27034506498179072;-50489547917 -44 27034506498150400;-8054320125289 -52 2\
    7034506498146816;-11318667230605 -52 27034506498146312;-13701163030913 -49 270345064981463\
    05;17700343397841 -51 27034506496053248;912205667193 -51 27034506496049664;-4683761005975 \
    -50 27034506496049160;9524715815949 -51 27034506496049153;-9738946847453 -51 2703450638073\
    8560;-4187564544325 -50 27034506380709888;-1096975998491 -51 27034506380706304;-1584604085\
    9271 -52 27034506380705856;206146513625 -49 27034506380705800;265358218171 -50 27034506380\
    705793;-3486431814345 -50 27034506376512000;4290866056541 -50 27034506376511552;1258076554\
    215 -51 27034506376511496;2789833098091 -52 27034506374414848;419689683645 -51 27034506374\
    414400;-8835626481135 -52 27034506374414344;-2155759458811 -51 27034506372349952;575322613\
    273 -50 27034506372321280;6706976684583 -51 27034506372317696;-7018418658867 -51 270345063\
    72317248;325136266629 -48 27034506372317192;1507837215339 -50 27034506372317185;5555531208\
    777 -51 27034506368155648;-1158094032331 -49 27034506368126976;407969002641 -48 2703450636\
    8123392;24744617184507 -52 27034506368122944;-404038051451 -45 27034506368122881;259695926\
    6153 -52 27034506366026240;1210684746133 -52 27034506366025736;-4377425256169 -51 27034506\
    363961344;4192405795313 -51 27034506363932672;11405229714237 -52 27034506363929088;-232581\
    6222879 -50 27034506363928584;388783062813 -47 27034506363928577;-12958826698245 -51 27034\
    506361864192;-5556497762551 -51 27034506361835520;819659608351 -50 27034506361831936;36809\
    14988883 -50 27034506361831432;-25768524284895 -51 27034506361831425;-192638926725 -50 270\
    34506357637632;-11988980290143 -52 27034506357637128;10737855336493 -51 27034506313601024;\
    -3839769778845 -52 27034506313597440;1216055540259 -52 27034506313596936;-983817402873 -5\
    0 27034506313596929;1133077445043 -49 27034506307338240;2776994712903 -52 2703450630730598\
    4;1881472937321 -51 27034506307305536;3495953243697 -51 27034506307305480;6665592968753 -5\
    1 27034506307305473;3598574233525 -50 27034506296852480;-2989027669965 -51 270345062968238\
    08;1686972767467 -52 27034506296820224;-3359136739285 -51 27034506296819720;-491352981782\
    3 -51 27034506296819713;16139443833709 -51 27034506294755328;2442159598347 -51 27034506294\
    726656;981430982183 -51 27034506294723072;-3275546223821 -51 27034506294722568;-3849915473\
    699 -51 27034506294722561;-967995605165 -51 27034506290561024;1952771308693 -51 2703450629\
    0532352;1158049248211 -51 27034506290528768;-8779695133979 -52 27034506290528264;-24167791\
    5143 -49 27034506290528257;-233684684663 -50 27034506288435200;-2517386766245 -51 27034506\
    288431105;592548276365 -49 27034504770097152;-2793967215017 -51 27034504770093568;24954935\
    468931 -52 27034504770093120;-2257119338535 -51 27034504765902848;3808987535641 -51 270345\
    04765899264;-2964779374385 -52 27034504765898760;-32640094707 -51 27034504763805696;-30416\
    79231677 -51 27034504763802112;-9404141047447 -51 27034504763801664;-8165673339731 -49 270\
    34504434581504;-18692802620895 -50 27034504434552832;-36526258162421 -52 27034504434549248\
    \x3b746553867991 -52 27034504434548800;-11246173362077 -52 27034504434548744;-71210876594\
    5 -48 27034504430387200;-2386515593857 -50 27034504430358528;3121744070319 -52 27034504430\
    354944;-1176445258997 -49 27034504430354496;3419587663227 -49 27034504430354440;5663337538\
    289 -51 27034504428290048;1291277837413 -50 27034504428261376;18038597905817 -52 270345044\
    28257792;-19798319344583 -52 27034504428257344;-38648132493275 -52 27034504428257288;37986\
    66056385 -51 27034504426160640;-1986060594493 -51 27034504426160136;-41049807921 -50 27034\
    504417772032;15323474846237 -52 27034504417771528;-6668548045631 -51 27034504367472640;-30\
    76391733911 -51 27034504367440384;-24851703744265 -52 27034504367439880;3426489849233 -51 \
    27034504363278336;5975906581583 -52 27034504363246080;17559196536299 -51 27034504363245576\
    \x3b-5796273137751 -51 27034504361181184;2235750961869 -50 27034504361152512;88225619399 -\
    52 27034504361148928;-1940767555095 -50 27034504361148480;6028426243213 -50 27034504361148\
    424;152414946135 -46 27034504359084032;5275609549577 -51 27034504359055360;-3335176914055 \
    -50 27034504359051776;11617032771023 -51 27034504359051328;-16439329568913 -52 27034504359\
    051272;-809235480039 -50 27034504354861056;214196321591 -48 27034504354856968;-50746820411\
    9 -51 27034504350695424;-8484006874831 -51 27034504350666752"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-3943572910671 -51 2703450435\
    0663168;5607638670507 -51 27034504350662720;-22358662834079 -51 27034504350662664;-1349137\
    89257 -49 27034504348598272;-1422884030939 -52 27034504348566016;22280350083331 -52 270345\
    04348565512;-1003360185233 -48 27034504233254912;-37523178233341 -51 27034504233226240;-14\
    33181320323 -49 27034504233222656;-20682208254345 -52 27034504233222208;-3635268733307 -5\
    1 27034504233222152;-7540918447127 -51 27034504229060608;-13391841125847 -51 2703450422903\
    1936;-1300545443051 -50 27034504229028352;7331961814977 -51 27034504229027904;130265672559\
    33 -52 27034504229027848;3008435317815 -49 27034504226963456;-13605906750493 -51 270345042\
    26934784;2258980432173 -50 27034504226931200;-3698960099057 -52 27034504226930752;-4081803\
    922933 -52 27034504226930696;-4543066611489 -49 27034504224866304;15093980296487 -51 27034\
    504224837632;1374065471123 -51 27034504224834048;950707612121 -47 27034504224833600;142738\
    22448529 -51 27034504224833544;5640421707123 -50 27034504220672000;-1496417915827 -49 2703\
    4504220643328;-34895315429 -48 27034504220639744;1270117627891 -49 27034504220639296;20299\
    82404503 -50 27034504220639240;3361065707315 -51 27034504218546176;-10415484810779 -52 270\
    34504218542592;-74103053641 -46 27034504218542088;-11675576088647 -51 27034504216477696;59\
    7878322899 -49 27034504216449024;-154974133103 -46 27034504216445440;-1566921123549 -50 27\
    034504216444992;-5434057456821 -51 27034504216444936;2554936994841 -51 27034504214380544;1\
    2257713895433 -51 27034504214351872;-13090370182043 -52 27034504214348288;4783292961727 -5\
    0 27034504214347840"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 539).take 389) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.rows).drop 27).take 389 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 27 389
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 14733).take 295) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows).drop 397).take 295 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 397 295 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 684
    (certificateNumeral% "702911799805585668471426781198161185378917207469998657998359700315568\
    9688293401384645134454028425112654267170982149411321791500212738376256069245327995612366\
    2187983549242528194899559724917550645603170953614586892490440177081585193078880183763505\
    23926058861044202240940970720526963907846205743031447231504405")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 539).take 389)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 14733).take 295) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029
end
end

/- ENReplay.Coefficients.Merge02Part0240Slice030 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-26155856702209 -52 27034504214347784\
    \x3b1119173382069 -48 27034504210186240;1707466550453 -48 27034504210157568;-31391012025 -\
    45 27034504210153984;3136020761321 -49 27034504210153536;-14502808334813 -52 2703450421015\
    3480;997974324773 -49 27034497987904000;-12394951976403 -51 27034497987903552;121076232784\
    27 -52 27034497983709248;6166724222699 -52 27034497975320640;2172745720445 -51 27034497782\
    415360;-246242919881 -47 27034497782386688;-95953847619 -48 27034497782383104;-70185858006\
    5 -48 27034497782382656;1806583336867 -50 27034497778188352;-5587247517285 -51 27034497774\
    026752;-3685360518565 -51 27034497773998080;1989451150499 -51 27034497773994496;-436238424\
    8853 -51 27034497773994048;5749933519397 -52 27034497769832448;2490359530525 -51 270344977\
    69803776;1200019052925 -49 27034497769799744;6286396157229 -51 27034497767703040;193111943\
    6201 -52 27034497767702592;-4088382827183 -51 27034497719472128;792193433753 -49 270344977\
    19468544;-7989999471257 -52 27034497719468096;-8839981421473 -52 27034497717370944;-644734\
    6270287 -52 27034497706917888;-6170841023799 -52 27034497706889216;-939273993635 -52 27034\
    497706885184;4835100161483 -51 27034497700626432;4682130642055 -52 27034497700597760;-6987\
    563298487 -51 27034497700594176;939114071131 -51 27034497700593728;4777976022519 -52 27034\
    497698500608;1061202464639 -48 27034378269884424;1402248229075 -49 27034378068561920;43395\
    51933273 -51 27034378068558336;-51833810517 -50 27034378068557888;24863132184903 -52 27034\
    378068557832;-327473942491 -50 27034378068557825;-3994414912057 -52 27034378064364032;-412\
    03679179 -43 27034378064363528;2409665587357 -49 27034378062266880;1077694236979 -48 27034\
    378062266432;4955176296855 -52 27034378062266376;-782491055 -43 27034378001453056;-3071866\
    942107 -52 27034378001449472;1459328661147 -48 27034378001448968;1658624252921 -51 2703437\
    8001448961;-16912961732319 -51 27034377995161600;9924784677397 -51 27034377995158016;68300\
    53374241 -50 27034377995157568;-11590506093619 -51 27034377995157512;-3479791922293 -51 27\
    034377995157505;2972493391983 -50 27034377993064448;15831389737099 -51 27034377993060353;-\
    4973779129573 -51 27034377800126464;-1523246075805 -52 27034377800122880;-39799017880023 -\
    52 27034377800122376;-6327122282095 -50 27034377800122369;-2300942053125 -51 2703437779383\
    1424;-10985991675757 -52 27034377793830976;3337248981483 -52 27034377793830920;14232672860\
    509 -51 27034377791737856;9297333637879 -51 27034377791733768;8476507751225 -51 2703437779\
    1733761;-1000133110459 -50 27034377785442312;-10378753002045 -51 27034377733017600;-398842\
    7054273 -50 27034377733014016;30486761225521 -51 27034377733013512;-6620283353303 -51 2703\
    4377733013505;15298288509243 -51 27034377726726144;-317580513195 -52 27034377726722560;190\
    01808327115 -52 27034377726722112;64068952574079 -52 27034377726722056;1443003121027 -49 2\
    7034377726722049;-2067126094015 -51 27034377724628992;1432342909169 -52 27034377724625408;\
    -158511744517 -52 27034377724624904;29446549572939 -51 27034377724624897;-18832731225529 -\
    51 27034377718337536;-1352712686501 -50 27034377718333952;-43200978964819 -52 270343777183\
    33448;-5018674213843 -50 27034377718333441;60150196545 -48 27034377716240384;215789173985\
    5 -51 27034377716236800;200184149999 -51 27034377716236296;-5057654571097 -51 270343777162\
    36289;1308238814747 -49 27034377598799872;7467115964403 -52 27034377598796288;321067790383\
    9 -49 27034377598795840;6581366691755 -51 27034377598795784;4713696857529 -51 270343775987\
    95777;-18140115465719 -51 27034377594605568;-14550580503615 -52 27034377594601984;25230669\
    564743 -52 27034377594601536;-2365070988665 -52 27034377594601480;-1771493935411 -49 27034\
    377594601473;59475880289 -47 27034377592508416;19051768146177 -52 27034377592504832;-53317\
    05020361 -52 27034377592504384;1970469138137 -52 27034377592504328;9233454762145 -51 27034\
    377592504321;34971727073331 -51 27034377590411264;11531211464131 -52 27034377590407680;291\
    6624281077 -52 27034377590407232;20690247828049 -52 27034377590407176;7116225628259 -49 27\
    034377590407169;1860757292499 -48 27034377584119808;-62476167321 -52 27034377584116224;-24\
    30510023091 -51 27034377584115776;-27638806286151 -52 27034377584115720;-11661855710219 -5\
    1 27034377584115713;4769496713193 -50 27034377582022656;3652345924609 -52 2703437758201907\
    2;42442082647841 -52 27034377582018624;-10316408271041 -52 27034377582018568;-125866019628\
    07 -50 27034377582018561;-7356658117187 -51 27034377579925504;-22589438215197 -52 27034377\
    579921920;-7672635065609 -50 27034377579921416;-1217204683109 -51 27034377579921409;-20317\
    96333305 -50 27034377577828352;-2093365235413 -50 27034377577824768;752794043911 -50 27034\
    377577824320;8006101467887 -51 27034377577824264;6562587354177 -51 27034377577824257;-2360\
    006336625 -50 27034377531691008;-2636654833857 -51 27034377531687424;-728709505479 -49 270\
    34377531686920;-5192377146549 -51 27034377531686913;-8289548725645 -51 27034377525395968;3\
    882195395077 -51 27034377525395520;3099049352053 -51 27034377525395464;-1002747376131 -48 \
    27034377523302400;8451142764401 -51 27034377523298816;40597195477095 -52 27034377523298312\
    \x3b5295564240927 -51 27034377523298305;-10309536000305 -52 27034377517007360;-1605201453\
    5 -49 27034377517006856;-3529185382081 -51 27034377514913792;2024579256661 -52 27034377514\
    910208;-28400314317793 -52 27034377514909704;6257646699695 -51 27034377514909697;255707875\
    303 -50 27034377510719488;-1740492054905 -51 27034377510715904;-4181292390673 -52 27034377\
    510715456;831244864003 -51 27034377510715400;6255981938667 -49 27034377510715393;-67779059\
    94167 -52 27034377508618752;15607260041123 -52 27034377508618248;2111724774149 -50 2703437\
    7464582144;-1080348925193 -51 27034377464578560;30968204171575 -52 27034377464578056;-2711\
    88021033 -50 27034377464578049;-10256254024521 -51 27034377458290688;-8790031583381 -52 27\
    034377458287104;9199293450657 -51 27034377458286656;34703323867751 -52 27034377458286600;5\
    62395179103 -50 27034377458286593;-10600346891531 -50 27034377456193536;6355390049393 -51 \
    27034377456189448;-3764892313549 -51 27034377456189441;5418365559677 -50 27034377449902080\
    \x3b9894655999385 -52 27034377449897992;-4691074020647 -51 27034377449897985;297884020043\
    7 -51 27034377447804928;-2022739895197 -52 27034377447801344;-68706435912155 -52 270343774\
    47800840;-1796851964141 -50 27034377447800833;19053852528093 -51 27034377443610624;4411780\
    890891 -52 27034377443607040;-1104474220679 -49 27034377443606592;-5615893808159 -52 27034\
    377443606536;2009209639067 -50 27034377443606529;423489241437 -47 27034377441513472;-46139\
    88431861 -52 27034377441509888;7110514434817 -51 27034377441509384;-1438702939715 -49 2703\
    4377441509377;8864811867995 -51 27034377439416320;-885477419671 -49 27034377439412232;6009\
    884454653 -50 27034377439412225;-984089653025 -50 27034375853965824;14398777237863 -52 270\
    34375853965320;-5074664726943 -52 27034375585562624;-18694301854645 -52 27034375585530368;\
    5189821655631 -51 27034375585529864;901623735967 -50 27034375577141760;6463625196177 -51 2\
    7034375577141256;2941170274339 -51 27034375570850304;-5350760424289 -52 27034375570849800;\
    1172788635545 -50 27034375568753152;5540418570795 -52 27034375568752648;-8025852983915 -5\
    2 27034375451344896;360558636117 -52 27034375451312640;-2848197025869 -49 2703437545131219\
    2;3206748821477 -52 27034375447118336;10364761819805 -52 27034375447117832;-1202234751645 \
    -51 27034375445021184;-803757228227 -51 27034375445020736;15777807864007 -52 2703437544295\
    6288;11671045078497 -52 27034375442924032;1149468036855 -51 27034375442923584;282742791542\
    71 -52 27034375442923528;6929053227203 -51 27034375436664832;160704426163 -47 270343754366\
    32576;-10536870468253 -52 27034375436632128;884556217841 -52 27034375436632072;10881308677\
    453 -52 27034375434567680;-2461915469723 -52 27034375434535424;-20902224122561 -52 2703437\
    5434534976;-2598107075353 -50 27034375434534920;1233120968015 -52 27034375432470528;-26446\
    9300793 -47 27034375432438272;-1193669303249 -51 27034375432437768;-2840501135297 -51 2703\
    4375430373376;-2197392420989 -52 27034375430341120;4973097093619 -51 27034375430340672;131\
    3838438987 -49 27034375384203776;4223027190815 -52 27034375384203272;2385885900045 -52 270\
    34375375815168;-5591100141049 -52 27034375375814664;1389450132127 -52 27034375367458816;-1\
    1175022187495 -52 27034375367426560;-10478500255185 -52 27034375367426056;9364017368733 -5\
    1 27034375363264512;-3340622528335 -52 27034375363232256;-2357979194319 -49 27034375363231\
    808;-3215708127069 -50 27034375363231752;111243715261 -50 27034375361135104;-205305226945\
    7 -52 27034375361134600;15477125880859 -52 27034373974917128;8261674114793 -50 27034373773\
    594624;-20070219517273 -52 27034373773590592;9759210303311 -52 27034373773590536;-78788328\
    9179 -51 27034373773590529;27181340362741 -51 27034373769428992;15109109373191 -51 2703437\
    3769396232;257417858993 -45 27034373769396225;1053276755091 -52 27034373767299136;86191197\
    9845 -49 27034373767299080;2560571604761 -50 27034373706485760;15159118607737 -50 27034373\
    706481672;5035710853743 -51 27034373706481665;3050123620463 -51 27034373700222976;-1949887\
    990303 -50 27034373700194304;44370358650093 -52 27034373700190272;-25684183038287 -52 2703\
    4373700190216;-27173219236651 -51 27034373700190209;9825407417333 -51 27034373698125824;-4\
    648522586153 -51 27034373698097152;30334694781853 -51 27034373698093057;1439749936795 -49 \
    27034373505159168;-8809961887977 -51 27034373505155080;11642107969695 -51 2703437350515507\
    3;14322056600441 -50 27034373498896384;5875314081577 -51 27034373498863680;-569292180939 -\
    52 27034373498863624;2972837989727 -50 27034373498863617;-1930528395391 -51 27034373496799\
    232;-445968525007 -47 27034373496770560;-19301671664013 -51 27034373496766472;-41402831588\
    85 -48 27034373496766465;15857615423677 -50 27034373490507776;2186977811829 -51 2703437349\
    0475016;53212241423943 -52 27034373490475009;-8848484054903 -51 27034373438050304;75269612\
    3125 -46 27034373438046216;-1136634153459 -49 27034373438046209;5041534649811 -50 27034373\
    431787520;10448944539569 -50 27034373431758848;3818299786203 -52 27034373431754816;-236631\
    95665987 -52 27034373431754760;2545079327619 -51 27034373431754753;1529598873185 -50 27034\
    373429690368;386702899063 -51 27034373429661696;13130498269867 -52 27034373429657608;52728\
    14042833 -50 27034373429657601;2526226527115 -50 27034373423398912;-10407060670801 -51 270\
    34373423370240;-11129737896597 -50 27034373423366152;144929706893 -45 27034373423366145;14\
    14690186519 -49 27034373421301760;35690721939 -47 27034373421273088;766729271705 -49 27034\
    373421269000;16180917477247 -51 27034373421268993;522340880195 -46 27034373303832576;27965\
    73903909 -52 27034373303828544;22960177389073 -51 27034373303828488;5649996908845 -50 2703\
    4373303828481;2409465267305 -49 27034373299666944;6713041287935 -51 27034373299638272;-161\
    40411386647 -52 27034373299634240;7079666336981 -52 27034373299634184;-22053893573015 -51 \
    27034373299634177;730905994781 -46 27034373297541120;31196833115985 -52 27034373297537088;\
    2330957202139 -51 27034373297537032;1004467720641 -51 27034373297537025;760149993211 -49 2\
    7034373295472640;-4549315305631 -49 27034373295443968;43925548080967 -51 27034373295439936\
    \x3b7727425695341 -51 27034373295439880;-32982695518829 -51 27034373295439873;116152539552\
    1 -47 27034373289181184;636106604751 -49 27034373289152512;3322857702455 -49 2703437328914\
    8480;7709852591299 -52 27034373289148424;-119891850071 -43 27034373289148417;-75041768246\
    1 -49 27034373287084032;228622079363 -47 27034373287055360;-9019073217915 -52 270343732870\
    51328;-17345665948699 -51 27034373287051272;8179492959561 -49 27034373287051265;6199103544\
    3679 -52 27034373284986880;-6927163877813 -50 27034373284958208;999441046433 -49 270343732\
    84954120;14376148412381 -52 27034373284954113;-407330885873 -50 27034373282861056;-1985606\
    6729357 -52 27034373282857024;-14058524312237 -52 27034373282856968;15424391416109 -51 270\
    34373282856961;-1542900081937 -50 27034373169614848;49275051967927 -52 27034373169610760;1\
    648024096215 -50 27034373169610753;-91687749119 -51 27034373163352064;-2749102717857 -51 2\
    7034373163323392;882726797725 -48 27034373163319360;6070834463983 -52 27034373163319304;16\
    303681532165 -51 27034373163319297;2440547661429 -51 27034373161254912;-1395838918129 -50 \
    27034373161226240;79834242373 -44 27034373161222152;-7715803981427 -49 27034373161222145;2\
    944467516737 -51 27034373154963456;5878075232889 -50 27034373154934784;-25692173964641 -5\
    2 27034373154930696;8242534370425 -50 27034373154930689;-2178542036769 -50 270343731528663\
    04;-6785115861593 -50 27034373152837632;1643474722089 -51 27034373152833544;-2740149941 -3\
    9 27034373152833537;19190263986075 -51 27034373148672000;639794028629 -48 2703437314864332\
    8;-32606166998979 -52 27034373148639296;-276904684387 -50 27034373148639240;-222417677393\
    7 -48 27034373148639233;33643037552813 -52 27034373144477696;-3820220385543 -50 2703437314\
    4449024;-322460055821 -50 27034373144444936;54164985604903 -52 27034373144444929;417584238\
    5463 -49 27034371558998024;6389647050823 -51 27034371282173960;-10126730414781 -52 2703437\
    1147956288;-33753440726661 -52 27034371147956232;-12892154998245 -52 27034360821580288;960\
    73216052653 -52 27034360821579840;7851199356099 -49 27034360821579777;3315974842083 -52 27\
    034360813195264;1018642761217 -49 27034360813191169;8615195900929 -52 27034360553177088;-2\
    0864457097419 -51 27034360553148416;-11874498772401 -52 27034360553144832;4662583903445 -5\
    1 27034360553144384;-15767102844703 -50 27034360553144321;-1055557474413 -52 2703436054895\
    0528;-8575891238867 -52 27034360548950080;-815665920397 -51 27034360544759808;653009570261\
    1 -52 27034360544756224;3281576688205 -51 27034360544755776;1251856163061 -48 270343605447\
    55713;12946138561063 -52 27034360536371200;1095414122691 -49 27034360536367616;13974937565\
    51 -51 27034360536367168;6080131640897 -52 27034360536367105;10081583200145 -51 2703436041\
    8930688;-139067234761 -49 27034360418927104;16911090795257 -52 27034360418926656;162870318\
    88437 -52 27034360418926600;6713070681835 -51 27034360418926593;-163096787 -51 27034360414\
    765056;-7018418658867 -51 27034360414736384;-79057613517 -46 27034360414732800;37725844647\
    85 -50 27034360414732352;7549636699945 -51 27034360414732296;10156677874409 -52 2703436041\
    0570752;-40369134363199 -52 27034360410542080;-60849743203 -45 27034360410538496;464524240\
    5403 -52 27034360410538048;-26188565074963 -51 27034360410537992;-380491731683 -46 2703436\
    0410537985;407969002641 -48 27034360404247040;32885216282621 -52 27034360404246592;-801953\
    3083131 -51 27034360404246529;-12611771653997 -52 27034360402182144;10354738541569 -51 270\
    34360402153472;-8054320125289 -52 27034360402149888;-11318667230605 -52 27034360402149440;\
    5738843592957 -52 27034360402149377;6141702778253 -52 27034360397959168;912205667193 -51 2\
    7034360397955584;-4683761005975 -50 27034360397955136;-3402826088483 -51 27034360397955073\
    \x3b-12350629871391 -52 27034360343461888;-7584120169039 -52 27034360343433216;33535698906\
    85 -50 27034360343429632;17259997561701 -51 27034360343429184;5525939016497 -50 2703436034\
    3429128;9541863476703 -52 27034360343429121;-377675404891 -51 27034360335073280;-157459102\
    1203 -49 27034360335044608;11405229714237 -52 27034360335041024;-2325816222879 -50 2703436\
    0335040576;-862063379247 -51 27034360335040513;2596959266153 -52 27034360330878976;-290310\
    6647491 -52 27034360330850304;819659608351 -50 27034360330846720;3680914988883 -50 2703436\
    0330846272;-4739487085443 -52 27034360330846209;-192638926725 -50 27034360328749568;-11988\
    980290143 -52 27034360328749120;-2044235526111 -50 27034360284741632;5725226651809 -52 270\
    34360284712960;-3839769778845 -52 27034360284709376;-6336398082771 -51 27034360284708928;-\
    938120867905 -51 27034360284708872;8959036431011 -50 27034360284708865;1636060244823 -52 2\
    7034360280547328;-664132237977 -48 27034360280518656;215503525311 -51 27034360280515072;80\
    77496921997 -52 27034360280514624;24015634833295 -52 27034360280514568;2345987662281 -52 2\
    7034360278417920;-1039438911 -48 27034360278417472;-10248970252195 -51 27034360278417409;-\
    3067721374169 -52 27034360276353024;-17344183131523 -52 27034360276324352;867516537829 -4\
    9 27034360276320320;-3311349928163 -51 27034360276320264;-7698894227369 -52 27034360276320\
    257;-15683850124833 -52 27034360270061568;-1562384551181 -49 27034360270032896;-9065143937\
    281 -52 27034360270028864;-1384904717689 -51 27034360270028808;-166937316081 -48 270343602\
    70028801;-22253329118283 -52 27034360267964416;-7335909086715 -51 27034360267935744;168697\
    2767467 -52 27034360267932160;-3359136739285 -51 27034360267931712;-7819849766131 -51 2703\
    4360267931649;3545183907873 -52 27034360263770112;-5105583155319 -52 27034360263741440;981\
    430982183 -51 27034360263737856;-3275546223821 -51 27034360263737408;-23322775135041 -52 2\
    7034360263737345;-1333955603383 -52 27034360261672960;-3458339159595 -51 27034360261644288\
    \x3b1158049248211 -51 27034360261640704;-8779695133979 -52 27034360261640256;-40818748269\
    9 -50 27034360261640193;13067644767401 -52 27034360259575808;104372309221 -49 270343602595\
    47136;10699603516839 -52 27034360259543041;-1180404044017 -49 27034356258177536;3536516165\
    2855 -51 27034356258177025;-31977356505 -43 27034356253983232"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "107859122717 -49 27034356253\
    982721;120103858863 -52 27034356249792512;699548050995 -48 27034356249788417;-793115461209\
    3 -52 27034356241432576;-8704898528579 -52 27034356241403904;-25878351869433 -52 270343562\
    41399809;-7297293123285 -52 27034356115603456;-4227715462475 -52 27034356115574784;-600144\
    482119 -51 27034356115570752;-28349908580927 -51 27034356115570696;3203624025585 -50 27034\
    356115570689;19423042005533 -52 27034356109279296;18365288972147 -52 27034356109279233;-93\
    2403126099 -49 27034356107214848;3097572113007 -50 27034356107186176;164491770371 -51 2703\
    4356107182592;16808909363259 -51 27034356107182088;-18734568289183 -52 27034356107182081;7\
    026566876027 -51 27034356102988288;4527690386535 -52 27034356102987777;5962073211155 -51 2\
    7034355985580032;-958491351801 -50 27034355985547776;1966361075863 -50 27034355985547328;7\
    059314471425 -52 27034355985547272;-12477750811657 -51 27034355985547265;5079693787353 -5\
    2 27034355983450176;-2377745597563 -52 27034355983450113;-657607390701 -50 270343559729971\
    20;-7879898648279 -52 27034355972968448;7696448559909 -49 27034355972964864;-2490678003885\
    1 -51 27034355972964360;18262039501689 -51 27034355972964353;1588251420055 -52 27034355968\
    802816;29721206213635 -52 27034355968774144;-559487744633 -52 27034355968770560;-135019645\
    2169 -51 27034355968770056;2381229136857 -50 27034355968770049;11732098919619 -52 27034355\
    964579840;2340607982421 -52 27034355964575745;4982563082407 -52 27034309344887296;11364903\
    84023 -51 27034309344886792;21054254235575 -52 27034309344886785;5681517847603 -52 2703430\
    9342789696;33685465425 -46 27034309275680832"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice002.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 928).take 436) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0480Slice002.rows).drop 416).take 436 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 416 436
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 15028).take 192) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows).drop 180).take 192 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 180 192 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 628
    (certificateNumeral% "344898047525766929737792446206707164009947616571139622381902822611313\
    7945725893461524564907473048321570309703255386800831259814641921386428262577999744178022\
    6796823340177127099883942747537006226331593757139006711622159490988328595186251677444950\
    07532349954681098304952422347657256")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 928).take 436)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 15028).take 192) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-10404442252669 -52 27034309275680776\
    \x3b696300222979 -50 27034309275680769;13077807170177 -51 27034309273583617;155010995863 -\
    48 27034308812210688;4067006651647 -50 27034308812210184;6058949525861 -51 270343088122101\
    77;2347623317447 -52 27034308805919232;3822906866535 -52 27034308805918784;-5940563775757 \
    -52 27034308805918728;-1622775647431 -51 27034308805918721;-4505138166731 -52 270343088038\
    22080;17644511022011 -52 27034308803821576;4923748152489 -50 27034308803821569;4935398503\
    7 -46 27034308791238720;-6131615385817 -52 27034308791238664;7759428395597 -48 27034308791\
    238657;1991593602333 -50 27034308789142016;388846707289 -47 27034308789141512;305774203229\
    91 -51 27034308789141505;-4098158800221 -51 27034308738813952;11965707182771 -51 270343087\
    38809920;11008908617197 -50 27034308738809864;12530219342245 -51 27034308738809857;3461744\
    251181 -50 27034308736716800;1869097151387 -51 27034308736712712;-2873731521989 -50 270343\
    08736712705;-5310523112685 -51 27034308728324104;310832524865 -51 27034308728324097;852089\
    6590687 -50 27034308722036736;674386202167 -52 27034308722033152;2722900096729 -49 2703430\
    8722032648;-519413006737 -46 27034308722032641;49962081010947 -52 27034308719939584;-14343\
    49112921 -50 27034308719935496;39155546997259 -52 27034308719935489;-2668884519511 -52 270\
    34292165018112;8829757960699 -52 27034292165017664;3075364785671 -49 27034292165017601;744\
    2860822851 -52 27034292162920512;6074927681539 -52 27034292097909248;-7544554649581 -52 27\
    034292097908800;7094077295071 -50 27034292097908737;1735559496691 -50 27034292095811648;-1\
    362338116773 -51 27034292095811585;3541923892685 -50 27034292093714433;-15831861724869 -5\
    2 27034291632341504;9956461248643 -52 27034291632341056;6172823951489 -50 2703429163234099\
    3;416849346159 -52 27034291628147200;-10364140498229 -52 27034291628146752;24888000330485 \
    -51 27034291628146689;-927836095497 -52 27034291626050048;6996967176207 -52 27034291626049\
    600;-1649832750749 -51 27034291626049537;-30465156525 -44 27034291623952896;-343329386665 \
    -51 27034291623952448;2727113945005 -51 27034291623952385;2277467237849 -51 27034291611369\
    536;-373552207025 -50 27034291611369473;343676628427 -52 27034291609272832;-3367861811945 \
    -52 27034291609272384;-3633034863839 -52 27034291609272321;18648799310067 -51 270342915610\
    41920;-37961525289381 -52 27034291561038336;-19851396654869 -52 27034291561037888;21423436\
    708947 -51 27034291561037825;2745799194817 -50 27034291558944768;2459803898665 -49 2703429\
    1558940736;4384853033993 -52 27034291558940673;10893797512699 -51 27034291556847616;131304\
    98269867 -52 27034291556843584;-2299600487025 -51 27034291556843521;-509966071141 -50 2703\
    4291548454976;-910506878043 -49 27034291548454913;1130404394685 -49 27034291542167552;5316\
    177084033 -51 27034291542163968;-622868659369 -48 27034291542163520;-53690906634747 -52 27\
    034291542163457;-1108392760079 -49 27034291540070400;766729271705 -49 27034291540066368;81\
    94742870383 -52 27034291540066305;2550260467769 -50 27034282975297544;-2952416149669 -51 2\
    7034282969006144;-6033202817353 -52 27034282969006081;120677758779203 -52 2703428295852032\
    8;-22388793272961 -51 27034282952228872;6759968260047 -52 27034215061127176;5331520387559 \
    -52 27034214658474048;10853771121085 -51 27034214658473992;-27727563969565 -52 27034214654\
    279688;-5059895842057 -52 27034214652182592;-505244118625 -48 27034214652182536;-704314713\
    4127 -50 27034214647988232;4622773712933 -52 27034214645891136;4955176296855 -52 270342146\
    45891080;-6891803316757 -52 27034214591365128;5918790919679 -52 27034214578782272;57017889\
    32913 -52 27034214578782216;1389307924903 -47 27034214524256264;6742324955733 -51 27034214\
    511673408;15470423302627 -51 27034214511673352;12366578603139 -51 27034214509576200;-24617\
    877649467 -52 27034214255820808;135695736055 -50 27034214249529408;-26980599241853 -52 270\
    34214249529352;-1838023992457 -49 27034214243237952;-13585193152643 -52 27034214243237896;\
    263717974107 -49 27034214241140744;21410733487277 -51 27034214239043592;-1843443722881 -5\
    2 27034214232752136;-1000133110459 -50 27034214230654984;18188594964729 -52 27034210222997\
    568;1068467637933 -51 27034210222997512;2327887675577 -51 27034210214609408;4828179939250\
    5 -52 27034210214608904;6592987050667 -51 27034209944076296;5848560934055 -49 270303193202\
    72896;27748925012883 -52 27030319318175744;-8902882766375 -51 27030318850539520;1745201625\
    609 -50 27030318850510848;-6250929113237 -51 27030318848442368;-2022109182481 -51 27030318\
    848413696;-1817916686769 -48 27030318844219392;1221669632057 -50 27030318842122240;6538669\
    516433 -49 27030318835859456;17668684489943 -52 27030318835830784;31329081634079 -52 27030\
    318833762304;32066325603765 -52 27030318833733632;-2150525898151 -50 27030318714195968;-28\
    264397119 -51 27030318699544576;2549259464627 -51 27030318699515904;47880987117183 -52 270\
    30318695321600;4435338631381 -52 27025994288202240;4431524843023 -52 27025994288201736;-81\
    29429240427 -52 27025994286105088;823635821287 -48 27025994286104640;-38344609421517 -52 2\
    7025993950560768;-11997812678021 -51 27025993950560320;-5123431450943 -50 2702599395056026\
    4;759473702389 -50 27025993948463616;12587595252385 -52 27025993948463112;18793265623855 -\
    52 27025993940075008;22679307549747 -52 27025993940074504;-1112259649409 -51 2702599381844\
    0192;5204764577341 -50 27025993818439744;419017850035 -52 27025993818439688;7801822029595 \
    -52 27025993816343040;18143585719015 -52 27025993816342592;-9898283188017 -52 270259938142\
    45888;-8064835996351 -52 27025993814245440;2080584243261 -51 27025993814245384;-2346772024\
    829 -51 27025993812148736;5654945035183 -52 27025993812148232;-359813829015 -49 2702599381\
    0051584;918565022643 -49 27025993810051136;2829714287247 -50 27025993805857280;-1588457627\
    623 -52 27025993805856832;15706996951 -44 27025993805856776;-9955429066161 -52 27025993803\
    760128;136442321563 -52 27025993803759624;-6541902266533 -52 27025993801662976;10647112611\
    589 -52 27025993801662528;2732893645419 -52 27025993749234176;1385780682605 -49 2702599374\
    9233728;76692107849 -47 27025993749233672;-834401923111 -51 27025993747137024;-27756382641\
    799 -52 27025993747136520;-6874647478361 -52 27025993742942720;9715292528185 -52 270259937\
    42942272;-9698087242183 -52 27025993742942216;366148315653 -51 27025993740845568;176840214\
    7431 -49 27025993740845064;1018947868551 -52 27025993738748416;8727770854063 -52 270259937\
    38747912;-378032529289 -48 27025993734554112;9124194253773 -51 27025993734553664;-79483776\
    22517 -52 27025993734553608;3346206105209 -52 27025993732456960;1222321367079 -52 27025993\
    732456456;3624979281661 -51 27025993682125312;772840536969 -50 27025993682124864;-11019612\
    394373 -52 27025993682124808;-230983362989 -52 27025993671639552;2284873068247 -51 2702599\
    3671639048;-421049207085 -50 27025993667445248;5483192976359 -52 27025993667444800;8754941\
    719655 -52 27025993667444744;1128648409003 -49 27025993665348096;-759841469007 -49 2702599\
    3665347592;-2466482064479 -51 27025992140718592;4660969012085 -51 27025992140718088;914733\
    567559 -49 27025992138621440;-278463024359 -50 27025992138620992;-3902634050833 -51 270259\
    91803077120;-14842811217505 -52 27025991803076672;5822017843789 -51 27025991803076616;9932\
    656258307 -51 27025991800979968;1802392638357 -48 27025991800979464;6282565245069 -52 2702\
    5991792591360;10591126026259 -52 27025991792590856;3481259536783 -50 27025991670956544;-50\
    314939173761 -52 27025991670956096;8088225323531 -52 27025991670956040;-1818062154529 -50 \
    27025991668859392;160065137579 -50 27025991668858944;3187247908091 -52 27025991666762240;-\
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
    991584972808;45581500201659 -52 27025925568729088;-1087733411765 -52 27025925568725504;269\
    514605595 -48 27025925568725000;38129964990645 -52 27025925568724993;4362213150075 -50 270\
    25925566628352;29980971889605 -52 27025925566627904;-8625774549131 -51 27025925499523072;1\
    57474932023 -51 27025925499519488;-12618043516049 -52 27025925499519040;-8615982199885 -5\
    0 27025925499518984;3914747269425 -51 27025925499518977;46225573473785 -52 270259254974259\
    20;9535451534639 -50 27025925497421825;-22034115974387 -51 27025925367402496;1894676217168\
    5 -52 27025925367398912;4210400156153 -50 27025925367398464;3832443204397 -51 270259253673\
    98401;7942914508525 -52 27025925365301760;572073293273 -49 27025925365301312;673164616760\
    1 -51 27025925363208192;-1945366909109 -50 27025925363204097;44315494549681 -52 2702592536\
    1111040;85284343769483 -52 27025925361106945;-2248027241469 -51 27025925231087616;-3020038\
    298215 -50 27025925231084032;-8552047985699 -51 27025925231083584;-12211971940659 -51 2702\
    5925231083528;3214616122875 -50 27025925231083521;101077958713 -47 27025925228990464;24417\
    0067353 -47 27025925228986880;4908729443767 -51 27025925228986376;-954575216149 -51 270259\
    25228986369;-5993306255937 -51 27025925224796160;-6508912617881 -51 27025925224792576;-117\
    94935870203 -52 27025925224792128;11291779274883 -51 27025925224792065;11438458842491 -51 \
    27025925220601856;1076238871763 -52 27025925220598272;9854499446155 -51 27025925220597768;\
    6096622706467 -49 27025925220597761;4331080232103 -51 27025925098967040;14771641432329 -5\
    2 27025925098963456;-20499734406945 -52 27025925098963008;14370530406981 -52 2702592509896\
    2952;2008564863131 -51 27025925098962945;3723504876467 -52 27025925096866304;-841252144990\
    9 -51 27025925096865856;3964761835163 -51 27025925094772736;-7676806421239 -52 27025925094\
    769152;-11043822517281 -51 27025925094768704;-1134259895301 -51 27025925094768648;74021188\
    46211 -50 27025925094768641;6137119797047 -51 27025925092675584;-19060438402195 -52 270259\
    25092672000;-922758612453 -50 27025925092671496;-5179242836755 -51 27025925092671489;51547\
    13370883 -51 27025925090574848;2043870143093 -51 27025925090574400;452153363365 -50 270259\
    25086384128;-1240706788865 -52 27025925086380544;-3003294182977 -52 27025925086380096;1107\
    386333757 -52 27025925086380040;5716006513827 -50 27025925086380033;23301489250959 -52 270\
    25925084286976;-368583578637 -50 27025925084283392;3867422034661 -52 27025925084282888;593\
    6448903271 -50 27025925084282881;-385091808123 -47 27025925082186240;-8792139613759 -52 27\
    025925082185792;1844896488925 -49 27025925029761024;1176072369039 -49 27025925029757440;34\
    56808364361 -52 27025925029756992;17667377647617 -52 27025925029756936;16884893196649 -51 \
    27025925029756929;398449536609 -46 27025925027663872;5852410387361 -51 27025925027660288;-\
    1993428169597 -50 27025925027659784;1408841797347 -49 27025925027659777;-3996374617253 -5\
    1 27025925023469568;1825803718133 -50 27025925023465984;-1764137898285 -50 270259250234655\
    36;-13828775692543 -51 27025925023465473;-426905339941 -49 27025925019275264;189099085714\
    7 -52 27025925019271680;-1087868406535 -48 27025925019271176;-4528451807649 -51 2702592501\
    9271169;1154666458463 -49 27025925015080960;8952694787195 -51 27025925015077376;-382360253\
    9947 -52 27025925015076928;6095071065255 -52 27025925015076872;4771537630895 -51 270259250\
    15076865;29955194357897 -52 27025925012983808;16955386395325 -52 27025925012980224;7131128\
    55703 -52 27025925012979720;36028788201913 -52 27025925012979713;269312163109 -50 27025924\
    962652160;-304861107377 -52 27025924962648576;-6333111894459 -52 27025924962648128;-673025\
    2931127 -52 27025924962648072;-1479733463845 -50 27025924962648065;-289048048429 -51 27025\
    924960555008;6745465819341 -51 27025924960550913;1166122127743 -51 27025924956360704;46871\
    57133709 -51 27025924956356609;1001064723533 -50 27025924952166400;3409742655109 -52 27025\
    924952162816;9005460161763 -52 27025924952162312;-391962684387 -46 27025924952162305;32271\
    82065725 -49 27025924947972096;48273021569 -43 27025924947968512;-7571985983199 -52 270259\
    24947968064;-148641594637 -48 27025924947968008;1320711185309 -49 27025924947968001;958053\
    0504737 -51 27025924945874944;2413139782515 -51 27025924945871360;-10146033592075 -52 2702\
    5924945870856;1241947549637 -48 27025924945870849;32710173445977 -52 27025924943777792;249\
    18346133587 -52 27025924943773697;267305869825 -48 27025923421274112;4027621332975 -50 270\
    25923421241856;-6547361879835 -51 27025923421241352;-1870146679109 -51 27025923419176960;-\
    7251605111675 -50 27025923419144704;-6219372687807 -52 27025923419144256;2182846587249 -4\
    9 27025923352068096;-2277537276273 -50 27025923352035840;-144161271467 -48 270259233520353\
    92;-35939744396825 -52 27025923352035336;-2785230832247 -51 27025923219947520;-27329898173\
    483 -52 27025923219915264;-7578173821549 -51 27025923219914816;6564313261905 -50 270259232\
    17850368;15958436969821 -51 27025923217818112;-1571239572263 -48 27025923217817664;-302749\
    2292803 -50 27025923215753216;-269861713063 -48 27025923215720960;59829706875 -45 27025923\
    213656064;157423042983 -51 27025923213623808;-3724623571049 -49 27025923211558912;-5075536\
    467815 -51 27025923211526656;-7738214999945 -50 27025923083632640;27054251676127 -52 27025\
    923083600384;-19245013892471 -52 27025923083599936;-33218474334667 -52 27025923083599880;-\
    2630491988033 -51 27025923081503232;-927613471721 -49 27025923081502728;-3967988671719 -5\
    1 27025923077341184;14799746700151 -52 27025923077308928;4669187583611 -50 270259230773084\
    80;13793792757339 -52 27025923073114624;2915905482897 -50 27025923073114120;-187630102197\
    3 -49 27025922951512064;39089381402225 -52 27025922951479808;213840608511 -47 270259229514\
    79360;-139617558947 -50 27025922951479304;-5856864760637 -51 27025922949414912;-3345464814\
    775 -52 27025922949382656;-7915284947535 -52 27025922949382208;48341138090971 -51 27025922\
    947317760;-22819601084231 -52 27025922947285504;-5962949307389 -51 27025922947285056;15729\
    83146395 -49 27025922947285000;21673973318807 -51 27025922945220608;7936256256079 -51 2702\
    5922945188352;5475457285983 -52 27025922945187848;29364996295751 -51 27025922943123456;179\
    2577268851 -52 27025922943091200;256137473855 -47 27025922943090752;5772798376331 -50 2702\
    5922938929152;-3932812713245 -49 27025922938896896;-24618164566255 -52 27025922938896448;-\
    4187879849867 -52 27025922938896392;-204104549429 -46 27025922936832000;-6889486821645 -5\
    0 27025922936799744;9016650772943 -52 27025922936799240;7964360635243 -51 2702592293473484\
    8;676993203181 -49 27025922934702592;5609903259433 -51 27025922934702144;445660455613 -47 \
    27025922882306048;100634721277915 -52 27025922882273792;1934172309287 -52 2702592288227334\
    4;3655824543179 -51 27025922882273288;7221082467029 -51 27025922880208896;-42782703164159 \
    -52 27025922880176640;-2016830405341 -49 27025922880176136;-2740758507271 -50 270259228760\
    14592;31667416584601 -52 27025922875982336;-3905693146999 -51 27025922875981888;9638872900\
    139 -51 27025922871820288;-18753008577063 -51 27025922871788032;-3216695033229 -50 2702592\
    2871787528;2754695981751 -49 27025922867625984;1131472521831 -51 27025922867593728;7763244\
    38715 -49 27025922867593280;169027469607 -52 27025922867593224;-4494556271569 -51 27025922\
    865528832;-24524903659609 -52 27025922865496576;-1666836325935 -52 27025922865496072;-5179\
    25634575 -51 27025921273761792;-3891817178279 -51 27025921271664640;8957018487345 -51 2702\
    5920936148992;1273599250475 -50 27025920936120320;-362907480997 -50 27025920804028416;-756\
    2828141023 -52 27025920803999744;-4675885065739 -51 27025920801931264;-325211225745 -51 27\
    025920801902592;-7565501310659 -50 27025920799834112;11412880421885 -52 27025920799805440;\
    -9466951656373 -52 27025920797708288;-17901927420239 -52 27025920795611136;1652388778745 -\
    52 27025920791445504;915860488785 -49 27025920791416832;442135007097 -49 27025920789348352\
    \x3b-1419407495215 -51 27025920789319680;-10079672168027 -52 27025920787251200;-1017490962\
    11 -48 27025920787222528;7006968428243 -52 27025920667684864;-2023128306947 -52 2702592065\
    7227776;-4896003145345 -52 27025920657199104;4180026607891 -52 27025920653033472;-78249796\
    94673 -51 27025920653004800;7882268325677 -51 27025920648810496;-13745388511709 -52 270257\
    19343186432;-32496599695173 -52 27025719343185984;-62076650191395 -52 27025719343185921;13\
    03520980533 -47 27025719343185920;1795991228487 -49 27025719338995712;24357689442699 -52 2\
    7025719338992128;6387374359955 -52 27025719338991680;-3523093676403 -51 27025719338991624;\
    24187560947285 -52 27025719338991617;-9948740843455 -50 27025719338991616"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "4132020782539 -5\
    0 27025719208972288;-9984338288729 -52 27025719208968704;6489997946953 -51 270257192089682\
    56;13611874226531 -50 27025719208968200;64342140752781 -52 27025719208968193;877339510073\
    1 -51 27025719208968192;-46583183871543 -52 27025719206871552;-3743011390775 -50 270257192\
    06871104;17505952658487 -51 27025719206871041;-7148430148665 -50 27025719206871040;3682297\
    910261 -52 27025719204777984;14347026826977 -51 27025719204774400;69065522531691 -52 27025\
    719204773952;-19597660730341 -51 27025719204773896;15031061681367 -52 27025719204773889;-2\
    520703785393 -48 27025719204773888;-2357471117915 -50 27025719200583680;-22261028205669 -5\
    1 27025719200580096;7140451430753 -52 27025719200579648;2716728044991 -48 2702571920057959\
    2;2651560904503 -50 27025719200579585;-2253904632243 -50 27025719200579584;-6894479742489 \
    -50 27025719137669120;-12573421813409 -50 27025719137665536;7072122897245 -51 270257191376\
    65088;27291469760387 -51 27025719137665032;-60841543928483 -52 27025719137665025;-12949408\
    3851 -48 27025719137665024;-4219159856397 -51 27025719133474816;-5230680128637 -50 2702571\
    9133471232;37216398055109 -52 27025719133470784;4010202957411 -49 27025719133470728;179701\
    72604251 -51 27025719133470721;-10736852498195 -50 27025719133470720;-23518328121763 -51 2\
    7025719131374080;5624751019187 -52 27025719131373632;-14324690228867 -51 27025719131373569\
    \x3b10426001409645 -51 27025719131373568;-157264981149 -45 27025719007645696;-462558756540\
    3 -51 27025719007642112;45109856972469 -52 27025719007641664;-10131638436079 -51 270257190\
    07641608;11171283261085 -52 27025719007641601"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem leftWindowLength3 :
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice003.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 1364).take 331) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0480Slice003.rows).drop 340).take 331 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 340 331 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 15220).take 222) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows).drop 372).take 222 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 372
    222 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 553
    (certificateNumeral% "181407852621187440942650037387602312804539321397500916150253497853702\
    0095974630060135693317332650258615332343623399769575541918693967841668120269733199504028\
    5238339707278572168686723039102200393897190938867740506167961125331148913920942148003772\
    90316319833038969628924490989319319352757987505077657551241216")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 1364).take 331)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 15220).take 222) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "16143446894187 -51 27025719007641600;\
    -3521082799469 -50 27025719005548544;-55006951369315 -52 27025719005544960;18153037442019 \
    -52 27025719005544512;18230420918941 -51 27025719005544456;-5107593176437 -51 270257190055\
    44449;-5021830225691 -49 27025719005544448;-5730654061989 -49 27025719003451392;-228507445\
    4577 -50 27025719003447808;35384280779991 -52 27025719003447360;20075547248201 -51 2702571\
    9003447304;-53784582168603 -52 27025719003447297;24453483567617 -51 27025719003447296;-256\
    26025535237 -52 27025718999257088;-3610109717365 -50 27025718999253504;-8896439730753 -52 \
    27025718999253056;-2653651611935 -49 27025718999253000;-11796975152685 -52 270257189992529\
    93;-24503893230741 -51 27025718999252992;-46841082890915 -52 27025718997159936;-6056499727\
    203 -52 27025718997156352;-18036384610665 -52 27025718997155904;-363889748975 -50 27025718\
    997155848;515308712593 -48 27025718997155841;-21864233465611 -50 27025718997155840;-569884\
    887199 -52 27025718995059200;15706996951 -44 27025718995058752;-6651430729679 -52 27025718\
    995058689;8290323948973 -50 27025718992965632;-51023358423 -48 27025718992962048;226793075\
    49747 -52 27025718992961600;1381956370211 -49 27025718992961544;1960928044463 -51 27025718\
    992961537;33400560313553 -52 27025718936342528;-11826137073665 -51 27025718936338944;13398\
    682749473 -51 27025718936338496;-27831602438633 -51 27025718936338440;-6067453823855 -51 2\
    7025718936338433;20405910086899 -51 27025718936338432;-38419933143397 -52 2702571893214822\
    4;682114957669 -49 27025718932144640;59764725175247 -52 27025718932144192;17006853526837 -\
    51 27025718932144136;7029530697353 -51 27025718932144129;-1008453077239 -50 27025718932144\
    128;-19657132891149 -52 27025718930047488;-26690089167151 -52 27025718930047040;-234324098\
    49349 -52 27025718930046977;-6872510100463 -50 27025718930046976;442130152947 -50 27025718\
    925856768;-2023605853429 -51 27025718925853184;-363003826515 -50 27025718925852736;-264500\
    1518731 -51 27025718925852680;217943854307 -50 27025718925852673;-6541902266533 -52 270257\
    18923756032;10647112611589 -52 27025718923755584;56205019128199 -52 27025718806319104;1336\
    2913662929 -52 27025718806315520;-11262150417889 -51 27025718806315072;-53975460444713 -5\
    2 27025718806315016;2238013765247 -50 27025718806315009;591763806233 -50 27025718806315008\
    \x3b-27112702422327 -52 27025718804221952;-7078700912843 -52 27025718804218368;-3625509579\
    41 -50 27025718804217920;23367119816719 -52 27025718804217864;-6998003610669 -51 270257188\
    04217857;-3043974868613 -49 27025718804217856;-27598924253655 -52 27025718802124800;192740\
    71580779 -52 27025718802121216;-6383337349721 -51 27025718802120768;-392283992259 -48 2702\
    5718802120712;4311268451083 -52 27025718802120705;10389073838083 -51 27025718802120704;-13\
    55498468913 -49 27025718797930496;13620910564739 -52 27025718797926912;-7201257960873 -52 \
    27025718797926464;1592801168005 -49 27025718797926408;2876838389653 -52 27025718797926401;\
    -1141766888127 -48 27025718797926400;-61126488661731 -52 27025718795833344;-37178098193 -5\
    1 27025718795829760;24461318056449 -52 27025718795829312;-3708473168643 -50 27025718795829\
    256;8793476172787 -52 27025718795829249;-267908441921 -50 27025718795829248;-2677403753749\
    1 -52 27025718793736192;1497438887229 -50 27025718793732608;-3378631486023 -52 27025718793\
    732160;-3773648219923 -51 27025718793732104;2641692922489 -50 27025718793732097;2204746734\
    063 -52 27025718791639040;-1050835461187 -50 27025718791635456;8741356286859 -51 270257187\
    91635008;10338131161269 -52 27025718791634952;-16877731100067 -52 27025718791634945;655120\
    3149519 -51 27025718789541888;4142536171799 -51 27025718789538304;23731581483905 -52 27025\
    718789537856;1592376375491 -52 27025718789537800;216068568757 -50 27025718789537793;118938\
    4108717 -49 27025718787441152;-759841469007 -49 27025718787440704;3976043496279 -52 270257\
    18787440641;843662578255 -51 27025718785347584;1222321367079 -52 27025718785343552;3085859\
    8173 -46 27025718785343489;12647195783679 -51 27025715182440448;2468438665001 -51 27025715\
    182436864;14113379038515 -52 27025715182436416;6116954698835 -50 27025715182436360;7215920\
    454185 -51 27025715182436353;-427855786417 -48 27025715182436352;3221648986795 -50 2702571\
    5115360256;-48481561338109 -52 27025715115331584;-8867912808631 -50 27025715115328000;2125\
    593299443 -49 27025715115327552;-4410137332039 -48 27025715115327496;7538310299767 -50 270\
    25715115327489;3094231516715 -48 27025715115327488;24690654611533 -52 27025715113234432;42\
    55878213187 -52 27025715113230848;1232919789763 -50 27025715113230400;-1366177857849 -49 2\
    7025715113230344;-9821711158551 -50 27025715113230337;-636227376405 -51 27025715113230336;\
    -2607864157657 -51 27025715048251392;11404915758733 -51 27025715048222720;-21936308168969 \
    -52 27025715048219136;23090392350345 -52 27025715048218688;12228451648337 -50 270257150482\
    18632;-36069177932629 -52 27025715048218625;31820860339753 -50 27025715048218624;-14325244\
    54651 -51 27025715046154240;1770516443545 -52 27025715046125568;-35095852766083 -52 270257\
    15046121984;-5539042295773 -51 27025715046121536;17532898090057 -51 27025715046121480;1145\
    2490619067 -51 27025715046121473;-66919440306411 -51 27025715046121472;3040266604927 -51 2\
    7025715044057088;-102271098369 -49 27025715044028416;-4124203854829 -50 27025715044024832;\
    -16852051478567 -52 27025715044024384;13455136825675 -51 27025715044024328;6079750605785 -\
    50 27025715044024321;-21155028798047 -51 27025715044024320;-4187564544325 -50 270257149140\
    33664;-1550084329287 -47 27025714914004992;-3958883958609 -50 27025714914001408;-108311032\
    45505 -50 27025714914000960;-4688557836033 -50 27025714914000904;-13073674224301 -52 27025\
    714914000897;-28221512775405 -49 27025714914000896;-21486693170489 -52 27025714911907840;1\
    5333579959881 -51 27025714911904256;-14990785644797 -51 27025714911903808;588247865939 -4\
    6 27025714911903752;232233523449 -50 27025714911903745;11107988716791 -50 2702571491190374\
    4;4192405795313 -51 27025714909839360;2789818412365 -50 27025714909810688;-1986734343979 -\
    50 27025714909807104;13215322197193 -51 27025714909806656;8839638263827 -50 27025714909806\
    600;-3776715882057 -49 27025714909806593;4918717321119 -51 27025714909806592;-515443810944\
    97 -52 27025714905616384;34145163858775 -52 27025714905612800;-7561763076197 -52 270257149\
    05612352;4203096486371 -51 27025714905612296;404523418481 -47 27025714905612289;1041432288\
    1057 -51 27025714905612288;5830373742997 -50 27025714846924800;-8193563648509 -51 27025714\
    846896128;34851896513049 -52 27025714846892544;17421206279 -52 27025714846892096;124577826\
    66595 -51 27025714846892040;6879206191011 -50 27025714846892033;-58449183962539 -51 270257\
    14846892032;1217429523047 -48 27025714844827648;-7491059621467 -51 27025714844798976;62045\
    820324855 -52 27025714844795392;17939100257679 -51 27025714844794944;2667091264401 -49 270\
    25714844794888;28319608548227 -51 27025714844794881;22311460285885 -50 27025714844794880;-\
    50489547917 -44 27025714842730496;29102009261841 -52 27025714842701824;-8238025318587 -50 \
    27025714842698240;22009350556995 -51 27025714842697792;-7837478347701 -50 2702571484269773\
    6;-49207340828869 -52 27025714842697729;11542608233823 -51 27025714842697728;-555649776255\
    1 -51 27025714838536192;-40461716494469 -52 27025714838507520;1868156518373 -51 2702571483\
    8503936;-36922418328931 -52 27025714838503488;2649596722743 -49 27025714838503432;-6377043\
    0805169 -52 27025714838503425;44511388927085 -51 27025714838503424;17700343397841 -51 2702\
    5714836439040;-32973553727503 -52 27025714836410368;-13065822853553 -52 27025714836406784;\
    795156793397 -49 27025714836406336;5595070504939 -50 27025714836406280;4302404278429 -51 2\
    7025714836406273;-21102020729637 -51 27025714836406272;19500574953623 -51 2702571477981593\
    6;27512599861827 -51 27025714779787264;-429572210657 -51 27025714779783680;24921647085 -5\
    1 27025714779783232;-21846082560737 -51 27025714779783176;35147519113681 -51 2702571477978\
    3169;8404312601299 -49 27025714779783168;2297095517807 -50 27025714777718784;-145007270006\
    23 -51 27025714777690112;-34865729616819 -52 27025714777686528;33067267028101 -51 27025714\
    777686080;-52288572609 -45 27025714777686024;2046719651747 -51 27025714777686017;-20979150\
    622347 -50 27025714777686016;1125291625711 -49 27025714775621632;-15532317595543 -52 27025\
    714775592960;184769067267 -49 27025714775589376;3409247607229 -51 27025714775588928;107266\
    32108249 -50 27025714775588872;-57787974165259 -52 27025714775588865;19962567562283 -51 27\
    025714775588864;575322613273 -50 27025714771427328;-5834375911651 -51 27025714771398656;19\
    25804809537 -52 27025714771395072;39520739195653 -52 27025714771394624;1422867546747 -50 2\
    7025714771394568;533183671465 -47 27025714771394561;-34595724688763 -51 27025714771394560;\
    126366788313 -48 27025714769330176;-11062545059351 -52 27025714769301504;-57158961253949 -\
    52 27025714769297920;-27590462529191 -52 27025714769297472;-5095490754749 -50 270257147692\
    97416;-5036158614665 -49 27025714769297409;-15124835830015 -51 27025714769297408;-60657182\
    56271 -51 27025714767233024;-1633641215123 -52 27025714767204352;-672964376739 -50 2702571\
    4767200257;20554460715931 -51 27025714712678400;9875848041425 -51 27025714712674816;277110\
    36489025 -51 27025714712674368;14015397337907 -51 27025714712674312;-22513516078639 -52 27\
    025714712674305;-58842795040243 -51 27025714712674304;-441222189841 -50 27025714710609920;\
    -663344232445 -46 27025714710581248;15525466199359 -51 27025714710577664;-22137674110091 -\
    52 27025714710577216;-15684488516435 -51 27025714710577160;6364579705815 -51 2702571471057\
    7153;-5650451971665 -50 27025714710577152;-6931573379111 -50 27025714708512768;-7060032635\
    5477 -52 27025714708484096;-1523381638803 -48 27025714708480512;-54963042194547 -52 270257\
    14708480064;1831158022507 -51 27025714708480008;11513668985683 -52 27025714708480001;39927\
    00600447 -48 27025714708480000;-1158094032331 -49 27025714704318464;-5655669109533 -50 270\
    25714704289792;38398355718951 -51 27025714704286208;-3787342447291 -51 27025714704285760;-\
    1387360897541 -49 27025714704285704;-12627599265687 -50 27025714704285697;-6248117426043 -\
    50 27025714704285696;5265451581109 -51 27025714702221312;8585651468349 -52 270257147021926\
    40;-14338564369 -50 27025714702189056;18000853293125 -52 27025714702188608;10236364027191 \
    -51 27025714702188552;42033255606435 -52 27025714702188545;2661722786875 -51 2702571470218\
    8544;-12031080963363 -51 27025714700124160;1176406510511 -51 27025714700095488;-2523118966\
    91 -47 27025714700091456;-44622390489563 -51 27025714700091393;11148648762821 -52 27025714\
    697998336;10591126026259 -52 27025714697994304;10967671535599 -52 27025714697994241;-97389\
    46847453 -51 27025714645598208;6645520379235 -52 27025714645569536;3452824848229 -50 27025\
    714645565952;15829039855997 -51 27025714645565504;7374947141553 -50 27025714645565448;2870\
    1217325693 -52 27025714645565441;-12801332642665 -49 27025714645565440;-931360755125 -48 2\
    7025714643472384;3875125726759 -52 27025714643468800;-2744934567345 -50 27025714643468352;\
    -9233153192065 -51 27025714643468296;8923961366529 -50 27025714643468289;3292280280009 -5\
    0 27025714643468288;-2155759458811 -51 27025714641403904;1709490756063 -50 270257146413752\
    32;-3373810845643 -50 27025714641371648;-36627669215999 -52 27025714641371200;-90323467157\
    63 -51 27025714641371144;-11535265381915 -52 27025714641371137;9551231148277 -49 270257146\
    41371136;29700527411985 -52 27025714637180928;27183512971415 -51 27025714637177344;2297281\
    2200621 -52 27025714637176896;1407095316561 -49 27025714637176840;-626437295939 -47 270257\
    14637176833;1302034406313 -49 27025714637176832;5555531208777 -51 27025714635112448;-51129\
    7764833 -50 27025714635083776;-11915672783133 -51 27025714635080192;2080107258359 -51 2702\
    5714635079744;-3351217507499 -49 27025714635079688;-13796816526297 -50 27025714635079681;3\
    66689122433 -46 27025714635079680;-4377425256169 -51 27025714633015296;-5979559318965 -52 \
    27025714632986624;2530657669741 -51 27025714632982592;-6708716007915 -52 27025714632982529\
    \x3b-12958826698245 -51 27025714630918144;-2076343966845 -50 27025714630889472;18397083437\
    923 -52 27025714630885440;-25755378462635 -52 27025714630885377;92324877681 -47 2702571462\
    8792320;-10514498548179 -51 27025714628788288;10737855336493 -51 27025714511380480;-966711\
    238099 -50 27025714511351808;-363630164755 -51 27025714511348224;-31128980311897 -52 27025\
    714511347776;-899792805933 -49 27025714511347720;63701418125881 -52 27025714511347713;-409\
    99856980111 -51 27025714511347712;1133077445043 -49 27025714509283328;-37439675987959 -52 \
    27025714509254656;8760445075395 -52 27025714509251072;19111758411817 -52 27025714509250624\
    \x3b-11817216220403 -51 27025714509250568;4790111941299 -51 27025714509250561;-32478946110\
    583 -51 27025714509250560;-2989027669965 -51 27025714507186176;27097967933983 -52 27025714\
    507157504;-58952586777 -49 27025714507153920;1065568309769 -49 27025714507153472;-52022422\
    77609 -49 27025714507153416;2565890635793 -50 27025714507153409;5369255333753 -48 27025714\
    507153408;1952771308693 -51 27025714502991872;-27563246548217 -52 27025714502963200;-37803\
    29632483 -52 27025714502959616;-1575882981345 -47 27025714502959168;2311571607921 -48 2702\
    5714502959112;3430159750249 -52 27025714502959105;34011180491749 -51 27025714502959104;244\
    2159598347 -51 27025714500894720;-2407392674395 -51 27025714500866048;-11519437321439 -51 \
    27025714500862464;13044682241417 -52 27025714500862016;-1129964222863 -48 2702571450086196\
    0;37813657671527 -52 27025714500861953;-7068638723607 -51 27025714500861952;3598574233525 \
    -50 27025714498797568;11780953570365 -51 27025714498768896;4456968221885 -52 2702571449876\
    4864;-29712622337727 -52 27025714498764801;16139443833709 -51 27025714496700416;4093363173\
    245 -49 27025714496671744;-7814009957135 -52 27025714496667712;-15816985656497 -52 2702571\
    4496667649;-967995605165 -51 27025714494603264;9588934296885 -52 27025714494574592;-665895\
    6127995 -52 27025714494570560;8037092178237 -52 27025714494570497;-233684684663 -50 270257\
    14490408960;10400518598501 -51 27025714490380288;424206184887 -50 27025714490376256;-61693\
    13453721 -52 27025714490376193;21498971409185 -49 27025712900735488;-146322652972109 -52 2\
    7025712900735040;21862991827073 -50 27025712900734977;-7278789416343 -47 27025712900734976\
    \x3b-2609129459223 -51 27025712896544768;39341635192881 -52 27025712896541184;836231760533\
    7 -52 27025712896540736;-50811779739679 -51 27025712896540680;-30588384451275 -51 27025712\
    896540673;116288996836165 -50 27025712896540672;166280776981705 -52 27025712766521344;-152\
    019439416515 -52 27025712766517760;-51759627367357 -51 27025712766517312;64242484494861 -5\
    1 27025712766517256;18319491147761 -50 27025712766517249;85234760856845 -51 27025712766517\
    248;-81539020103573 -51 27025712764420608;-96739310709 -48 27025712764420160;520249062483 \
    -47 27025712764420097;-20454664682225 -50 27025712764420096;-178356856525463 -52 270257127\
    62327040;23289920850543 -52 27025712762323456;50009304203779 -52 27025712762323008;-131653\
    81952795 -49 27025712762322952;7258489904309 -50 27025712762322945;-10018655733481 -51 270\
    25712762322944;-22769423640435 -51 27025712758132736;-26680994620375 -52 27025712758129152\
    \x3b-692008666863 -48 27025712758128704;-5078476720861 -49 27025712758128648;447664807359\
    7 -50 27025712758128641;13455388666739 -51 27025712758128640;9198556724395 -50 27025712695\
    218176;41553328992415 -52 27025712695214592;-21575269375393 -50 27025712695214144;-5840164\
    83093 -50 27025712695214088;77018536313427 -51 27025712695214081;-47496475312529 -51 27025\
    712695214080;-25087838870475 -51 27025712691023872;-29623151331371 -52 27025712691020288;-\
    96809556235979 -52 27025712691019840;2634618758277 -48 27025712691019784;1023325128695 -4\
    9 27025712691019777;-4709565946375 -51 27025712691019776;762947671095 -48 2702571268892313\
    6;-181325865555 -45 27025712688922688;-3867909817237 -49 27025712688922625;-4228906371089 \
    -48 27025712688922624;-23741543095911 -52 27025712565194752;11128343253847 -50 27025712565\
    191168;-192694358573361 -52 27025712565190720;5379878778693 -48 27025712565190664;-4051622\
    1689993 -51 27025712565190657;-2675951591591 -47 27025712565190656;62638847803499 -52 2702\
    5712563097600;41039452087239 -51 27025712563094016;-3984716833689 -49 27025712563093568;13\
    180231831577 -50 27025712563093512;6627744113185 -49 27025712563093505;-390562364505 -51 2\
    7025712563093504;-1108591505689 -49 27025712561000448;5759617549865 -49 27025712560996864;\
    10734791924863 -51 27025712560996416;7941836822139 -51 27025712560996360;-31660195959605 -\
    51 27025712560996353;10792642734743 -48 27025712560996352;-45239240719445 -52 270257125568\
    06144;-10985194071849 -49 27025712556802560;5677420832257 -51 27025712556802112;-219307808\
    84359 -51 27025712556802056;-1631010076567 -51 27025712556802049;-26994808888895 -50 27025\
    712556802048;-346597019271 -51 27025712554708992;1310179022461 -47 27025712554705408;56665\
    57777479 -51 27025712554704960;41612214446549 -51 27025712554704904;-4797251392027 -51 270\
    25712554704897;-12043957434959 -50 27025712554704896;-3707705201373 -51 27025712552608256;\
    68045746572025 -51 27025712493891584;3208305651451 -51 27025712493888000;-61807600068925 -\
    52 27025712493887552;-17626929046843 -49 27025712493887496"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "3051337242319 -46 2702571249388\
    7489;1590104323383 -50 27025712493887488;-92149594945205 -52 27025712489697280;-4513003879\
    893 -50 27025712489693696;-33799252448965 -51 27025712489693248;2143716167609 -48 27025712\
    489693192;26957703172643 -51 27025712489693185;9279644312131 -50 27025712489693184;3175611\
    1933937 -52 27025712487596544;-4585730337835 -49 27025712487596096;10959315907107 -51 2702\
    5712487596033;-22299467095695 -50 27025712487596032;5117686736879 -51 27025712483405824;24\
    876736045263 -51 27025712483402240;2639199187011 -48 27025712481305088;-74538261060047 -5\
    2 27025710417711104;-43105152761601 -52 27025710417707520;-21270609859449 -52 270257104177\
    07016;34433561652355 -52 27025710417707009;-20600440284017 -50 27025710417707008;-35969606\
    78447 -48 27025710413545472;19243434922161 -52 27025710413516800;42719964560449 -52 270257\
    10413513216;50226463782709 -52 27025710413512768;-82292453780953 -52 27025710413512712;245\
    55993043665 -50 27025710413512705;4963885584133 -48 27025710413512704;-1135872722531 -46 2\
    7025710409322496;261715102453 -51 27025710409318912;-1413003421183 -48 27025710409318408;-\
    78274636244849 -52 27025710409318401;-53460943285087 -51 27025710409318400;1029112316607 -\
    51 27025710405156864;914386796185 -48 27025710405124608;42354418550345 -51 270257104051241\
    60;-56319282395063 -52 27025710405124097;-5730363701735 -49 27025710405124096;-69395946070\
    77 -52 27025710403059712;4409352134795 -51 27025710403031040;-23719881283459 -51 270257104\
    03027456;-1594194134051 -47 27025710403027008;5453737675423 -50 27025710403026952;41865539\
    60391 -51 27025710403026945;45991654205279 -50 27025710403026944;10508205852145 -52 270257\
    10214316032;-4223244889987 -50 27025710214287360;-18514900336805 -52 27025710214283776;-12\
    840459607955 -51 27025710214283328"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 1695).take 253) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice003.rows).drop 159).take 253 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 159 253 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 15442).take 451) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows).drop 82).take 451 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 82 451 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 704
    (certificateNumeral% "297283778973200562623506288762951194820142225007866327655455500959867\
    9952568800005370075292181870766074159606235128550282170518711109536455345906394677212636\
    1880513029680400303367993422565006287100776977176534556033217522809927744585651926641092\
    069572178302100208449109097379035485257307361437786623857562981")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 1695).take 253)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 15442).take 451) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "20817253911091 -52 27025710214283272;\
    -14889311115975 -51 27025710214283265;-8013170281015 -51 27025710214283264;67388711697769 \
    -52 27025710203830272;-13477417372969 -51 27025710203801600;19514634816847 -52 27025710203\
    798016;35446213827111 -51 27025710203797568;15357653634047 -50 27025710203797512;476763036\
    079 -52 27025710203797505;53477130775583 -50 27025710203797504;-930659716923 -51 270257102\
    01733120;-13436213995097 -52 27025710201704448;-30072171183287 -52 27025710201700864;20592\
    5611775 -47 27025710201700416;3528756979513 -51 27025710201700360;26148684655701 -52 27025\
    710201700353;-5314917489313 -50 27025710201700352;-3376860487173 -51 27025710197538816;-82\
    89538304313 -51 27025710197506560;-2368950463073 -50 27025710197506112;-13860923504677 -5\
    2 27025710197506049;-44073759152907 -51 27025710197506048;-1627967264949 -50 2702571019541\
    2992;-10361831357983 -51 27025710195408904;-10139715903773 -52 27025710195408897;137519902\
    83639 -50 27025710195408896;2446417899981 -50 27025650623709696;-8615982199885 -50 2702565\
    0623709248;-2925489420473 -51 27025650623709185;14009823164545 -51 27025650619518976;47538\
    984218633 -52 27025650619514881;-3376623841791 -51 27025650489495552;-14879161292953 -52 2\
    7025650489491968;4223557108563 -52 27025650489491520;-3479791922293 -51 27025650489491464;\
    -54804099680003 -52 27025650489491457;7942914508525 -52 27025650487394816;572073293273 -4\
    9 27025650487394368;30405777224433 -52 27025650485301248;1402248229075 -49 270256504852976\
    64;269514605595 -48 27025650485297216;-327473942491 -50 27025650485297160;19316279511289 -\
    51 27025650485297153;4362213150075 -50 27025650481106944;29980971889605 -52 27025650481102\
    912;6447619224569 -51 27025650288168960;4318429563569 -51 27025650288165376;4908729443767 \
    -51 27025650288164928;64544889690541 -52 27025650288164872;236236100079 -52 27025650288164\
    865;-1540564255225 -47 27025650286071808;-9120218885175 -51 27025650286068224;128779726838\
    9 -51 27025650286067776;-14893604855829 -52 27025650286067720;-1771493935411 -49 270256502\
    86067713;30668975781253 -52 27025650283974656;-18670302298723 -52 27025650283971072;-16682\
    78979495 -48 27025650283970624;-35977669107283 -52 27025650283970568;18718915815861 -52 27\
    025650283970561;618119983347 -52 27025650279780352;11536138616291 -52 27025650279776768;-1\
    0397565210605 -51 27025650279776320;1443003121027 -49 27025650279776264;-8286430111373 -5\
    1 27025650279776257;3500100522735 -51 27025650275582464;1107386333757 -52 2702565027558201\
    6;-3155793706055 -52 27025650275581953;-10333662196231 -52 27025650273488896;-251604149332\
    7 -50 27025650273485312;9854499446155 -51 27025650273484864;-16358353213645 -52 2702565027\
    3484808;-6394078159669 -50 27025650273484801;-9281494744953 -51 27025650216865792;-2805062\
    8147593 -52 27025650216862208;-42587379441507 -52 27025650216861760;-13725315306805 -52 27\
    025650216861704;1315709584543 -49 27025650216861697;3723504876467 -52 27025650212671488;51\
    54713370883 -51 27025650212667904;-99510176669 -45 27025650212667456;-607062490731 -50 270\
    25650206380032;-5160005410289 -50 27025650206376448;216031962921 -50 27025650206376000;567\
    2164398065 -52 27025650206375944;22509370973385 -51 27025650206375937;-385091808123 -47 27\
    025650204279296;-8792139613759 -52 27025650204278848;11719436374371 -51 27025650086842368;\
    27428773717781 -52 27025650086838784;-14703965609515 -52 27025650086838336;16200329160973 \
    -51 27025650086838280;-8899260913187 -52 27025650086838273;-6604646588255 -51 270256500847\
    45216;-997982361315 -52 27025650084741632;-13389663487599 -52 27025650084741184;-244779269\
    6505 -52 27025650084741128;562395179103 -50 27025650084741121;-26941575267539 -52 27025650\
    082648064;1308238814747 -49 27025650082644480;17667377647617 -52 27025650082644032;4713696\
    857529 -51 27025650082643976;6124134376245 -52 27025650082643969;27247426139995 -52 270256\
    50078453760;59475880289 -47 27025650078450176;3456808364361 -52 27025650078449728;92334547\
    62145 -51 27025650078449672;-8625574762009 -50 27025650078449665;4196016484517 -51 2702565\
    0074259456;-11290800131737 -51 27025650074255872;7550265613509 -51 27025650074255424;-1351\
    2673894703 -51 27025650074255368;-42163400332165 -52 27025650074255361;19695316787651 -52 \
    27025650072162304;15244375834105 -50 27025650072158720;-309127500293 -46 27025650072158272\
    \x3b-16199160073787 -51 27025650072158216;-22107616639945 -52 27025650072158209;2677141341\
    1253 -52 27025650070065152;15672852885723 -51 27025650070061568;-5697794261573 -51 2702565\
    0070061120;1534911393207 -48 27025650070061064;-9326103528379 -51 27025650070061057;221694\
    02831647 -52 27025650067964416;-10146033592075 -52 27025650067963968;20249897083029 -52 27\
    025650067963905;3109487301543 -51 27025650065870848;-2031796333305 -50 27025650065867264;7\
    13112855703 -52 27025650065866816;6562587354177 -51 27025650065866760;686974227831 -47 270\
    25650065866753;3798666056385 -51 27025646395883520;-1986060594493 -51 27025646395854848;-4\
    1049807921 -50 27025646393786368;15323474846237 -52 27025646393757696;-25859186204829 -52 \
    27025646328774656;30009735923959 -52 27025646328745984;-35939744396825 -52 270256463287419\
    52;3368221512825 -49 27025646328741889;-1333383994699 -49 27025646326677504;79451718585 -5\
    0 27025646326648832;-7578173821549 -51 27025646326644800;-3335176914055 -50 27025646194556\
    928;2197926552377 -51 27025646194528256;-144161271467 -48 27025646194524224;-1396660237165\
    7 -51 27025646194524161;-3943572910671 -51 27025646192459776;-10420773198201 -51 270256461\
    92431104;-1571239572263 -48 27025646192427072;-3076391733911 -51 27025646190362624;2319530\
    096645 -52 27025646190333952;-6547361879835 -51 27025646190329920;-1422884030939 -52 27025\
    646186168320;4975178228535 -52 27025646186139648;-6219372687807 -52 27025646186135616;3996\
    834159855 -52 27025646060339200;-24047930683489 -52 27025646060310528;1572983146395 -49 27\
    025646060306496;-2975881875823 -49 27025646060306433;6472820368337 -51 27025646058242048;-\
    33108310886849 -52 27025646058213376;5475457285983 -52 27025646058209344;88225619399 -52 2\
    7025646051950592;3073802313701 -49 27025646051921920;-139617558947 -50 27025646051917888;-\
    1122944961217 -50 27025645993201664;-927613471721 -49 27025645993197632;-28020525566237 -5\
    2 27025645993197569;19309796574317 -52 27025645991133184;28420312967431 -52 27025645991104\
    512;4669187583611 -50 27025645991100480;-14140115207597 -52 27025645989036032;163149207536\
    35 -52 27025645989007360;-33218474334667 -52 27025645989003328;-34895315429 -48 2702564598\
    4841728;6826548823943 -52 27025645984813056;-19245013892471 -52 27025645984809024;79979280\
    63887 -52 27025645980647424;107331437973 -45 27025645980618752;-4187879849867 -52 27025645\
    980614720;13793792757339 -52 27025645978521600;2915905482897 -50 27025645978517568;-165616\
    65632071 -52 27025645926121472;18795268864763 -52 27025645926092800;-5962949307389 -51 270\
    25645926088768;5300611182773 -51 27025645926088705;-154974133103 -46 27025645924024320;105\
    13445723837 -52 27025645923995648;256137473855 -47 27025645923991616;2674664645013 -52 270\
    25645921927168;18079557396157 -52 27025645921898496;213840608511 -47 27025645921894464;-13\
    090370182043 -52 27025645917732864;-2884530007897 -50 27025645917704192;-7915284947535 -5\
    2 27025645917700160;177566486075 -51 27025645913538560;-10056124775849 -52 270256459135098\
    88;9016650772943 -52 27025645913505856;-10415484810779 -52 27025645911441408;-351495849244\
    5 -51 27025645911412736;-24618164566255 -52 27025645911408704;-31391012025 -45 27025645909\
    344256;-5268126019541 -52 27025645909315584;5609903259433 -51 27025645909311552;5092957169\
    143 -52 27025645791903744;-3161219976231 -49 27025645791875072;-2016830405341 -49 27025645\
    791871040;-334641539995 -47 27025645791870977;-13673282649 -46 27025645789806592;257647466\
    63281 -52 27025645789777920;-3905693146999 -51 27025645789773888;-2793967215017 -51 270256\
    45787709440;1671277398059 -49 27025645787680768;3655824543179 -51 27025645787676736;597590\
    6581583 -52 27025645783515136;-925711342015 -51 27025645783486464;1934172309287 -52 270256\
    45783482432;3808987535641 -51 27025645779320832;-2762019147699 -50 27025645779292160;16902\
    7469607 -52 27025645779288128;4340394378271 -51 27025645777223680;-23321689070003 -52 2702\
    5645777195008;-3216695033229 -50 27025645777190976;-13200109836091 -52 27025645775126528;3\
    733613557627 -49 27025645775097856;776324438715 -49 27025645775093824;-3041679231677 -51 2\
    7025645770932224;-26554316708497 -52 27025645770903552;-1666836325935 -52 2702564577089952\
    0;8280917255905 -50 27025642033807360;7717682824033 -51 27025642033775104;1464662441401 -5\
    0 27025642033774656;10090796351711 -52 27025642033774593;13923763617323 -51 27025642033774\
    592;11132330635303 -52 27025642029613056;-3285437494127 -51 27025642029584384;-70959498627\
    5 -50 27025642029580352;-5915548405851 -51 27025642029580296;-27239847719829 -51 270256420\
    29580289;49023799449457 -51 27025642029580288;17453378183421 -51 27025641899589632;6018084\
    9467897 -52 27025641899560960;282740243225 -45 27025641899557376;-7461214584003 -51 270256\
    41899556928;14821765570701 -51 27025641899556872;513491868023 -51 27025641899556865;398838\
    10531533 -51 27025641899556864;-19748694058405 -52 27025641897492480;-24762952533367 -51 2\
    7025641897460224;576708629853 -50 27025641897459776;27300344425195 -52 27025641897459713;-\
    4262239434839 -51 27025641897459712;485101702669 -48 27025641895395328;106417655491 -51 27\
    025641895366656;8261674114793 -50 27025641895363072;-25983398841497 -51 27025641895362624;\
    -5197195000457 -49 27025641895362568;31361080968167 -51 27025641895362561;-2795089327101 -\
    50 27025641895362560;-21131420255223 -51 27025641891201024;-9535255508727 -50 270256418911\
    72352;5045840511843 -51 27025641891168320;24627087592969 -51 27025641891168264;11690981126\
    61 -52 27025641891168257;-17177850773029 -51 27025641891168256;-8669178882915 -52 27025641\
    698263040;-3451608695625 -51 27025641698234368;7262771843353 -52 27025641698230784;7494346\
    108495 -50 27025641698230336;-10246977524675 -50 27025641698230280;-14199015746371 -51 270\
    25641698230273;-34610996546663 -50 27025641698230272;-36500739848279 -52 27025641696165888\
    \x3b13125858191579 -51 27025641696137216;-18529451581937 -51 27025641696133632;-2337066348\
    4583 -51 27025641696133184;-13702862472945 -50 27025641696133128;-52506721035899 -52 27025\
    641696133121;-6807345419067 -49 27025641696133120;-2393390747939 -50 27025641694068736;-26\
    809826926685 -52 27025641694040064;-30001624319415 -52 27025641694036480;28700954930309 -5\
    0 27025641694036032;183427877967 -48 27025641694035976;61438820993105 -52 2702564169403596\
    9;-29982268083809 -50 27025641694035968;14901062910197 -52 27025641689874432;-151101233464\
    1 -51 27025641689845760;13813761134309 -51 27025641689842176;-1621065074345 -48 2702564168\
    9841728;-83810198474429 -52 27025641689841672;314027560019 -47 27025641689841665;220588643\
    42633 -51 27025641689841664;-11583762391865 -52 27025641685680128;9909231285683 -52 270256\
    41685647872;22609473018551 -51 27025641685647424;8313217925805 -51 27025641685647361;-1579\
    4375170165 -51 27025641685647360;-7032011475627 -51 27025641683582976;-15504257429731 -52 \
    27025641683554304;-26981132413139 -52 27025641683550720;-10124740034551 -51 27025641683550\
    272;2330183006573 -50 27025641683550216;-1706304009065 -52 27025641683550209;-509823666733\
    7 -50 27025641683550208;309241220425 -50 27025641496936448;-36163504675 -52 27025641496907\
    776;4476737121107 -52 27025641496904192;-12146703485725 -51 27025641496903744;226724170423\
    9 -49 27025641496903688;24231073269769 -52 27025641496903681;-2542674056231 -50 2702564149\
    6903680;39900628276855 -52 27025641494839296;782602764997 -51 27025641494810624;-432127091\
    8619 -52 27025641494807040;-51570930954137 -51 27025641494806592;6803223870263 -51 2702564\
    1494806536;3636888882093 -48 27025641494806529;12815504947365 -49 27025641494806528;966200\
    8347677 -52 27025641492742144;-5290376225825 -50 27025641492713472;522340880195 -46 270256\
    41492709888;-1195549191339 -50 27025641492709440;-18390943597257 -51 27025641492709384;447\
    83967738197 -51 27025641492709377;-32435322181803 -51 27025641492709376;1272811387021 -49 \
    27025641488547840;-49121428626329 -52 27025641488519168;730905994781 -46 27025641488515584\
    \x3b-1746514963833 -50 27025641488515136;-8040273086577 -51 27025641488515080;-23359769083\
    773 -51 27025641488515073;30006762422837 -50 27025641488515072;11571940843143 -50 27025641\
    484353536;-39636076745517 -52 27025641484324864;-16757370461881 -52 27025641484321280;6866\
    5784299727 -51 27025641484320832;-14407717657365 -50 27025641484320776;-50995677092997 -5\
    2 27025641484320769;-29396455604625 -51 27025641484320768;-46338678643407 -52 270256414822\
    56384;-663179276347 -50 27025641482227712;20348983420057 -52 27025641482224128;23286838824\
    953 -51 27025641482223680;70216599183849 -52 27025641482223624;-17331493650871 -50 2702564\
    1482223617;-41072287487659 -50 27025641482223616;-37290267038261 -52 27025641478062080;132\
    24328478397 -52 27025641478029824;168343992113 -46 27025641478029376;-35922497758743 -51 2\
    7025641478029313;15783651132409 -51 27025641478029312;5532995629947 -51 27025641475964928;\
    -3223635618411 -51 27025641475936256;-407330885873 -50 27025641475932672;6003349903419 -5\
    0 27025641475932224;26422173344799 -51 27025641475932168;18551892219079 -52 27025641475932\
    161;1495231686565 -47 27025641475932160;7911609028389 -51 27025637470404608;-631952442964\
    9 -50 27025637470375936;-6712032277075 -51 27025637470371904;-31635028764495 -51 270256374\
    70371848;-4885075159467 -49 27025637470371841;49496786426341 -50 27025637470371840;4455078\
    860395 -48 27025637468307456;3114545928139 -49 27025637468278784;42848566364919 -51 270256\
    37468274752;-2342540189533 -50 27025637468274696;-7845547346311 -51 27025637468274689;1264\
    22473193817 -51 27025637468274688;9901047986425 -51 27025637466181632;17246336706651 -50 2\
    7025637466177544;966726643333 -48 27025637466177537;362976699163 -50 27025637466177536;234\
    27416871633 -51 27025637457821696;-3186817582889 -51 27025637457793024;2596584315111 -49 2\
    7025637457788992;-10369887842195 -50 27025637457788936;4512779925937 -49 27025637457788929\
    \x3b-4139799615795 -51 27025637457788928;-14179213258623 -50 27025637403295744;-3786428333\
    187 -52 27025637403267072;-5844597542243 -49 27025637403263040;-38492252737005 -51 2702563\
    7403262984;50344029291447 -52 27025637403262977;-39673205327817 -51 27025637403262976;-884\
    68509300971 -52 27025637401198592;-13593852119267 -51 27025637401169920;-17331171095301 -5\
    1 27025637401165888;7071846009479 -50 27025637401165832;-115523696936285 -52 2702563740116\
    5825;-91304276659583 -51 27025637401165824;6168683887733 -49 27025637399101440;51816684975\
    3 -46 27025637399072768;3526708446985 -48 27025637399068736;9961268082007 -50 270256373990\
    68680;-27365414184609 -51 27025637399068673;72986747934377 -51 27025637399068672;-22361351\
    017181 -51 27025637394878464;-2691393102881 -49 27025637394874376;-20798503925861 -49 2702\
    5637394874369;-54207066950273 -51 27025637394874368;-16432586226569 -51 27025637390712832;\
    520091010223 -46 27025637390684160;-32757611528701 -51 27025637390680128;-64583621106705 -\
    51 27025637390680072;6891099656355 -50 27025637390680065;52859925549115 -51 27025637390680\
    064;-10122603992305 -50 27025637388615680;311356277327 -48 27025637388587008;-541925437319\
    29 -51 27025637388582976;-3045595565157 -50 27025637388582920;9330789394145 -49 2702563738\
    8582913;28233529398925 -51 27025637388582912;17269063102063 -51 27025637199872000;-2254432\
    266057 -51 27025637199843328;-8769079879149 -51 27025637199839296;1815047988281 -48 270256\
    37199839240;39386907651069 -52 27025637199839233;66827369728719 -50 27025637199839232;1774\
    9557404425 -51 27025637189386240;-38009291282145 -51 27025637189357568;-5951562619623 -50 \
    27025637189353536;-5576986905391 -51 27025637189353480;-34961422827701 -51 270256371893534\
    73;52877166439887 -51 27025637189353472;-1975950103819 -49 27025637187289088;5004188902780\
    1 -51 27025637187260416;75048344836273 -51 27025637187256384;-45738267265771 -51 270256371\
    87256328;-14820615633923 -50 27025637187256321;63894306027103 -51 27025637187256320;332138\
    9517499 -48 27025637180968960;3957748900695 -50 27025637180964872;-4081360586329 -51 27025\
    637180964865;21549755985047 -51 27025637180964864;-2571537402845 -50 27025437888610816;151\
    09109373191 -51 27025437886513664;-1628274227123 -50 27025437882322944;1145558441965 -52 2\
    7025437882319360;1053276755091 -52 27025437880225792;861911979845 -49 27025437880222208;-4\
    123892889897 -50 27025437813116928;2643678549781 -52 27025437813113344;986908434277 -49 27\
    025437811016192;11870739927767 -49 27025437746008064;827566057891 -50 27025437746004480;72\
    42635443869 -49 27025437743907328;-2903130654251 -51 27025437613887488;-1741358760453 -49 \
    27025437613883904;5875314081577 -51 27025437611790336;-569292180939 -52 27025437611786752;\
    -11126078979711 -52 27025437609689600;171022936109 -48 27025437607592448;-5776387157351 -5\
    2 27025437605495296;2186977811829 -51 27025437603398144;-4198572308593 -52 270254272183336\
    96;-4064001572921 -51 27025427218301440;-7775871203479 -51 27025427218300992;475375967653 \
    -48 27025427218300936;-164113821275 -48 27025427218300929;-3478877664709 -48 2702542721830\
    0928;27412996986585 -52 27025427212042240;983973351533 -49 27025427212013568"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "7039897951245\
    9 -52 27025427212009536;-1787988918019 -49 27025427212009480;1575774088983 -47 27025427212\
    009473;19488190638831 -50 27025427212009472;26790278503493 -52 27025427151224832;-56051468\
    02263 -50 27025427151196160;-1387923665451 -49 27025427151192576;6840171559083 -52 2702542\
    7151192128;-1222488547749 -51 27025427151192072;-19383179349801 -50 27025427151192065;-981\
    9142516607 -49 27025427151192064;-23569151907797 -51 27025427149127680;-12726301795225 -5\
    1 27025427149095424;-1390255908939 -52 27025427149094976;1865008214325 -51 270254271490949\
    20;7498682670691 -50 27025427149094913;-12198323909657 -51 27025427149094912;-198690795147\
    1 -51 27025427144933376;21432843287443 -51 27025427144904704;-10243418147729 -51 270254271\
    44900672;73356370701 -51 27025427144900616;-2897182170743 -49 27025427144900609;-697082699\
    47001 -51 27025427144900608;-2263094484857 -50 27025427142836224;15065373460103 -51 270254\
    27142807552;1444745575427 -49 27025427142803520;-5296453392091 -50 27025427142803464;39572\
    38452771 -49 27025427142803457;1444646119667 -50 27025427142803456;-5925815809361 -52 2702\
    5427077824512;4041682484211 -50 27025427077795840;22743234556249 -52 27025427077791808;-36\
    35602390205 -50 27025427077791752;-1904416133333 -48 27025427077791745;7870713445307 -50 2\
    7025427077791744;7016586755815 -52 27025427075727360;2356366207463 -50 27025427075698688;2\
    218358066683 -52 27025427075694656;-6724533648625 -50 27025427075694600;-3892668689435 -5\
    1 27025427075694593;22023153608209 -51 27025427075694592;-23776732214411 -52 2702542701071\
    5648;-1941259144985 -51 27025427010686976;-3412557163379 -51 27025427010683392;-2005310942\
    5413 -51 27025427010682944;10602660801113 -50 27025427010682888;-37711936050853 -51 270254\
    27010682881"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem leftWindowLength4 :
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 1948).take 321) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.rows).drop 412).take 321 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 412 321
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.leftWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 15893).take 362) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows).drop 21).take 362 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 21 362 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 683
    (certificateNumeral% "140864453782433632058941252337819194079773448104356995031705023976960\
    2950822038796123913971394354858472751260981012430904266143046740617087485939387856242053\
    7819282419042377790305008482691294530783781107457959701468537319689840929128614723526093\
    877614740028136367339052817045")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 1948).take 321)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 15893).take 362) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "89075929972445 -51 27025427010682880;\
    23505210881855 -51 27025427008618496;-404905935845 -50 27025427008589824;-15589653905411 -\
    51 27025427008586240;36216474502739 -52 27025427008585792;4123525608933 -48 27025427008585\
    736;-1244911279935 -46 27025427008585729;26409485642989 -49 27025427008585728;-10570353517\
    799 -50 27025427006521344;-16717508676845 -51 27025427006489088;-2194689411211 -49 2702542\
    7006488640;-6354535497049 -51 27025427006488584;630483140659 -51 27025427006488577;-294276\
    56395287 -51 27025427006488576;428234310887 -51 27025427004424192;-18315103262921 -51 2702\
    5427004391936;17284790096747 -51 27025427004391488;-10004372567201 -50 27025427004391432;1\
    3786074032795 -50 27025427004391425;-50573369403843 -51 27025427004391424;-67815118483265 \
    -52 27025426876497920;5305467169763 -50 27025426876469248;1721287672199 -51 27025426876465\
    664;55569080684503 -52 27025426876465216;358004064055 -46 27025426876465160;-585215230736\
    7 -50 27025426876465153;-310300396045 -45 27025426876465152;-67476449462949 -52 2702542687\
    4400768;5546247609007 -50 27025426874372096;22911296720325 -51 27025426874368512;293668325\
    11441 -52 27025426874368064;-9468917374967 -50 27025426874368008;12203219543199 -50 270254\
    26874368001;2878402802101 -51 27025426874368000;4621896612277 -52 27025426872303616;407817\
    18991 -45 27025426872271360;-4015268541517 -51 27025426872270912;5697177283049 -51 2702542\
    6872270856;964214794257 -48 27025426872270849;28692727346235 -51 27025426872270848;-155040\
    79673817 -52 27025426870206464;-1170589069447 -48 27025426870174208;33837600307 -42 270254\
    26870173760;-6626064892045 -51 27025426870173704;-16008093534949 -50 27025426870173697;316\
    32026811851 -51 27025426870173696;27852740830765 -52 27025426866012160;169464412711 -45 27\
    025426865979904;24265880791525 -52 27025426865979456;158423241067 -51 27025426865979400;14\
    04583950045 -49 27025426865979393;3707006135451 -49 27025426865979392;-35954858436699 -51 \
    27025426748571648;9788322463869 -51 27025426748542976;2034952999241 -48 27025426748539392;\
    2276867178117 -49 27025426748538944;5353403773971 -50 27025426748538888;501438493109 -48 2\
    7025426748538881;680314912001 -47 27025426748538880;3677069667813 -50 27025426746474496;12\
    87783091205 -50 27025426746445824;-24212435855503 -51 27025426746442240;17049999754859 -5\
    1 27025426746441792;17692712868057 -51 27025426746441736;6326262016053 -51 270254267464417\
    29;1410832502703 -51 27025426746441728;-35040073158017 -51 27025426742280192;923389744301\
    7 -50 27025426742251520;19759214242381 -52 27025426742247488;-18503221453401 -51 270254267\
    42247432;-1881970286909 -48 27025426742247425;-4395283218413 -50 27025426742247424;-129294\
    86727 -47 27025426740183040;-14265973576635 -51 27025426740154368;18599754256633 -52 27025\
    426740150336;-2039243829833 -48 27025426740150280;-12869941300281 -51 27025426740150273;-1\
    013174340641 -50 27025426740150272;-25613601234257 -51 27025426738085888;18945613186995 -5\
    1 27025426738057216;18646258851729 -52 27025426738053184;-1924642060415 -50 27025426738053\
    128;10472111772533 -51 27025426738053121;6376350067825 -51 27025426738053120;3890243972114\
    1 -52 27025426735988736;-16742150687645 -51 27025426735960064;-17544713872181 -51 27025426\
    735956480;15533101029659 -51 27025426735956032;621487264901 -50 27025426735955976;-5018867\
    436749 -50 27025426735955969;25585454868305 -51 27025426735955968;622061903003 -47 2702542\
    6731794432;2042475380707 -51 27025426731765760;-6025617016419 -50 27025426731762176;523470\
    3303977 -51 27025426731761728;-1444860674437 -51 27025426731761672;-8289371947 -44 2702542\
    6731761665;5571575428925 -51 27025426731761664;-4272204613641 -52 27025426729697280;-10821\
    026961987 -51 27025426729665024;287967710539 -50 27025426729664576;-1265177300325 -48 2702\
    5426729664520;24539617458343 -51 27025426729664513;-48602655710809 -51 27025426729664512;-\
    2946272113855 -50 27025426727600128;-2846153186003 -51 27025426727571456;-749728866445 -5\
    2 27025426727567424;-6678331067293 -51 27025426727567368;5179370405981 -51 270254267275673\
    61;-15898896234565 -51 27025426727567360;3315974842083 -52 27025423124660736;101864276121\
    7 -49 27025423124660232;3748152265289 -52 27025423057551872;16287031888437 -52 27025423057\
    551368;9060990555757 -51 27025422923366400;7148173455349 -49 27025422923337728;-8156659203\
    97 -51 27025422923334144;-5739058482199 -51 27025422923333696;26969221130883 -51 270254229\
    23333640;-31336605065325 -51 27025422923333633;-5007721821501 -49 27025422923333632;-43918\
    277264521 -51 27025422921269248;10591328643051 -51 27025422921240576;-12635047027151 -52 2\
    7025422921236992;-7696224274007 -52 27025422921236544;4972031393139 -48 27025422921236488;\
    -135785632282309 -51 27025422921236481;-145003305046277 -51 27025422921236480;245084041049\
    1 -51 27025422917074944;343389816971 -49 27025422917046272;12946138561063 -52 270254229170\
    42688;52510177253613 -52 27025422917042240;19891793356167 -52 27025422917042184;-322297580\
    6157 -48 27025422917042177;-9749676128359 -50 27025422917042176;-17795762864519 -52 270254\
    22856257536;13489307734851 -51 27025422856228864;-9233292278039 -52 27025422856225280;-319\
    3682532495 -50 27025422856224832;12635754565805 -52 27025422856224776;-777889653899 -46 27\
    025422856224769;21097451118785 -51 27025422856224768;7098828526823 -51 27025422854160384;1\
    3187512404281 -50 27025422854131712;-27813916125855 -52 27025422854127680;-3417169303123 -\
    51 27025422854127624;26651508885285 -51 27025422854127617;112428628144135 -51 270254228541\
    27616;-11925054006749 -51 27025422849966080;374804923961 -48 27025422849937408;-3761101688\
    489 -52 27025422849933824;-19093748697179 -51 27025422849933376;-6946006845787 -50 2702542\
    2849933320;-18061476386607 -51 27025422849933313;-8372126463585 -51 27025422849933312;-179\
    38559059605 -52 27025422847868928;13851031916581 -51 27025422847840256;-16534878749431 -5\
    1 27025422847836224;-9939708929893 -51 27025422847836168;20220189148083 -51 27025422847836\
    161;448742391291 -51 27025422847836160;-8268989707489 -51 27025422789116416;-769889422736\
    9 -52 27025422789115912;4232228065159 -50 27025422787019264;-166937316081 -48 270254227870\
    18760;7775001028759 -50 27025422782857216;741275856401 -50 27025422782828544;-129580094667\
    41 -52 27025422782824960;-10367506328505 -52 27025422782824512;13222742241935 -51 27025422\
    782824456;16290404831117 -51 27025422782824449;1987719223755 -51 27025422782824448;-178656\
    48209845 -52 27025422780760064;3402495375177 -51 27025422780731392;-2358207856905 -50 2702\
    5422780727808;2453370262699 -52 27025422780727360;-486170979597 -48 27025422780727304;-127\
    9940965573 -51 27025422780727297;-7064460933313 -49 27025422780727296;-1495081132387 -49 2\
    7025422778630656;10699603516839 -52 27025422778630152;-28804989746861 -51 2702542272203980\
    8;-10449033409019 -51 27025422722011136;46554673184083 -51 27025422722007552;142090993185\
    7 -52 27025422722007104;54063544785447 -51 27025422722007048;21866729746635 -51 2702542272\
    2007041;25718660211365 -50 27025422722007040;-1479710793051 -46 27025422719942656;-1285410\
    6538307 -50 27025422719913984;3240422560399 -51 27025422719910400;73571809752895 -52 27025\
    422719909952;6857337771761 -50 27025422719909896;19624382939971 -50 27025422719909889;2270\
    9594900027 -50 27025422719909888;-20404495313607 -52 27025422715748352;-18100494649429 -5\
    1 27025422715719680;-8935961397021 -50 27025422715716096;-6067308523087 -50 27025422715715\
    648;-33646937436271 -51 27025422715715592;8696419090827 -51 27025422715715585;156367420262\
    77 -50 27025422715715584;5581621267545 -51 27025422713651200;61777853553 -44 2702542271362\
    2528;14658907428669 -51 27025422713618944;-10819384716453 -51 27025422713618496;7075930518\
    43 -45 27025422713618440;-54165764599819 -51 27025422713618433;11459452313477 -50 27025422\
    713618432;2330454219721 -50 27025422711554048;-942720773367 -49 27025422711525376;56227356\
    031 -51 27025422711521792;379331481635 -50 27025422711521344;-11025868679369 -50 270254227\
    11521288;-10290706465181 -51 27025422711521281;6845753129771 -48 27025422711521280;-278587\
    28000201 -51 27025422709456896;-590311991435 -47 27025422709428224;-3045962302909 -49 2702\
    5422709424192;5542247269675 -51 27025422709424136;3707618564095 -50 27025422709424129;-148\
    6609013331 -46 27025422709424128;-23024745840047 -52 27025422587822080;617374582075 -47 27\
    025422587793408;-13888851705801 -52 27025422587789824;150394353637 -48 27025422587789376;-\
    24096309640373 -51 27025422587789320;-7324614392229 -51 27025422587789313;-46893819888351 \
    -51 27025422587789312;-31918710438621 -52 27025422585724928;21648194014235 -51 27025422585\
    696256;-14396602168701 -52 27025422585692224;-15484056250097 -51 27025422585692168;-291621\
    8462855 -49 27025422585692161;17544371483147 -51 27025422585692160;-29454454167439 -52 270\
    25422581530624;6609964250041 -50 27025422581501952;1085590434603 -52 27025422581498368;358\
    65551789991 -52 27025422581497920;14210851462957 -52 27025422581497864;-3519369676365 -51 \
    27025422581497857;-49620634959573 -51 27025422581497856;1993825222195 -49 2702542257943347\
    2;943393869125 -48 27025422579404800;6307467443881 -50 27025422579400768;-4495103849893 -5\
    0 27025422579400712;-2474267329415 -50 27025422579400705;8256466539431 -51 270254225794007\
    04;1051106851937 -52 27025422577336320;6052091348437 -51 27025422577307648;-1889788448609 \
    -51 27025422577304064;1472480967 -40 27025422577303616;-1204090240251 -47 2702542257730356\
    0;-2011071113737 -50 27025422577303553;-3916661998685 -49 27025422577303552;-939886647580\
    7 -51 27025422575239168;19857797240773 -51 27025422575210496;867516537829 -49 270254225752\
    06912;3884489732683 -48 27025422575206464;-11459064277655 -51 27025422575206408;-159359972\
    3421 -48 27025422575206401;25499290445583 -51 27025422575206400;9942879741607 -52 27025422\
    571044864;473758519325 -48 27025422571016192;-578000823265 -50 27025422571012160;-15432308\
    83279 -51 27025422571012104;-15081086762157 -51 27025422571012097;11181698542157 -50 27025\
    422571012096;-39907698781239 -52 27025422453604352;17965082648905 -51 27025422453575680;-3\
    065386687991 -49 27025422453572096;5300915625911 -52 27025422453571648;2064109813723 -51 2\
    7025422453571592;-3819297993085 -50 27025422453571585;-17832934826441 -50 2702542245357158\
    4;-19968963827591 -51 27025422451507200;7226386377199 -49 27025422451478528;4070299549057 \
    -51 27025422451474944;67126424101029 -52 27025422451474496;4005562065395 -50 2702542245147\
    4440;-1068366279399 -47 27025422451474433;20110805966649 -51 27025422451474432;-2673151332\
    1909 -51 27025422447312896;-4959867028835 -50 27025422447284224;1773006428487 -51 27025422\
    447280640;-18716769538455 -52 27025422447280192;-29068936028593 -52 27025422447280136;-319\
    1769653715 -48 27025422447280129;1610024145717 -51 27025422447280128;5900694584561 -49 270\
    25422445215744;6224446770987 -50 27025422445187072;-514223924203 -49 27025422445183488;-46\
    90829557791 -49 27025422445183040;60956674001653 -52 27025422445182984;-1489986457791 -47 \
    27025422445182977;4829430584997 -48 27025422445182976;4901422081075 -51 27025422443118592;\
    -7489412878465 -50 27025422443089920;-5944962522609 -52 27025422443086336;11689301227627 -\
    51 27025422443085888;-17325637740283 -52 27025422443085832;12405182581757 -51 270254224430\
    85825;-19391844964269 -50 27025422443085824;84816656186699 -52 27025422441021440;-17614739\
    50413 -51 27025422440992768;10081583200145 -51 27025422440989184;10380912635919 -52 270254\
    22440988736;6706154686095 -48 27025422440988680;13066905248977 -50 27025422440988673;72266\
    91206129 -51 27025422440988672;3591161049407 -52 27025422436827136;5660644462487 -50 27025\
    422436798464;-9065143937281 -52 27025422436794880;42016492229943 -52 27025422436794432;-21\
    136910934063 -51 27025422436794376;-2753364392083 -51 27025422436794369;21554520575201 -5\
    1 27025422436794368;35207489663833 -52 27025422432632832;12665242104747 -51 27025422432604\
    160;6141702778253 -52 27025422432600576;11194625736327 -52 27025422432600128;1828287406596\
    7 -51 27025422432600072;-4111635392673 -50 27025422432600065;20920993120637 -51 2702542243\
    2600064;-5105699747513 -51 27025420568236032;-20977491507719 -52 27025420568232448;8466908\
    0245 -52 27025420566138880;-6387974609471 -51 27025420566135296;4175842385463 -49 27025420\
    564038144;6389647050823 -51 27025420427723264;-16936099681221 -52 27025358498856960;290474\
    42049745 -51 27025358498824704;-10650584952043 -50 27025358498824256;6549859151501 -51 270\
    25358498824200;-56071920743341 -51 27025358498824193;-33580266356607 -51 27025358498824192\
    \x3b1825304684179 -50 27025358492565504;19223446267953 -51 27025358492536832;-354481785848\
    59 -52 27025358492532800;-33826735818357 -51 27025358492532744;2115238090095 -49 270253584\
    92532737;4613853374367 -49 27025358492532736;18528294850193 -52 27025358431748096;14714560\
    160563 -51 27025358431719424;-9102712688157 -51 27025358431715840;2680399614585 -51 270253\
    58431715392;25881767611853 -51 27025358431715336;-37880710086033 -50 27025358431715329;284\
    43955843065 -51 27025358431715328;-1805724609101 -52 27025358429650944;6615376684707 -51 2\
    7025358429618688;-20015567971311 -52 27025358429618240;-356321483757 -51 27025358429618184\
    \x3b15971603899995 -51 27025358429618177;27395524994891 -51 27025358429618176;-31250130104\
    77 -52 27025358425456640;21569854058311 -51 27025358425427968;-6080935490485 -51 270253584\
    25423936;19912046906789 -51 27025358425423880;-26177360420983 -51 27025358425423873;-40599\
    871993331 -51 27025358425423872;6661011259421 -52 27025358423359488;1784392933111 -47 2702\
    5358423330816;2522841131331 -49 27025358423326784;-280658952179 -46 27025358423326728;4264\
    55533721 -46 27025358423326721;-1309546971745 -48 27025358423326720;129199293605323 -52 27\
    025358291238912;19371440041979 -51 27025358291210240;9328448588357 -51 27025358291206656;-\
    2229082512053 -50 27025358291206208;-8267407853135 -50 27025358291206152;2214938959125 -5\
    0 27025358291206145;175212781873533 -51 27025358291206144;57968742463673 -52 2702535828914\
    1760;-2301654520527 -51 27025358289113088;-26286445347953 -51 27025358289109504;-470342706\
    50691 -51 27025358289109056;-3993585443345 -47 27025358289109000;474738484447 -50 27025358\
    289108993;-29905770763579 -51 27025358289108992;3770285091611 -51 27025358284947456;500871\
    04282221 -51 27025358284915200;-48796255014521 -51 27025358284914752;1734584807281 -47 270\
    25358284914696;-26623401381113 -51 27025358284914689;21685970936243 -51 27025358284914688;\
    -14319456720291 -50 27025358157021184;-962021411277 -48 27025358156992512;4917132761219 -5\
    0 27025358156988928;43239929241327 -52 27025358156988480;-20260450979327 -51 2702535815698\
    8424;21271888722189 -50 27025358156988417;-20553995888903 -50 27025358156988416;-328568820\
    7595 -48 27025358154924032;2748523089283 -50 27025358154895360;3548252494135 -49 270253581\
    54891776;13302166884159 -50 27025358154891328;-1001934836055 -51 27025358154891272;-250404\
    7480413 -49 27025358154891265;-5973289318899 -51 27025358154891264;730521696919 -50 270253\
    58150729728;3258780986273 -51 27025358150697472;-10482809078605 -51 27025358150697024;4892\
    1713155369 -51 27025358150696968;-2825216493247 -51 27025358150696961;-102728208835751 -5\
    1 27025358150696960;16880103022469 -52 27025358146535424;3450207152773 -50 270253581465031\
    68;8815852544115 -52 27025358146502720;11765620816685 -51 27025358146502664;-668867456131 \
    -47 27025358146502657;-2479791853415 -48 27025358146502656;-5682613873683 -50 270253580290\
    94912;17094480241001 -51 27025358029066240;3467836378429 -49 27025358029062656;-5657602987\
    99 -44 27025358029062208;-31940815815271 -51 27025358029062152;16941724597487 -51 27025358\
    029062145;-5505230619945 -49 27025358029062144;25773169541657 -52 27025358026997760;137108\
    179047 -50 27025358026969088;19969635606601 -50 27025358026965504;-11537215982869 -52 2702\
    5358026965056;23987055826739 -51 27025358026965000;22769951714387 -51 27025358026964993;11\
    455317921579 -49 27025358026964992;2012505467409 -48 27025358022803456;25265892498853 -51 \
    27025358022774784;-20031255275365 -50 27025358022770752;-4151994373751 -48 270253580227706\
    96;63080260515541 -51 27025358022770689;-60462254544923 -51 27025358022770688;-89969160613\
    1 -50 27025358020706304;25394720295565 -51 27025358020677632;533189060149 -52 270253580206\
    73600;-5053701806287 -50 27025358020673544;-2871262717957 -49 27025358020673537;-261352114\
    5003 -50 27025358020673536;-8030569092859 -49 27025358016512000;31093537017869 -51 2702535\
    8016483328;5421237398843 -51 27025358016479744;44569137234245 -52 27025358016479296;120935\
    600628793 -51 27025358016479240;-36662780045687 -50 27025358016479233;8998171180635 -48 27\
    025358016479232;-2762870543959 -50 27025358012317696;-3741849714519 -51 27025358012289024;\
    250402977433 -46 27025358012285440;2713309604265 -51 27025358012284992;4167267495799 -51 2\
    7025358012284936;-8692791418607 -50 27025358012284929;-8700821084825 -49 27025358012284928\
    \x3b-7361990786091 -50 27025358010220544;12772149384481 -51 27025358010188288;-77114519710\
    1 -50 27025358010187840;-431850343667 -49 27025358010187784;-15760943043023 -50 2702535801\
    0187777;26991225778849 -50 27025358010187776;27339820817157 -52 27025358008123392;29972811\
    77679 -50 27025358008094720;-1904182612471 -52 27025358008090688;-220092822169 -50 2702535\
    8008090632;-19637020186829 -51 27025358008090625;78540520280253 -51 27025358008090624"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-424\
    69231827761 -52 27025354203889664;3349812954343 -51 27025354203860992;16939527245305 -52 2\
    7025354203856960;1924967612255 -47 27025354203856904;1170111271945 -49 27025354203856897;-\
    128103376546169 -51 27025354203856896;-21236530905945 -51 27025354201792512;498986333383 -\
    49 27025354201759808;22900787389995 -50 27025354201759752;-37796450861387 -50 270253542017\
    59745;-31203463213589 -49 27025354201759744;51496764480029 -52 27025354197598208;195247370\
    30897 -51 27025354197569536;-320464624143 -52 27025354197565504;-13293965888275 -50 270253\
    54197565448;10666079782505 -50 27025354197565441;35099037133907 -51 27025354197565440;8951\
    578260297 -52 27025354136780800;21672235873211 -51 27025354136748096;2937038049631 -50 270\
    25354136748040;30667220457503 -51 27025354136748033;49573587748021 -51 27025354136748032;-\
    17687808987799 -52 27025354130489344;1477351877463 -52 27025354130460672;215872915185 -45 \
    27025354130457088;-34129128378083 -52 27025354130456640;-2052335269419 -47 270253541304565\
    84;24623830723847 -49 27025354130456577;632203934981 -48 27025354130456576;30342090560959 \
    -52 27025354128392192;8383370910803 -51 27025354128359488;157047547251 -51 270253541283594\
    32;-9774238145005 -51 27025354128359425;-4824715414929 -50 27025354128359424;-29517055062\
    9 -47 27025354002563072;-2327990097045 -49 27025354002530368;14348445671389 -51 2702535400\
    2530312;-37492311072705 -51 27025354002530305;60989869948281 -51 27025354002530304;-135657\
    72894143 -49 27025353996271616;154388700621729 -52 27025353996242944;22750494311887 -51 27\
    025353996239360;-2203722879697 -52 27025353996238912;24998073158311 -50 27025353996238856;\
    -78755481874631 -51 27025353996238849;28932371783553 -48 27025353996238848;-9965850668654\
    9 -52 27025353994174464"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2269).take 128) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.rows).drop 221).take 128 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 221 128
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.leftWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 16255).take 477) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows).drop 383).take 477 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 383 477 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 605
    (certificateNumeral% "105054717554290356910137805898383617003644287727201141463859055794581\
    9763855451850233765581505178563830387276473296960831728978509218415355848235487214097053\
    7336106168679131866752607864628132038154366151756643835877949994884191957618113870951047\
    8863963344358067951038163415121327259052414227626241986099762517")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2269).take 128)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 16255).take 477) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-62902800681597 -52 27025353994141760\
    \x3b9883304354785 -50 27025353994141704;-9640233221269 -49 27025353994141697;-588432390208\
    99 -50 27025353994141696;2428938865353 -50 27025353989980160;2165560442551 -49 27025353989\
    947456;19389347059537 -50 27025353989947400;18771073305607 -51 27025353989947393;567591998\
    89503 -51 27025353989947392;-86208118734711 -52 27025353734127616;24320295742663 -51 27025\
    353734098944;-9087016824651 -50 27025353734095360;3952160514241 -49 27025353734094912;-496\
    1722924563 -50 27025353734094856;-1729900803447 -50 27025353734094849;41098907416225 -51 2\
    7025353734094848;-8428635392035 -49 27025353732030464;72941567599589 -52 27025353732001792\
    \x3b3276949347219 -50 27025353731998208;-4702240458843 -51 27025353731997760;4269492153029\
    1 -51 27025353731997704;-1295624573575 -49 27025353731997697;-140736020552243 -51 27025353\
    731997696;-19933612166081 -50 27025353727836160;40834528400149 -52 27025353727807488;-4267\
    2228308905 -51 27025353727803904;18870957988383 -52 27025353727803456;-3136281067685 -49 2\
    7025353727803400;21671769762523 -51 27025353727803393;-31985696512093 -51 2702535372780339\
    2;6359399143741 -52 27025353725739008;-682052945199 -51 27025353725710336;6932053067091 -5\
    1 27025353725706752;26488534300301 -52 27025353725706304;-6024734207929 -50 27025353725706\
    248;-41789845422777 -51 27025353725706241;25801342550331 -50 27025353725706240;-7104113759\
    2277 -52 27025353721544704;43617880471123 -51 27025353721516032;8256559590285 -51 27025353\
    721512448;-44194631601813 -52 27025353721512000;2722133920409 -50 27025353721511944;314324\
    46956517 -51 27025353721511937;-57913697982705 -49 27025353721511936;4668844647953 -51 270\
    25353717350400;7638551453835 -48 27025353717317696;50531593870683 -51 27025353717317640;-8\
    462186106495 -50 27025353717317633;-42308215295991 -50 27025353717317632;-24732530460743 -\
    51 27025353713156096;-5532775511019 -50 27025353713127424;-17992444262827 -50 270253537131\
    23840;-11395096477661 -50 27025353713123392;-8236203157193 -51 27025353713123336;-16309845\
    2279 -48 27025353713123329;55902594605943 -51 27025353713123328;-384494456143 -51 27023795\
    262849088;-8380156449829 -51 27023794860195904;-14691932801867 -52 27023794858098752;-4219\
    39142291 -51 27023794856001600;-335158294261 -47 27023794849710144;-527577017755 -48 27023\
    794847612992;-2463347410107 -50 27023794725978624;-15290567333307 -52 27023794725978176;-1\
    8185214194831 -52 27023794721784320;15547074069639 -51 27023794721783872;-1528883526431 -5\
    1 27023794719686720;-2917352685199 -52 27023794717590016;-15401392070391 -52 2702379471758\
    9568;1580270780651 -50 27023794713395712;-2631375186599 -51 27023794713395264;953061354851\
    3 -51 27023794711298112;-11422939408283 -52 27023794709201408;-2693685796167 -50 270237947\
    09200960;-1041490401877 -50 27023794658869312;-8077006974309 -52 27023794646286400;1758418\
    570895 -51 27023794642092544;-4246719667323 -52 27023794642092096;9015816872839 -51 270237\
    93115365440;14350656174035 -51 27023792712712256;-3421111342105 -52 27023792710615104;-296\
    6814643537 -51 27023792708517952;1169696824431 -52 27023792702226496;1192543635825 -52 270\
    23792700129344;-2381784462855 -50 27023792578494976;-15401086618507 -52 27023792578494528;\
    -2322293203081 -52 27023792574300672;5928002360171 -52 27023792574300224;-11698461817373 -\
    52 27023792572203072;-15145883602933 -52 27023792570106368;-1068750531795 -50 270237925701\
    05920;3776337957111 -52 27023792565912064;9194004142297 -52 27023792565911616;33791836658\
    5 -48 27023792563814464;-129969756569 -46 27023792561717760;10010412032743 -52 27023792561\
    717312;-7006187533513 -52 27023657823896064;13363676813433 -52 27023657823895616;-69632264\
    7201 -51 27023657689681920;-2796156561131 -51 27023657689678336;-951187172379 -51 27023657\
    689677888;-9608616228159 -52 27023657689677832;341811366223 -52 27023657689677825;-5490208\
    965591 -52 27023657687584768;11670142840247 -52 27023657687580673;-657805921535 -51 270236\
    57685487616;7296897975047 -52 27023657685483528;387489072547 -49 27023657555460608;-424381\
    450279 -50 27023657555460160;623769924457 -50 27023657551269888;28877766934683 -52 2702365\
    7551265800;4881599756251 -49 27023657551265793;-1471365064889 -48 27023657421246464;-40679\
    03792311 -52 27023657421242880;27407284848391 -52 27023657421242432;-1191785981261 -51 270\
    23657421242376;-1016146226231 -50 27023657421242369;25573241135899 -52 27023657419149312;-\
    6943718818407 -51 27023657419145728;-25280824048153 -52 27023657419145280;4547792118523 -4\
    9 27023657419145224;-305812192487 -49 27023657419145217;-12365416703 -48 27023657417052160\
    \x3b-476475864445 -51 27023657417048576;7178358427765 -52 27023657417048128;113067470147 -\
    50 27023657417048072;1312396324101 -51 27023657412857856;-772111222937 -51 270236574128542\
    72;5902569424153 -52 27023657412853824;1188157819729 -48 27023657412853768;-1125190796626\
    1 -52 27023657412853761;5908217359303 -52 27023657410760704;-6960823747757 -52 27023657410\
    757120;-3581520553261 -50 27023657410756672;-2645001518731 -51 27023657410756609;-51023358\
    423 -48 27023657408663552;-4346709135297 -52 27023657408659968;2941608207077 -51 270236574\
    08659520;1381956370211 -49 27023657408659464;-349420314455 -52 27023657354137600;-14854573\
    818969 -52 27023657354134016;-7405254433829 -52 27023657354133568;12738606602601 -52 27023\
    657354133505;-11688815130765 -52 27023657349943296;-8737624629311 -51 27023657349939712;-1\
    926551086485 -50 27023657349939264;-31695344815607 -52 27023657349939208;-18099654827689 -\
    52 27023657349939201;-16799694489803 -52 27023657345748992;3232544870119 -49 2702365734574\
    5408;15215734054389 -52 27023657345744960;-863590107609 -48 27023657345744897;-10120221424\
    399 -52 27023657341554688;-1852717828811 -48 27023657341551104;-27587236561861 -52 2702365\
    7341550656;-6651430729679 -52 27023657341550600;217943854307 -50 27023657341550593;1436803\
    0172037 -52 27023657339457536;-12231726475115 -52 27023657339453952;10571741457997 -51 270\
    23657339453504;1960928044463 -51 27023657339453441;-946863854145 -50 27023657287025152;112\
    76276080781 -52 27023657287024704;796960018007 -52 27023657282834432;-7508939077277 -51 27\
    023657282830848;-1455293030437 -52 27023657282830400;-1804592984411 -52 27023657282830344;\
    18767824075743 -52 27023657282830337;-2658929346617 -51 27023657278636544;11712515013295 -\
    52 27023657278636096;2882963663595 -51 27023657274445824;-5047611503697 -52 27023657274442\
    240;4579062044853 -52 27023657274441792;10338131161269 -52 27023657274441736;159237637549\
    1 -52 27023657274441729;6220738911905 -52 27023657272348672;4944017066319 -52 270236572723\
    45088;8361067639345 -52 27023657272344640;-3773648219923 -51 27023657272344577;-1022194162\
    1605 -52 27023657270247936;-17761493191567 -52 27023657270247488;747413466633 -52 27023657\
    219919872;7705448349429 -52 27023657219916288;9405394354211 -51 27023657219915840;-8606143\
    172163 -51 27023657219915777;-10651040676917 -52 27023657215725568;2388791169071 -52 27023\
    657215721480;-7485841523105 -52 27023657215721473;-1093253718229 -50 27023657211531264;202\
    53344033697 -52 27023657211527169;-7623110769829 -52 27023657207336960;-1238219651269 -51 \
    27023657207333376;16857380470143 -52 27023657207332928;2641692922489 -50 27023657207332872\
    \x3b216068568757 -50 27023657207332865;148224858189 -49 27023657205239808;-4375072587953 -\
    51 27023657205236224;-3597726880257 -51 27023657205235776;-16877731100067 -52 270236572052\
    35713;30367849857 -48 27023657203142656;-5487011367553 -51 27023657203139072;492205011151 \
    -49 27023657203138624;3976043496279 -52 27023657203138561;-1658880948699 -52 2702365720104\
    5504;30858598173 -46 27023657201041409;9825407417333 -51 27023655676444672;-4418482657301 \
    -52 27023655676412416;2593220820353 -47 27023655676411968;3050123620463 -51 27023655542226\
    944;-7755212917033 -52 27023655542194688;-32273616912153 -51 27023655542194240;27181340362\
    741 -51 27023655540129792;257417858993 -45 27023655540097088;-1930528395391 -51 2702365540\
    8009216;2903049422225 -50 27023655407976960;-9103903574909 -50 27023655407976512;143220566\
    00441 -50 27023655403814912;2972837989727 -50 27023655403782208;15857615423677 -50 2702365\
    5399620608;53212241423943 -52 27023655399587904;760149993211 -49 27023655273791488;-103835\
    05818331 -52 27023655273759232;-60725762793281 -52 27023655273758784;2409465267305 -49 270\
    23655271694336;1646201307993 -51 27023655271662080;-19178202551067 -51 27023655271661632;-\
    1795570721721 -51 27023655269564928;-3385853434823 -52 27023655269564480;1161525395521 -4\
    7 27023655265402880;2768377048019 -50 27023655265370624;-1352738388097 -49 270236552653701\
    76;61991035443679 -52 27023655263305728;-5822204488927 -50 27023655263273472;4002165928790\
    7 -52 27023655263273024;-43270302889 -46 27023655261176320;-1341494883 -46 270236552611758\
    72;1529598873185 -50 27023655206682624;-9575646188257 -52 27023655206650368;2292055156411\
    7 -52 27023655206649920;5041534649811 -50 27023655202488320;-17159213667387 -52 2702365520\
    2456064;335393149915 -46 27023655202455616;2526226527115 -50 27023655198294016;53491275441\
    33 -51 27023655198261760;31634762272501 -51 27023655198261312;-750417682461 -49 2702365519\
    4099712;-16488941666057 -52 27023655194067456;27987124508661 -52 27023655194067008;1414690\
    186519 -49 27023655192002560;407177185233 -49 27023655191970304;26296664869943 -52 2702365\
    5191969856;2440547661429 -51 27023655139573760;7142017117511 -51 27023655139541504;-417720\
    1476143 -48 27023655139541056;-91687749119 -51 27023655135379456;-4066882345675 -51 270236\
    55135347200;1316341113617 -49 27023655135346752;2944467516737 -51 27023655131185152;-11757\
    189319935 -52 27023655131152896;44349122869367 -52 27023655131152448;19190263986075 -51 27\
    023655126990848;-9356401137997 -52 27023655126958592;-351867122177 -48 27023655126958144;-\
    2178542036769 -50 27023655124893696;8560064727461 -51 27023655124861440;5320243964117 -51 \
    27023655124860992;33643037552813 -52 27023655122796544;-17893284577647 -52 270236551227642\
    88;31568669006047 -52 27023655122763840;-4533714643009 -51 27023653126307840;-379944997241\
    1 -52 27023653126279168;-108631337563 -52 27023653126275080;-1590315871041 -50 27023653126\
    275073;-1555153827763 -51 27023653124182016;17313981294603 -52 27023653124177921;-11699703\
    142861 -52 27023653122084864;11863904569639 -52 27023653122080776;3293314894409 -51 270236\
    53115822080;179310463795 -47 27023653115793408;-12313540899131 -52 27023653115789313;-2824\
    78692045 -49 27023653113724928;-1633641215123 -52 27023653113696256;239293847227 -48 27023\
    653113692168;24327598397 -52 27023653059170304;3785038173659 -52 27023653059166209;6189311\
    66051 -52 27023653055004672;-4130506487405 -50 27023653054976000;-20555915515647 -52 27023\
    653054971912;-22843242635839 -51 27023653054971905;16366680810725 -52 27023653050781696;28\
    456472415831 -52 27023653050777601;-2834036924609 -50 27023653046616064;-1977352134605 -4\
    9 27023653046587392;-79734189617231 -52 27023653046583304;-6986527925161 -51 2702365304658\
    3297;608260439719 -49 27023653044490240;10967671535599 -52 27023653044486145;377981440909\
    3 -52 27023652924952576;-3572463349077 -52 27023652924948481;3101293388861 -52 27023652912\
    398336;4921623220981 -49 27023652912369664;-32733077583431 -52 27023652912365576;-27446064\
    74975 -49 27023652912365569;-825652349115 -51 27023652910301184;1944404165119 -51 27023652\
    910272512;-1866014834903 -50 27023652910268417;7748243881851 -51 27023652906078208;-113453\
    9921231 -52 27023652906074113;28213044622085 -52 27023589104418880;6532833865801 -51 27023\
    588970205184;2824038949667 -52 27023588970201152;-2292056836697 -50 27023588970201096;-294\
    95610551623 -52 27023588970201089;757041228795 -50 27023588968108032;21054254235575 -52 27\
    023588968104000;169371433751 -45 27023588968103937;8064836380579 -51 27023588966010880;158\
    76204744435 -52 27023588966006792;-8846592674487 -52 27023588701769728;18167422114625 -51 \
    27023588701765696;-22737102400677 -52 27023588701765640;-3340561013707 -52 270235887017656\
    33;2134351776569 -52 27023588699672576;973635058911 -49 27023588699668544;5181091999543 -5\
    2 27023588699668488;-32725902755 -51 27023588699668481;399097228599 -47 27023588697575424;\
    12026143892109 -52 27023588697571392;5651790544663 -52 27023588697571336;-6053658281223 -5\
    1 27023588691283968;73385640167757 -52 27023588691279936;-6843129001325 -52 27023588691279\
    873;-2756642279507 -50 27023588689186816;-2057481331071 -52 27023588689182784;-62430440714\
    51 -52 27023588689182728;2540898146921 -51 27023588567552000;1881418486129 -48 27023588567\
    548416;-1292136353273 -52 27023588567547968;236236100079 -52 27023588567547905;-2961266940\
    5343 -52 27023588563357696;-12200946390807 -52 27023588563354112;586202098163 -47 27023588\
    563353664;-5810230888265 -52 27023588563353608;4303058501187 -52 27023588563353601;5331926\
    1581965 -52 27023588554969088;656222669717 -50 27023588554965504;-15226436552495 -51 27023\
    588554965056;14792293997599 -52 27023588554965000;9764734364373 -51 27023588554964993;-112\
    78026684209 -52 27023588552871936;-7583520595039 -52 27023588552867904;-6147734605797 -50 \
    27023588552867841;-5704950533997 -51 27023588550774784;47314374400747 -52 2702358855077120\
    0;8325906857253 -52 27023588550770752;-6394078159669 -50 27023588550770689;205447054839 -4\
    8 27023588500443136;6114967604815 -52 27023588500439104;-7814508829055 -52 270235885004390\
    41;1453149655945 -49 27023588496248832;-1622775647431 -51 27023588496244800;1365391900334\
    3 -52 27023588496244744;-12560075503371 -51 27023588496244737;-2251279320961 -52 270235884\
    87860224;19864194424449 -50 27023588487856192;-34975992475601 -52 27023588487856136;-35712\
    91769519 -51 27023588487856129;-2960255859065 -52 27023588483665920;4468246148245 -50 2702\
    3588483662336;-1039237889039 -51 27023588483661888;-309204941037 -47 27023588483661825;-28\
    466035528229 -52 27023588481568768;30577420322991 -51 27023588481564736;-514090632005 -50 \
    27023588481564673;15054628692603 -52 27023586822717504;40532962080815 -52 2702358655218489\
    6;2559087972957 -51 27023586550087744;-40888025853593 -52 27023586415870464;-1740503162269\
    1 -51 27023586415870016;26157778818751 -52 27023580380270592;3368221512825 -49 27023580380\
    266504;-13966602371657 -51 27023580380266497;8224042050663 -52 27023580111835136;-29758818\
    75823 -49 27023580111831048;5300611182773 -51 27023580111831041;384602065599 -51 270235799\
    77617408;-28020525566237 -52 27023579977613313;-2081303334343 -49 27023579910508544;-33464\
    1539995 -47 27023579910504449;-384494456143 -51 27023245507035200;-6399740887509 -52 27023\
    245372817472;-6985435831689 -52 27023245238600192;2661746312721 -51 27023245238599744;9777\
    068005965 -52 27023245171490880;-14691932801867 -52 27023245167296576;258825080607 -51 270\
    23245163102720;17777449875709 -52 27023245163102272;-10068820009057 -51 27023245104382016;\
    -421939142291 -51 27023245100187712;-2174056131975 -51 27023245095993856;8299372099011 -5\
    1 27023245095993408;-335158294261 -47 27023245093896256;-527577017755 -48 2702324509179910\
    4;-2867953808739 -52 27023244970164736;-20614059958749 -52 27023244970164288;-143547520920\
    95 -52 27023244965970432;-3282045934453 -52 27023244965969984;376222223129 -51 27023244963\
    873280;-238138218695 -48 27023244963872832;-2917352685199 -52 27023244961776128;-154013920\
    70391 -52 27023244961775680;292490597719 -49 27023244959678976;-41760620765 -51 2702324495\
    9678528;995289585213 -50 27023244957581824;-1294807282917 -50 27023244957581376;9530613548\
    513 -51 27023244955484224;-11422939408283 -52 27023244953387520;-2693685796167 -50 2702324\
    4953387072;-1041490401877 -50 27023244903055424;1206793043909 -51 27023244892569664;-10490\
    593062127 -52 27023244890472512;1758418570895 -51 27023244886278656;-4246719667323 -52 270\
    23244886278208;9015816872839 -51 27023243359551552;2053202152481 -51 27023243225333824;745\
    59602563 -52 27023243091116544;-1002060724709 -52 27023243091116096;2749652898579 -49 2702\
    3243024007232;-3421111342105 -52 27023243019812928;1438314662425 -50 27023243015619072;251\
    1906925875 -49 27023243015618624;649421213619 -50 27023242956898368;-2966814643537 -51 270\
    23242952704064;-7537220726819 -52 27023242948510208;-7686425087501 -52 27023242948509760;1\
    169696824431 -52 27023242946412608;1192543635825 -52 27023242944315456;-9601697453983 -52 \
    27023242822681088;-7199512946899 -51 27023242822680640;-269165562981 -51 27023242818486784\
    \x3b-202525873729 -47 27023242818486336;7241982453033 -52 27023242816389632;-947022213520\
    3 -51 27023242816389184;-15145883602933 -52 27023242814292480;-1068750531795 -50 270232428\
    14292032;-3836232178037 -52 27023242812195328;-91462060613 -50 27023242812194880;190314253\
    3787 -50 27023242810098176;9559852384749 -52 27023242810097728;337918366585 -48 2702324280\
    8000576;-129969756569 -46 27023242805903872;10010412032743 -52 27023242805903424;199152676\
    56093 -52 27023236782915584;2082776683055 -51 27023236782886912;-7651356675033 -51 2702323\
    6782882880;-50335762321631 -52 27023236782882824;-10894048964801 -51 27023236782882817;270\
    0045998573 -48 27023236782882816;-1841747870597 -48 27023236778721280;-3237850986603 -51 2\
    7023236778692608;-6907261396729 -51 27023236778688576;15404655081729 -52 27023236778688520\
    \x3b-3436377594405 -49 27023236778688513;16538429309231 -51 27023236778688512;-44369836264\
    265 -52 27023236715806720;4291729923787 -51 27023236715778048"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "8492901325623 -51 2702323671\
    5774016;64248942559281 -52 27023236715773960;-30130196551231 -51 27023236715773953;6929781\
    080481 -49 27023236715773952;-57391553515 -47 27023236711612416;4152847306829 -49 27023236\
    711583744;3067642358721 -49 27023236711579712;28252842542967 -51 27023236711579656;-930240\
    9491187 -51 27023236711579649;-5975841673555 -50 27023236711579648;-28760658231521 -51 270\
    23236709515264;-7201849688317 -51 27023236709486592;-13312658256503 -51 27023236709482560;\
    2247381223733 -51 27023236709482504;21404549694359 -51 27023236709482497;19708841884305 -5\
    0 27023236709482496;-20328610103651 -52 27023236644503552;-11055193867827 -51 270232366444\
    74880;-66003806821 -49 27023236644470848;-3415224946317 -50 27023236644470792;532736792840\
    1 -50 27023236644470785;13629424126057 -51 27023236644470784;37585731036397 -52 2702323664\
    2406400;-1617917253297 -49 27023236642377728;-1177565505357 -47 27023236642373696;32104455\
    79143 -50 27023236642373640;-1304867692731 -48 27023236642373633;21197308393187 -51 270232\
    36642373632;-16196438921937 -51 27023236581588992;-375934265387 -48 27023236581560320;-102\
    20225452059 -49 27023236581556288;-68026537014205 -52 27023236581556232;16198034128601 -4\
    9 27023236581556225;-6163859651597 -47 27023236581556224;13609774548913 -51 27023236577394\
    688;13156770834173 -51 27023236577366016;-13654005287437 -50 27023236577361984;-6640614769\
    915 -51 27023236577361928;13240073495181 -51 27023236577361921;5593348433021 -49 270232365\
    77361920;-27281858396589 -51 27023236575297536;1978919262193 -48 27023236575268864;2886752\
    5624535 -51 27023236575264832;-23013621291657 -52 27023236575264776;-27194619771447 -51 27\
    023236575264769;-99677221827895 -51 27023236575264768"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem leftWindowLength5 :
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2397).take 304) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows).drop 349).take 304 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 349 304 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.leftWindowLength4
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 16732).take 242) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows).drop 348).take 242 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 348 242 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 546
    (certificateNumeral% "102418366986847353469487134195545687310428344726168793572229750585933\
    2777447630297459113104169445919195026083231691472386917116405540855892710403158165557102\
    3600775830336416286921475645690669058152305427695702159284914448260988937322234255193099\
    7683148141280972390243598600372182260036258367075662971884886")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2397).take 304)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 16732).take 242) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-1420609034187 -51 27023236573200384;\
    6861709033611 -51 27023236573171712;18713753353349 -50 27023236573167680;-2488745742643 -5\
    1 27023236573167624;-17710771557657 -51 27023236573167617;-38860854519425 -51 270232365731\
    67616;-9507201870787 -51 27023236571103232;-15654524068517 -51 27023236571074560;-14732378\
    111861 -50 27023236571070528;7655914332513 -51 27023236571070472;4941826174605 -51 2702323\
    6571070465;27107991857013 -50 27023236571070464;-5202935401653 -50 27023236514480128;-1861\
    4058627981 -51 27023236514451456;913620958505 -46 27023236514447424;1637172396783 -49 2702\
    3236514447368;-481914115307 -49 27023236514447361;44367260749417 -51 27023236514447360;161\
    17783533399 -52 27023236510285824;-1041249352469 -49 27023236510257152;6122004105985 -50 2\
    7023236510253120;-79758151979923 -52 27023236510253064;23757128186681 -51 2702323651025305\
    7;6941899670485 -49 27023236510253056;-7362466291285 -52 27023236508188672;-4740201102387 \
    -51 27023236508160000;57908508422473 -51 27023236508155968;4912554827611 -49 2702323650815\
    5912;-12879923963057 -49 27023236508155905;-23450109306593 -51 27023236508155904;317437994\
    21365 -52 27023236506091520;84496643547 -46 27023236506062848;-206152514367 -49 2702323650\
    6058816;-383810565949 -48 27023236506058760;-9790872715 -47 27023236506058753;20082034892\
    9 -47 27023236506058752;-5114093735559 -49 27023236503994368;-2368897127379 -48 2702323650\
    3965696;-4790381880331 -49 27023236503961664;-27512104965179 -52 27023236503961608;3350507\
    7460493 -51 27023236503961601;-15341927945793 -51 27023236503961600;11331297441629 -52 270\
    23236501897216;14685171048163 -51 27023236501868544;-2529195015193 -50 27023236501864512;-\
    41552275632529 -52 27023236501864456;-3256330701925 -51 27023236501864449;511817080117 -4\
    7 27023236501864448;5323994795465 -50 27023236376068096;8344129201741 -50 2702323637603942\
    4;-2916177329975 -51 27023236376035392;-12232478537501 -51 27023236376035336;146304219217\
    9 -51 27023236376035329;-3076571990205 -51 27023236376035328;-69641837365 -48 270232363739\
    70944;4209182533827 -49 27023236373942272;4906506200795 -49 27023236373938240;-33626905637\
    721 -52 27023236373938184;-12732670127995 -50 27023236373938177;-9987704196079 -49 2702323\
    6373938176;-11205504703591 -51 27023236369776640;-3774973488883 -50 27023236369747968;-283\
    3886387583 -51 27023236369743936;15305416589643 -50 27023236369743880;6923078958057 -49 27\
    023236369743873;-1037322852963 -48 27023236369743872;-7401748014905 -51 27023236367679488;\
    7062362061673 -50 27023236367650816;-2054702641389 -49 27023236367646784;-7430647576011 -5\
    0 27023236367646728;-4241682755543 -51 27023236367646721;-13018372804793 -51 2702323636764\
    6720;-8483948461425 -52 27023236313153536;-1305230111353 -51 27023236313124864;16426852359\
    215 -51 27023236313120832;4576547977579 -51 27023236313120776;-4175937111415 -51 270232363\
    13120769;17313157238601 -51 27023236313120768;418693907025 -47 27023236308959232;-10591746\
    906695 -51 27023236308930560;-11513566936611 -51 27023236308926528;-550828232443 -46 27023\
    236308926472;9356170897899 -51 27023236308926465;-8234116518977 -50 27023236308926464;1869\
    371043435 -52 27023236306862080;-20496884731795 -51 27023236306833408;9166392722385 -51 27\
    023236306829376;-1072292940735 -47 27023236306829320;31232664747 -49 27023236306829313;-15\
    050151578609 -49 27023236306829312;-253787379783 -49 27023236304764928;-2642128074695 -49 \
    27023236304736256;-3475517184309 -51 27023236304732224;-19723897682519 -52 270232363047321\
    68;-1228951349459 -50 27023236304732161;16830641532837 -50 27023236304732160;-361853532672\
    35 -51 27023236302667776;19709385370029 -51 27023236302639104;9667546973469 -49 2702323630\
    2635072;-27869623069835 -52 27023236302635016;25182676151129 -51 27023236302635009;-141915\
    0534497 -47 27023236302635008;-14654714224727 -52 27023236300570624;99514775343 -51 270232\
    36300541952;-3973585332339 -51 27023236300537920;6519752975051 -52 27023236300537864;-4131\
    608466133 -51 27023236300537857;324514558135 -44 27023236300537856;-9479657247053 -51 2702\
    3236296376320;299820595455 -51 27023236296347648;997602424405 -47 27023236296343616;106336\
    76082451 -50 27023236296343560;-5851086886097 -50 27023236296343553;-6692205255569 -50 270\
    23236296343552;12149618437387 -51 27023236294279168;797739055055 -47 27023236294250496;692\
    191009039 -50 27023236294246464;21522465681023 -52 27023236294246408;14716855781069 -51 27\
    023236294246401;16941797995993 -50 27023236294246400;-8704898528579 -52 27023234769620992;\
    -4037605237123 -50 27023234769616960;-7297293123285 -52 27023234635403264;6818628326221 -5\
    2 27023234635399232;120103858863 -52 27023234568294400;699548050995 -48 27023234568290368;\
    -932403126099 -49 27023234564100096;-13771320386329 -52 27023234564096064;-7931154612093 -\
    52 27023234562002944;-9727930920941 -52 27023234561998912;-7879898648279 -52 2702323450118\
    5536;6163605271637 -50 27023234501181504;1588251420055 -52 27023234496991232;878049300032\
    5 -52 27023234496987200;-657607390701 -50 27023234494894080;5934828958415 -51 270232344948\
    90048;11732098919619 -52 27023234492796928;2340607982421 -52 27023234492792896;-1180404044\
    017 -49 27023234434076672;35365161652855 -51 27023234434072640;-600144482119 -51 270232344\
    29882368;-28349908580927 -51 27023234429878336;-31977356505 -43 27023234427785216;10785912\
    2717 -49 27023234427781184;5962073211155 -51 27023234425688064;-12477750811657 -51 2702323\
    4425684032;1966361075863 -50 27023234366967808;4807944205223 -51 27023234366963776;-958491\
    351801 -50 27023234360676352;-2556573939021 -52 27023234360672320;5079693787353 -52 270232\
    34358579200;-2377745597563 -52 27023234358575168;7696448559909 -49 27023234356482048;-2490\
    6780038851 -51 27023234356478016;3097572113007 -50 27023234232750080;-2481623951427 -51 27\
    023234232746048;19423042005533 -52 27023234228555776;18365288972147 -52 27023234228551744;\
    -4227715462475 -52 27023234226458624;5995867776119 -52 27023234226454592;29721206213635 -5\
    2 27023234224361472;744423547103 -52 27023234224357440;164491770371 -51 27023234222264320;\
    16808909363259 -51 27023234222260288;-559487744633 -52 27023234220167168;-1350196452169 -5\
    1 27023234220163136;7026566876027 -51 27023234215972864;4527690386535 -52 2702323421596883\
    2;3541923892685 -50 27023232622133312;-9239404419983 -52 27023232487948288;3884277026781 -\
    50 27023232487919616;1261514228115 -49 27023232487915584;-3517857143115 -49 27023232487915\
    528;-27356616628381 -51 27023232487915521;16005182742507 -51 27023232487915520;-1968360095\
    7531 -52 27023232483753984;1408806833049 -49 27023232483725312;3845424594877 -51 270232324\
    83721280;-29580810446661 -52 27023232483721224;1793614494455 -48 27023232483721217;2546421\
    7829767 -51 27023232483721216;-320006381911 -47 27023232353730560;-341297791115 -48 270232\
    32353701888;7405365870599 -50 27023232353698304;-2299600487025 -51 27023232353697856;77714\
    44632229 -50 27023232353697800;5724138374435 -50 27023232353697793;31821914500457 -50 2702\
    3232353697792;4506904956563 -50 27023232349536256;-746021978757 -46 27023232349507584;3774\
    932758413 -50 27023232349504000;-16341694732013 -52 27023232349503552;2671925381311 -51 27\
    023232349503496;-8032206812331 -50 27023232349503489;-57112697355935 -51 27023232349503488\
    \x3b-15017548596575 -52 27023232347439104;-4592359844087 -51 27023232347410432;-3202065088\
    7 -46 27023232347406400;-13799466039797 -52 27023232347406344;-34422200317909 -51 27023232\
    347406337;39467000687013 -51 27023232347406336;29146772011811 -52 27023232345341952;392824\
    7244869 -49 27023232345313280;-8299128390475 -49 27023232345309696;8194742870383 -52 27023\
    232345309248;21617936708865 -52 27023232345309192;13380467100537 -51 27023232345309185;338\
    38985215135 -50 27023232345309184;47565308183501 -52 27023232286621696;-4489262477801 -50 \
    27023232286593024;1422134456879 -47 27023232286588992;-12087646216577 -51 2702323228658893\
    6;9649836704137 -50 27023232286588929;-44589968553589 -51 27023232286588928;8395754468327 \
    -50 27023232282427392;-19776072470263 -51 27023232282398720;-372626723333 -51 270232322823\
    94688;-17508466020469 -52 27023232282394632;-9966910386167 -50 27023232282394625;-25443764\
    239821 -51 27023232282394624;18499096889603 -52 27023232278233088;-12917820913505 -50 2702\
    3232278204416;-56244279390245 -51 27023232278200832;-9319385318383 -50 27023232278200384;-\
    25182074289373 -52 27023232278200328;69835721236373 -51 27023232278200321;-30814310146617 \
    -51 27023232278200320;7001046849945 -49 27023232276135936;5005855307597 -49 27023232276107\
    264;-6266510531511 -49 27023232276103232;137654466467 -49 27023232276103176;1567440561801\
    5 -50 27023232276103169;-39579778968145 -50 27023232276103168;4184940631383 -50 2702323221\
    9512832;-5361606917123 -50 27023232219484160;1856298599575 -50 27023232219480128;-27191392\
    92221 -52 27023232219480072;471132697919 -47 27023232219480065;-4680431364383 -50 27023232\
    219480064;57412961944515 -52 27023232215318528;-6164458288571 -49 27023232215289856;-34878\
    975270857 -51 27023232215285824;3675537889529 -52 27023232215285768;6347371221367 -50 2702\
    3232215285761;20207524585205 -50 27023232215285760;11980623582443 -51 27023232211124224;-9\
    264334487383 -50 27023232211095552;39153516042965 -51 27023232211091968;39566389260301 -5\
    2 27023232211091520;69143126500861 -52 27023232211091464;-6208926524615 -50 27023232211091\
    457;59550065901835 -50 27023232211091456;24575162921457 -50 27023232209027072;-12826555586\
    509 -50 27023232208998400;7909200987183 -49 27023232208994368;2483265963771 -51 2702323220\
    8994312;1254062281203 -50 27023232208994305;251907612017 -51 27023232208994304;23701286259\
    369 -51 27023232206929920;-461012735659 -51 27023232206901248;8193776205251 -50 2702323220\
    6897216;-1642860693333 -48 27023232206897160;-4343272087847 -51 27023232206897153;18753270\
    235735 -51 27023232206897152;43288556482087 -52 27023232018186240;-918319005583 -49 270232\
    32018157568;-1700091795739 -51 27023232018153536;-7365279582609 -52 27023232018153480;2382\
    66407179 -46 27023232018153473;-16864297754485 -51 27023232018153472;-22248767374243 -52 2\
    7023232013991936;4657977346103 -49 27023232013963264;13518752600377 -51 27023232013959232;\
    -22750630956887 -52 27023232013959176;25267656071 -45 27023232013959169;23014811607449 -5\
    0 27023232013959168;28730077873609 -52 27023232009797632;22003092172863 -51 27023232009768\
    960;20661117459735 -51 27023232009765376;-2753538175701 -48 27023232009764928;-14851891066\
    063 -51 27023232009764872;7378078788749 -50 27023232009764865;-11047285600211 -51 27023232\
    009764864;2762197247025 -52 27023232007700480;-12927883654545 -50 27023232007671808;249902\
    09178021 -51 27023232007667776;-18965100588509 -50 27023232007667720;-1160067911011 -50 27\
    023232007667713;62175605823689 -51 27023232007667712;1733292353691 -50 27023232005603328;-\
    44977138821821 -51 27023232005574656;-29098483214865 -51 27023232005570624;6989638230917 -\
    50 27023232005570568;7281489669479 -51 27023232005570561;-20012292710835 -50 2702323200557\
    0560;-8573697490987 -50 27023231999311872;10298464162315 -50 27023231999283200;34607621310\
    157 -52 27023231999279168;-34062784860843 -52 27023231999279112;82614474767 -48 2702323199\
    9279105;-1088778154177 -50 27023231999279104;442371261291 -46 27023227991654400;5265365462\
    141 -50 27023227991625728;-4122160949133 -51 27023227991621696;-7013428073637 -51 27023227\
    991621640;-2850091556893 -50 27023227991621633;11349842167403 -50 27023227991621632;-43025\
    365024453 -51 27023227987431424;-9352130041869 -51 27023227987427392;3622258615131 -50 270\
    23227987427329;100593137449281 -51 27023227987427328;2416448240315 -50 27023227981168640;1\
    0043559868131 -51 27023227981139968;2113655832417 -49 27023227981135936;-34410011563621 -5\
    1 27023227981135880;14440771830713 -51 27023227981135873;-116800413856635 -51 270232279811\
    35872;-13342255013501 -51 27023227790327808;-15421881026453 -51 27023227790299136;36338077\
    34397 -50 27023227790295552;9484886583251 -50 27023227790295048;1036771521583 -47 27023227\
    790295041;-29955633719521 -51 27023227790295040;4604298359649 -51 27023227786133504;910902\
    3884707 -50 27023227786104832;-5552450098791 -49 27023227786101248;-4896453900603 -51 2702\
    3227786100800;-9546839981489 -51 27023227786100744;41721812842525 -51 27023227786100737;-2\
    664785319939 -49 27023227786100736;-2887551603457 -50 27023227784007680;381195203187 -46 2\
    7023227784003648;2603395553353 -49 27023227784003585;-3896348454949 -49 27023227784003584;\
    -2898715615219 -51 27023227781910528;-3994335492703 -50 27023227781906944;477408193613 -4\
    7 27023227781906433;-5313740516697 -51 27023227781906432;46050899504459 -51 27023227779842\
    048;6782005250321 -51 27023227779813376;5135654485037 -50 27023227779809792;3497070263121 \
    -51 27023227779809344;5955611948091 -51 27023227779809288;-36010774924699 -51 270232277798\
    09281;147380079951399 -51 27023227779809280;-2917940562461 -49 27023227775647744;-13978643\
    54595 -49 27023227775619072;2445225588695 -50 27023227775615040;-5324469949853 -51 2702322\
    7775614984;-8698361756163 -51 27023227775614977;-7105715015811 -48 27023227775614976;-1891\
    2831397101 -51 27023227773550592;-2266537661251 -49 27023227773521920;-2184431140549 -51 2\
    7023227773518336;1928729427237 -50 27023227773517832;1964366561427 -49 27023227773517825;-\
    2135022375301 -50 27023227773517824;-12878016696779 -51 27023227723190272;-4979336617641 -\
    51 27023227723186240;89189398127 -49 27023227723186177;-3077797516557 -48 2702322772318617\
    6;34994442486773 -51 27023227712733184;5399390279389 -50 27023227712704512;4967040452301 -\
    51 27023227712700480;1361082577491 -49 27023227712700424;-3191716332325 -51 27023227712700\
    417;7345311059103 -49 27023227712700416;-4451493505335 -50 27023227706441728;-162123677017\
    43 -51 27023227706413056;4846630477069 -51 27023227706409472;-15144362279717 -51 270232277\
    06409024;3195060658283 -51 27023227706408968;2257561481151 -50 27023227706408961;-36892149\
    438829 -50 27023227706408960;-567997688131 -48 27023227704315904;-3737131291735 -51 270232\
    27704311872;3382798793783 -49 27023227704311809;-178315088783 -45 27023227704311808;-27961\
    56561131 -51 27023107933864448;-951187172379 -51 27023107933863944;-7006187533513 -52 2702\
    3107929673728;13363676813433 -52 27023107929669640;387489072547 -49 27023107795456000;-424\
    381450279 -50 27023107795451912;12196980837705 -52 27023107728347136;-6943718818407 -51 27\
    023107728343552;-25280824048153 -52 27023107728343104;8652424834421 -51 27023107728343048;\
    208084825873 -49 27023107724149248;-3451802081 -46 27023107724148744;-476475864445 -51 270\
    23107598323712;-14854573818969 -52 27023107598320128;-7405254433829 -52 27023107598319680;\
    7178358427765 -52 27023107598319624;-31767352793 -43 27023107594129408;-8737624629311 -51 \
    27023107594125824;-1926551086485 -50 27023107594125376;10102435179549 -52 2702310759412532\
    0;-1604450526429 -51 27023107589935104;3232544870119 -49 27023107589931520;15215734054389 \
    -52 27023107589931072;6123484757337 -52 27023107589931016;-6960823747757 -52 2702310758783\
    7952;-42918037243 -47 27023107587834368;-8649510090157 -52 27023107587833920;-358152055326\
    1 -50 27023107587833864;-1766881754325 -48 27023107585737216;-2367215808963 -49 2702310758\
    5736712;-4346709135297 -52 27023107583643648;-12231726475115 -52 27023107583640064;1057174\
    1457997 -51 27023107583639616;2941608207077 -51 27023107583639560;-7508939077277 -51 27023\
    107464105984;7705448349429 -52 27023107464102400;9405394354211 -51 27023107464101952;-1455\
    293030437 -52 27023107464101896;-946863854145 -50 27023107459911680;11276276080781 -52 270\
    23107459907592;-2658929346617 -51 27023107455717376;11712515013295 -52 27023107455713288;-\
    1103332076517 -52 27023107453620224;2490703481145 -52 27023107453616640;6240436022055 -51 \
    27023107453616192;6290745892965 -51 27023107453616136;4944017066319 -52 27023107451523072;\
    -4967142783683 -52 27023107451519488;4376508426033 -52 27023107451519040;8361067639345 -5\
    2 27023107451518984;-986069856795 -50 27023107449425920;-4375072587953 -51 270231074494223\
    36;-3597726880257 -51 27023107449421888;-8002429741077 -52 27023107449421832;-548701136755\
    3 -51 27023107447325184;492205011151 -49 27023107447324680;-10221941621605 -52 27023107445\
    231616;-17761493191567 -52 27023107445227528;-4144894272237 -51 27023103638929408;-9085739\
    2785955 -52 27023103638900736;564389111061 -45 27023103638897152;-1696472486945 -51 270231\
    03638896648;-14563774747155 -49 27023103638896641;-39486627350519 -50 27023103638896640;27\
    89314133257 -52 27023103634735104;-12639042390997 -52 27023103634706432;73726082741 -48 27\
    023103634702848;-105247897513 -43 27023103634702344;-800175253383 -49 27023103634702337;41\
    496276734533 -51 27023103634702336;-3245158896175 -52 27023103504711680;1050714473899 -50 \
    27023103504683008;-6655204883207 -50 27023103504679424;3397460015571 -52 27023103504678920\
    \x3b-35088099156857 -51 27023103504678913;73129878737281 -50 27023103504678912;-1977148257\
    37 -45 27023103500517376;-8632351564763 -49 27023103500488704;9449615973465 -50 2702310350\
    0485120;18228061834061 -50 27023103500484616;-60667895471557 -51 27023103500484609;-136124\
    310866837 -51 27023103500484608;39721343203911 -51 27023103496323072;-393533706573 -48 270\
    23103496294400;-27291194455229 -49 27023103496290816;43121063154259 -52 27023103496290312;\
    76975144173801 -50 27023103496290305;36918416870221 -49 27023103496290304"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "54744337592669 -\
    52 27023103437602816;25925245204071 -51 27023103437574144;14922728559503 -50 2702310343757\
    0560;-207790474083057 -52 27023103437570056;39729777342097 -51 27023103437570049;154393883\
    91347 -51 27023103437570048;-38201802444391 -51 27023103433408512;27314938526941 -52 27023\
    103433379840;-23267740754139 -51 27023103433376256;-10758102274921 -51 27023103433375752;7\
    8287350290557 -51 27023103433375745;-55882662944891 -50 27023103433375744;43632032398611 -\
    52 27023103429214208;134661917358681 -51 27023103429185536;90132352414093 -50 270231034291\
    81952;-78951011270413 -51 27023103429181448;-154864215665921 -51 27023103429181441;-131817\
    767536149 -51 27023103429181440;5813747325041 -49 27023103427117056;-21436824722489 -50 27\
    023103427088384;-89588699331901 -51 27023103427084800;33128589451721 -51 27023103427084296\
    \x3b10258972551683 -49 27023103427084289;141118602321013 -51 27023103427084288;32989017596\
    55 -49 27023103370493952;-111277060475883 -52 27023103370465280;-115734923421 -47 27023103\
    370461696;18747745868369 -52 27023103370461192;25161295104031 -51 27023103370461185;-51802\
    650333373 -50 27023103370461184;50523882534823 -52 27023103366299648;12702600514109 -52 27\
    023103366270976;35428033976349 -51 27023103366267392;-18524840296347 -50 27023103366266888\
    \x3b5393587934013 -49 27023103366266881;20698144184229 -51 27023103366266880;693783522929\
    5 -49 27023103362105344;-2628116652633 -48 27023103362076672;42314057718873 -50 2702310336\
    2073088;93506988022571 -52 27023103362072584;-13658306345461 -50 27023103362072577;-144067\
    83438189 -48 27023103362072576;-71847922189475 -52 27023103360008192;27291807515367 -51 27\
    023103359979520;-10961038188283 -51 27023103359975936;-21486916292025 -51 2702310335997543\
    2"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2701).take 194) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows).drop 141).take 194 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 141 194 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 16974).take 432) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows).drop 78).take 432 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 78 432 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 626
    (certificateNumeral% "108388384614775358412708699847916861409502428556802131116530444893809\
    7102040307968394490954396960090666612060029391246733140734093537383891084277436407071108\
    7966409770248586966859785274430506947312320805145275767284876609584739876732384202533946\
    4108921004091778099390187527396024096119523788951276558602294614")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2701).take 194)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 16974).take 432) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-18678345917001 -51 27023103359975425\
    \x3b17939048270831 -51 27023103359975424;-7470830436465 -50 27023103357911040;124835292744\
    79 -51 27023103357882368;-28231763294389 -51 27023103357878784;13004202923451 -51 27023103\
    357878280;6158831987361 -50 27023103357878273;3473020036979 -50 27023103357878272;-1795570\
    721721 -51 27023103303356416;-3385853434823 -52 27023103303352328;22034777365265 -51 27023\
    103299190784;18106064533063 -51 27023103299162112;16828819813115 -51 27023103299158528;-10\
    91026419749 -52 27023103299158024;4092784324231 -49 27023103299158017;54700226308371 -51 2\
    7023103299158016;-19238244352951 -51 27023103294996480;-1993515394489 -50 2702310329496780\
    8;-9241704154623 -51 27023103294964224;6785973266355 -52 27023103294963720;-9468758335283 \
    -51 27023103294963713;-174382896333 -46 27023103294963712;7598356684319 -51 27023103292899\
    328;-1792496844543 -51 27023103292870656;18975950911111 -50 27023103292867072;628534335977\
    53 -52 27023103292866568;-2485700985547 -48 27023103292866561;-4436180134239 -47 270231032\
    92866560;-7130045969341 -52 27023103290802176;-48872769552051 -52 27023103290773504;-25858\
    98710729 -50 27023103290769920;85379217377 -51 27023103290769416;-8807721980141 -50 270231\
    03290769409;-1849251544411 -51 27023103290769408;-43270302889 -46 27023103288676352;-13414\
    94883 -46 27023103288672264;74033105670669 -52 27023103169167360;13542014863889 -50 270231\
    03169138688;19264039587965 -51 27023103169135104;-4738556662825 -50 27023103169134600;9066\
    79551963 -45 27023103169134593;-25123971196789 -49 27023103169134592;-44892047088515 -52 2\
    7023103164973056;2847318616819 -49 27023103164944384;-8992006109711 -50 27023103164940800;\
    55670389176537 -51 27023103164940296;14138385041487 -50 27023103164940289;6405265009827 -5\
    1 27023103164940288;23724334663293 -50 27023103160778752;-45212978227723 -52 2702310316075\
    0080;-35822960317557 -50 27023103160746496;-134513530130855 -52 27023103160745992;28085252\
    375971 -50 27023103160745985;26309723304571 -51 27023103160745984;-31451655773251 -50 2702\
    3103158681600;14652118412525 -51 27023103158652928;4034194226563 -47 27023103158649344;-44\
    835421354391 -52 27023103158648840;-36169201171847 -50 27023103158648833;-96985662550449 -\
    51 27023103158648832;617885073145 -51 27023103156584448;13737797431421 -51 270231031565557\
    76;2079823929673 -48 27023103156552192;4585712287253 -48 27023103156551688;-1552419542137 \
    -47 27023103156551681;-4170908517097 -49 27023103156551680;-37319254195829 -52 27023103154\
    487296;-35021069345499 -52 27023103154458624;-1267248380983 -50 27023103154455040;-5640999\
    9125637 -52 27023103154454536;-15559246270163 -50 27023103154454529;33906976936195 -51 270\
    23103154454528;-2354679600779 -49 27023103150292992;-11995081845127 -52 27023103150264320;\
    1314267218725 -51 27023103150260736;-29395409820947 -51 27023103150260232;-7263611435833 -\
    50 27023103150260225;10022734214263 -48 27023103150260224;-9060794730465 -49 2702309075402\
    7520;-43300653605475 -51 27023090753998848;46091889038709 -51 27023090753995264;3579073266\
    43 -44 27023090753994760;-35411253276395 -51 27023090753994753;1145031476863 -46 270230907\
    53994752;2170591606893 -51 27023090749833216;23419667916689 -51 27023090749804544;-2415784\
    469751 -51 27023090749800960;-8466959297109 -50 27023090749800456;14729673927021 -51 27023\
    090749800449;120810892978905 -51 27023090749800448;15726438205483 -51 27023090619809792;-4\
    1839153629501 -51 27023090619781120;-8262777315739 -51 27023090619777536;-7534402220621 -5\
    1 27023090619777032;-13522894457991 -50 27023090619777025;20965149875583 -50 2702309061977\
    7024;17872477778491 -50 27023090615615488;-27719442200063 -51 27023090615586816;-174995526\
    5489 -51 27023090615583232;-347857174777 -48 27023090615582728;-16996260905183 -51 2702309\
    0615582721;-401441599465 -44 27023090615582720;-434948053303 -50 27023090611421184;-193026\
    94574947 -51 27023090611392512;14385522493707 -51 27023090611388928;3326750897815 -51 2702\
    3090611388424;6547047378721 -50 27023090611388417;-17110957376539 -50 27023090611388416;-1\
    6280245210227 -51 27023090552700928;-66591090167181 -51 27023090552672256;3995817838663 -5\
    1 27023090552668672;-69785602081339 -50 27023090552668168;41014201700683 -50 2702309055266\
    8161;-174295339970457 -51 27023090552668160;18704998871429 -51 27023090548506624;-22180286\
    876589 -51 27023090548477952;10993273213591 -51 27023090548474368;-79834670140757 -51 2702\
    3090548473864;90384799622209 -51 27023090548473857;-173129244457919 -51 27023090548473856;\
    10559613233927 -51 27023090544312320;1867338014143 -47 27023090544283648;2279732707859 -4\
    8 27023090544280064;-6649625162521 -49 27023090544279560;121144906587 -49 2702309054427955\
    3;70914693712885 -51 27023090544279552;-16935096056213 -50 27023090542215168;173558740346\
    3 -50 27023090542186496;8784809763779 -50 27023090542182912;7223950818191 -49 270230905421\
    82408;-11987158446213 -50 27023090542182401;14140451365231 -49 27023090542182400;-11313725\
    662581 -51 27023090414288896;-1586651650749 -50 27023090414260224;-13379867907241 -51 2702\
    3090414256640;12664567460077 -51 27023090414256136;-2734692206491 -49 27023090414256129;-2\
    97303486517 -50 27023090414256128;4103467439673 -49 27023090410094592;-3700185525775 -50 2\
    7023090410065920;1884125746181 -51 27023090410062336;4330598727081 -49 27023090410061832;-\
    11640128797235 -50 27023090410061825;-7627157969279 -49 27023090410061824;4025191084069 -5\
    1 27023090407997440;-2580603455061 -50 27023090407968768;7321291413403 -51 270230904079651\
    84;-63784809210193 -51 27023090407964680;59393436169713 -51 27023090407964673;-16944519411\
    525 -50 27023090407964672;1941714750853 -48 27023090351374336;8540230811649 -51 2702309035\
    1345664;-21678320386649 -51 27023090351342080;20178304239379 -51 27023090351341576;1462395\
    1293353 -51 27023090351341569;58970804970527 -50 27023090351341568;19281110170115 -51 2702\
    3090347180032;-15364048138565 -51 27023090347151360;-2014003550075 -50 27023090347147776;3\
    468557947889 -51 27023090347147272;35234998166425 -51 27023090347147265;28279133185603 -5\
    0 27023090347147264;-32785342270937 -51 27023090342985728;14828223572811 -51 2702309034295\
    7056;1766780614861 -50 27023090342953472;-1638834238773 -50 27023090342952968;-70979260505\
    37 -51 27023090342952961;-842205765751 -50 27023090342952960;2829094482657 -51 27023090340\
    888576;1171049842753 -48 27023090340859904;-3964328078559 -51 27023090340856320;-111738136\
    969293 -51 27023090340855816;743465588277 -50 27023090340855809;-30370301167255 -51 270230\
    90340855808;1593297053461 -49 27023090336694272;13083376751307 -51 27023090336665600;-7956\
    216975577 -50 27023090336662016;11804269919975 -51 27023090336661512;-3131642264483 -49 27\
    023090336661505;-16712264340929 -51 27023090336661504;18231997682141 -51 27023090334597120\
    \x3b-1742110965209 -51 27023090334568448;-165025303525 -46 27023090334564864;1777947448260\
    7 -50 27023090334564360;-9461707103723 -51 27023090334564353;12690984284685 -49 2702309033\
    4564352;7634935883817 -50 27023090284265472;-30312428891155 -51 27023090284236800;20064206\
    313963 -50 27023090284233216;-7268668368721 -51 27023090284232712;24040380468023 -51 27023\
    090284232705;-16991324965421 -50 27023090284232704;-16680957161813 -51 27023090280071168;-\
    31333269159457 -51 27023090280042496;22507166589965 -51 27023090280038912;-107427170687 -5\
    0 27023090280038408;-1157665265717 -51 27023090280038401;-27736215196949 -49 2702309028003\
    8400;-8171815426897 -51 27023090275876864;-7910120217705 -49 27023090275848192;-1276066638\
    739 -50 27023090275844608;-9743822020311 -50 27023090275844104;3825503666139 -50 270230902\
    75844097;-20105330098957 -51 27023090275844096;-14724641372097 -51 27023090273779712;-3792\
    371781255 -51 27023090273751040;6390393632431 -49 27023090273747456;17740089292627 -50 270\
    23090273746952;1368309223127 -50 27023090273746945;-11635063234921 -50 27023090273746944;3\
    800650229547 -49 27023090269585408;-2983147473677 -50 27023090269556736;20060130162687 -5\
    1 27023090269553152;-2621289990465 -50 27023090269552648;5204839878905 -50 270230902695526\
    41;-25030936615795 -51 27023090269552640;6589232391121 -49 27023090267488256;-110085440300\
    95 -50 27023090267459584;-3570886066001 -48 27023090267456000;-888312392693 -48 2702309026\
    7455496;-9634638089679 -51 27023090267455489;81830202416765 -51 27023090267455488;20218651\
    133455 -51 27023090265391104;-10406666953109 -51 27023090265362432;-401362197231 -50 27023\
    090265358848;-5485035378245 -51 27023090265358344;-9940451367341 -51 27023090265358337;910\
    5945916231 -48 27023090265358336;-2656482491731 -48 27023088740761600;10649957038501 -51 2\
    7023088740732928;1871472640257 -49 27023088740729344;-3949912879563 -49 27023088740728896;\
    3651459319727 -48 27023088740728833;2098865230069 -51 27023088740728832;-17095594078727 -5\
    1 27023088606543872;-3422410138593 -51 27023088606515200;-4365574470399 -50 27023088606511\
    616;-39316779103321 -51 27023088606511168;-21504334775847 -51 27023088606511105;-345982762\
    5041 -51 27023088606511104;-17827955281173 -51 27023088472326144;46514892509197 -51 270230\
    88472297472;8361320098207 -50 27023088472293888;-650959392205 -46 27023088472293440;-29324\
    471469613 -50 27023088472293377;-51844652587887 -50 27023088472293376;-22597252386209 -52 \
    27023088468131840;23695287624755 -51 27023088468103168;2557225125753 -49 27023088468099584\
    \x3b46900747429707 -52 27023088468099136;19820897883765 -51 27023088468099073;-21227787929\
    633 -50 27023088468099072;164249703497 -44 27023088463937536;2380221356201 -48 27023088463\
    908864;16717723780281 -51 27023088463905280;-314622567625 -46 27023088463904832;8613870815\
    365 -51 27023088463904769;26692158966121 -51 27023088463904768;-5675566471637 -50 27023088\
    405217280;42215969476059 -51 27023088405188608;22248218346707 -51 27023088405185024;328611\
    51517483 -51 27023088405184576;6664218717171 -51 27023088405184513;150727660097295 -51 270\
    23088405184512;22887233912733 -52 27023088401022976;48063430118649 -51 27023088400994304;-\
    6658815283159 -51 27023088400990720;-104836484175911 -52 27023088400990272;32354935775921 \
    -51 27023088400990209;37298818115653 -51 27023088400990208;12953812738683 -51 270230883968\
    28672;-11860779718275 -50 27023088396800000;661230575527 -47 27023088396796416;82306101119\
    19 -49 27023088396795968;-4662226633965 -48 27023088396795905;-27665582981595 -50 27023088\
    396795904;11512145197611 -51 27023088394731520;12357106475567 -49 27023088394702848;279294\
    39609039 -51 27023088394699264;5877601814909 -51 27023088394698816;-16497295939235 -50 270\
    23088394698753;105231555793771 -51 27023088394698752;-10420509139735 -51 27023088270999552\
    \x3b-33498295476119 -51 27023088270970880;745145239483 -51 27023088270967296;637573486493\
    7 -50 27023088270966848;-2424878968959 -49 27023088270966785;-637062496691 -45 27023088270\
    966784;2178585779085 -51 27023088266805248;-1362101339013 -48 27023088266776576;6994552392\
    855 -51 27023088266772992;-8326321249097 -51 27023088266772544;6225126211175 -50 270230882\
    66772481;-3536081887899 -50 27023088266772480;-7542300873913 -50 27023088262610944;8453287\
    584627 -50 27023088262582272;21075251804879 -51 27023088262578688;-5300838576535 -48 27023\
    088262578240;1360027592981 -51 27023088262578177;-3815567718289 -51 27023088262578176;-155\
    00729577385 -51 27023088260513792;9175684400279 -51 27023088260485120;14068140077443 -51 2\
    7023088260481536;14038005025543 -50 27023088260481088;5611747767681 -50 27023088260481025;\
    -95177877196165 -51 27023088260481024;-7447063796093 -51 27023088256319488;17689983078973 \
    -51 27023088256290816;-1120787686783 -48 27023088256287232;-1750562429093 -50 270230882562\
    86784;5103120466595 -51 27023088256286721;-25117816834497 -50 27023088256286720;-163643585\
    81147 -51 27023088203890688;1950575787057 -48 27023088203862016;7107568130793 -51 27023088\
    203858432;21348116052681 -51 27023088203857984;-34361947242051 -51 27023088203857921;-9256\
    5574250469 -51 27023088203857920;2469128702171 -51 27023088199696384;-507496732411 -49 270\
    23088199667712;16946740590575 -50 27023088199664128;23572301924557 -52 27023088199663680;6\
    185613226837 -50 27023088199663617;-7968393758717 -51 27023088199663616;-22252138079167 -5\
    1 27023088195502080;34467939814005 -51 27023088195473408;-102788717685 -46 270230881954698\
    24;6906038720189 -50 27023088195469376;36626479695367 -51 27023088195469313;-4871996948970\
    7 -50 27023088195469312;-23408984085117 -51 27023088193404928;-18839770742185 -50 27023088\
    193376256;-7565618350165 -51 27023088193372672;-30171982521281 -51 27023088193372224;-4305\
    045800435 -50 27023088193372161;316516179157 -47 27023088193372160;-7606309738431 -51 2702\
    3088189210624;2675074342711 -50 27023088189181952;-5078021992237 -50 27023088189178368;-36\
    714409529105 -51 27023088189177920;-5942146810105 -50 27023088189177857;-3846360909875 -4\
    9 27023088189177856;12027578353679 -51 27023088187113472;-288136931089 -50 270230881870848\
    00;-4825536635239 -50 27023088187081216;440892937807 -50 27023088187080768;5356614775453 -\
    49 27023088187080705;-20986552958227 -51 27023088187080704;17693728352401 -50 270230819585\
    43360;-76828985485351 -50 27023081958539776;-139281969828111 -51 27023081958539328;3323464\
    33971507 -51 27023081958539265;-49555583694577 -48 27023081958539264;-14120319449069 -49 2\
    7023081952280576;53961734830341 -50 27023081952248320;50890307415835 -50 27023081952247816\
    \x3b-79671562842379 -51 27023081952247809;25225163015987 -51 27023081952247808;-2282329311\
    8161 -50 27023081694302208;40792579661463 -50 27023081694298624;76582792473083 -51 2702308\
    1694298176;67072569824603 -51 27023081694298113;53132243865735 -51 27023081694298112;-1315\
    88002777413 -51 27023081683845120;54381375546331 -51 27023081683816448;58007177019149 -51 \
    27023081683812864;-133016652982969 -51 27023081683812416;-19155549777743 -51 2702308168381\
    2360;-36456827186915 -50 27023081683812353;183753771286579 -51 27023081683812352;-13496792\
    453477 -51 27023081677553664;34570897427903 -51 27023081677521408;28970591850437 -51 27023\
    081677520904;-18251226471147 -51 27023081677520897;-191553132150393 -51 27023081677520896;\
    -18782018218269 -51 27023081675427840;5463593095805 -50 27023081675424256;-17315826816893 \
    -51 27023081675423808;18685354817579 -51 27023081675423745;-2161536266163 -47 270230816754\
    23744;38838057751 -52 27023039214387208;2057430281731 -52 27023039210192904;-216440929021\
    7 -51 27023039008866368;4395970014599 -51 27023039008866312;-4004628790365 -52 27023038744\
    629248;13962879194911 -52 27023038744625216;-3150985771637 -51 27023038744625160;406392969\
    3335 -50 27023038740434944;12026143892109 -52 27023038740430912;10202789734683 -52 2702303\
    8740430856;12588345619421 -52 27023038734143488;6897681868831 -51 27023038734139456;103613\
    3532039 -52 27023038734139400;14896199798339 -52 27023038732042304;-8205185644769 -52 2702\
    3038732042248;-26174056710321 -52 27023038727848448;-325049983939 -52 27023038727847944;-3\
    30963326275 -49 27023038725754880;-2057481331071 -52 27023038725750848;-15414820070003 -5\
    1 27023038725750792;15054628692603 -52 27023022034518080;40532962080815 -52 27023021828997\
    184;-40888025853593 -52 27023021627671040;-17405031622691 -51 27023021627670592;2559087972\
    957 -51 27023021560561728;2550260467769 -50 27022957341573184;-2952416149669 -51 270229573\
    33185024;-6033202817353 -52 27022957333184576;120677758779203 -52 27022957331087424;-22388\
    793272961 -51 27022957127663680;7622693059987 -51 27022128475803648;-63244522403329 -51 27\
    022128475799616;5663339756939 -51 27022128475799553;-6000335716929 -47 27022128475799552;-\
    23997004433613 -51 27022128469540864;192648714303 -46 27022128469512192;54562890468645 -5\
    1 27022128469508160;1590041738421 -48 27022128469508104;-56138389909659 -51 27022128469508\
    097;143288964730561 -51 27022128469508096;1277646086621 -47 27022128274505728;-11256087708\
    721 -51 27022128274477056;495202028969 -48 27022128274473472;-6878450844001 -51 2702212827\
    4473024;16561954019277 -49 27022128274472968;25094492889927 -51 27022128274472961;-1222837\
    36969603 -51 27022128274472960;-2926949244929 -47 27022128272379904;11471360099207 -50 270\
    22128272375872;-2887299433381 -50 27022128272375809;-36415488823145 -51 27022128272375808;\
    -616515093979 -51 27022128270282752;-4294817662129 -49 27022128270279168;19675325289793 -5\
    1 27022128270278657;-4758686020363 -51 27022128270278656;-13894606491609 -49 2702212826821\
    4272;-11498320409799 -51 27022128268185600;-822808602409 -51 27022128268182016;10521030014\
    87 -48 27022128268181568;-36776016917965 -50 27022128268181512;-6626421463411 -48 27022128\
    268181505;143005569020275 -51 27022128268181504;9196349779261 -51 27022128264019968;342677\
    86305463 -51 27022128263991296;4504783235315 -50 27022128263987264;-654345219319 -48 27022\
    128263987208;7524700038403 -51 27022128263987201;-37979105349325 -51 27022128263987200;-90\
    5300798697 -48 27022128261922816;6726701955493 -49 27022128261894144;-1416541618877 -51 27\
    022128261890560;-45254416335483 -51 27022128261890056;1815194808629 -51 27022128261890049;\
    15217896542565 -50 27022128261890048;-4765576917461 -50 27022128201105408;-337463957 -47 2\
    7022128201076736;-9993440886277 -51 27022128201072704;327927154727 -48 27022128201072648;-\
    2806248794917 -50 27022128201072641;-1157003890407 -50 27022128201072640;7806335379963 -5\
    0 27022128194813952;37098251201861 -51 27022128194785280"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "16191335054387 -51 27022128194781\
    696;-18862634677 -51 27022128194781248;4368120704925 -50 27022128194781192;-694050512463 -\
    49 27022128194781185;-965142800699 -49 27022128194781184;-1487094559671 -50 27022128192688\
    128;2921808032839 -51 27022128192684096;7402470279653 -51 27022128192684033;4280803115899 \
    -51 27022128192684032;6242152472479 -49 27021862319980544;7208490918065 -49 27021862319951\
    872;-32148447815285 -51 27021862319948288;-4073339928763 -49 27021862319947840;-8690906620\
    5569 -51 27021862319947777;163109198396095 -51 27021862319947776;10889868638749 -50 270218\
    62252871680;-12291970799773 -50 27021862252843008;-800477170191 -50 27021862252839424;-667\
    272078889 -49 27021862252838976;7073275340737 -49 27021862252838913;-72066763920635 -51 27\
    021862252838912;15350196031417 -51 27021862250774528;8631771107691 -51 27021862250745856;1\
    427010900945 -49 27021862250742272;-12295457618937 -51 27021862250741824;-6172171897551 -4\
    9 27021862250741761;6802904324077 -51 27021862250741760;4288349712823 -49 2702186211865395\
    2;-10676677015127 -51 27021862118625280;78408510980335 -51 27021862118621696;-313185897388\
    17 -51 27021862118621248;85817280710811 -51 27021862118621192;-21417703995271 -50 27021862\
    118621185;126920530645 -50 27021862118621184;-4929642509457 -49 27021862116556800;12265526\
    179067 -51 27021862116528128;6365882599365 -49 27021862116524544;3259271956909 -50 2702186\
    2116524096;-6045167974895 -49 27021862116524040;-20668991387135 -51 27021862116524033;-971\
    03054310869 -51 27021862116524032;-26891281490387 -51 27021862114459648;-30702287631875 -5\
    1 27021862114430976;-16308855248759 -51 27021862114427392;-22279011793241 -51 270218621144\
    26944;11984012644179 -51 27021862114426881;-2450135059975 -47 27021862114426880;6494239443\
    7 -46 27021862112362496;43997645287771 -51 27021862112333824;-6952072818065 -51 2702186211\
    2330240"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2895).take 80) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows).drop 335).take 80 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 335 80 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.leftWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 17406).take 478) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows).drop 510).take 478 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 510 478
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 558
    (certificateNumeral% "202150793268321475930856704226888355402565201054420013756020975175570\
    5847738324365524885556768301624972859537816677746626005274058222701610849551888255054173\
    910875469346775769972810777303832467694677430539997033708954578503883173")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2895).take 80)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 17406).take 478) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "56456269374435 -51 27021862112329792;\
    -61706329021055 -51 27021862112329736;17784557978765 -49 27021862112329728;3392567188783 -\
    48 27021861984436224;-18935138870085 -50 27021861984407552;4682540909601 -48 2702186198440\
    3968;-10025160495201 -50 27021861984403520;-10773294121023 -50 27021861984403457;-23958277\
    190729 -49 27021861984403456;114093560185 -50 27021861982339072;-8507399936257 -51 2702186\
    1982310400;-2637611527465 -49 27021861982306816;3127696907785 -51 27021861982306368;-56777\
    98839299 -50 27021861982306305;7377844573535 -50 27021861982306304;-4648468294837 -50 2702\
    1861978144768;7188217393853 -50 27021861978116096;28709247160391 -51 27021861978112512;-41\
    022564255553 -51 27021861978112064;14144923847057 -50 27021861978112008;8482513326677 -51 \
    27021861978112001;-87982505461421 -51 27021861978112000;5157361837655 -51 2702186197395046\
    4;-122724355247 -45 27021861973921792;-17824181192549 -51 27021861973918208;1317629110837\
    5 -51 27021861973917760;-213278045149 -50 27021861973917697;101557545187 -43 2702186197391\
    7696;-2539363811635 -51 27021861917327360;-10406470632649 -51 27021861917298688;-158583828\
    92601 -51 27021861917295104;9928739650759 -51 27021861917294656;49907107982099 -51 2702186\
    1917294593;-111841299307091 -51 27021861917294592;3060739821327 -50 27021861915230208;3960\
    355867679 -51 27021861915201536;14951446164275 -50 27021861915197952;-3085242144415 -51 27\
    021861915197504;3907736605131 -51 27021861915197441;2746330252485 -47 27021861915197440;12\
    75387052315 -48 27021861911035904;5696581109147 -51 27021861911007232;6178725115643 -49 27\
    021861911003648;33112833893489 -51 27021861911003200;-32602997594945 -51 27021861911003144\
    \x3b6601022383903 -50 27021861911003137;-28338418128143 -50 27021861911003136;-45992258428\
    09 -51 27021861906841600;5275725545489 -50 27021861906812928;2174754143027 -51 27021861906\
    809344;-13038153325657 -50 27021861906808896;194141027079 -50 27021861906808833;-176980241\
    49761 -51 27021861906808832;13842997756407 -51 27021861904744448;974102751393 -47 27021861\
    904715776;-740396510755 -47 27021861904712192;-4077611033735 -49 27021861904711744;3134212\
    46929 -51 27021861904711681;7017371769067 -48 27021861904711680;2848811755711 -52 22518546\
    229625352;5076113708543 -50 22518546229624904;7447353091569 -51 22518546229624848;11159121\
    581607 -51 22518546229624841;152797411241031 -52 22518546229624840;5477830471019 -51 22518\
    545961193480;-1726120735137 -52 22518545961189896;-99363638071027 -52 22518545961189448;-5\
    8012875015683 -51 22518545961189392;-9499460961215 -51 22518545961189385;-80037229092397 -\
    51 22518545961189384;666459488685 -52 22518545959092744;-19422817651735 -52 22518545959092\
    296;8534929688119 -51 22518545959092240;-543385117729 -49 22518545959092233;18195148577487\
    7 -52 22518545959092232;15219155572253 -52 22518545952804872;2347375465371 -51 22518545952\
    800840;3307311343777 -50 22518545952800784;17321732367587 -52 22518545952800777;1872309628\
    13985 -52 22518545952800776;-1000693016979 -52 22518545826975808;23860346832981 -52 225185\
    45826975752;-210982597099 -50 22518545826972224;7938848401843 -52 22518545826972168;367057\
    07122349 -52 22518545826971776;71700756485059 -52 22518545826971720;242536583679 -49 22518\
    545826971713;13850485962555 -52 22518545826971712;1712069051915 -50 22518545826971664;1055\
    2829536339 -50 22518545826971657;29815783156119 -49 22518545826971656;-1884055575259 -52 2\
    2518545824878656;-3334615151881 -50 22518545824878600;1750032055255 -52 22518545824875072;\
    2363972890617 -51 22518545824875016;-49638776784647 -52 22518545824874624;352625040899 -5\
    1 22518545824874568;-4576019597335 -52 22518545824874561;11252707295551 -51 22518545824874\
    560;-15726611952991 -50 22518545824874512;2042006893347 -52 22518545824874505;-20270234921\
    6913 -52 22518545824874504;1664770306333 -51 22518545822777920;-6090334225423 -51 22518545\
    822777864;2261302682353 -52 22518545822777416;88882734071 -47 22518545822777360;-364284885\
    4653 -50 22518545822777353;-37530823087063 -51 22518545822777352;-2852512551831 -51 225185\
    45820680768;20152643005867 -52 22518545820680712;-7429280259117 -52 22518545820680320;1419\
    2788695549 -51 22518545820680264;-2427644843029 -52 22518545820680257;-26263437826475 -52 \
    22518545820680256;3140765719053 -52 22518545820680208;-2326112640567 -51 22518545820680201\
    \x3b22660585638855 -51 22518545820680200;-2579202421109 -52 22518545818587200;-12452134125\
    45 -51 22518545818587144;-2560341272779 -48 22518545818583168;18201725442705 -52 225185458\
    18583112;1841880304177 -52 22518545818583105;-37271342869885 -51 22518545818583104;-501561\
    713391 -48 22518545818583056;-537515051699 -50 22518545818583049;-94762054114109 -52 22518\
    545818583048;-8335109025807 -51 22518545816489992;-19255296408837 -52 22518545816485960;14\
    95013704289 -52 22518545816485904;-9510088629545 -51 22518545816485897;-32241466081135 -5\
    1 22518545816485896;-16489324435331 -52 22518545814392896;11107731927121 -52 2251854581439\
    2840;580226204399 -52 22518545814388864;40623364139551 -52 22518545814388808;-117661334737\
    09 -52 22518545814388801;2772477610319 -49 22518545814388800;8802628451 -49 22518545814388\
    752;1965163986697 -50 22518545814388745;11645289916647 -50 22518545814388744;1123056195642\
    3 -52 22518545759863304;-6257789175355 -50 22518545759862856;1001004391161 -51 22518545759\
    862800;-3739163013053 -52 22518545759862793;644747795903 -52 22518545759862792;-3754042206\
    261 -51 22518545751478280;-61747297667 -45 22518545751474248;4329628423339 -51 22518545751\
    474192;-4709410653499 -52 22518545751474185;26687032438813 -51 22518545751474184;118918812\
    29687 -52 22518545747284032;-5837128807977 -50 22518545747283976;-2037191663743 -49 225185\
    45747280000;721342275013 -50 22518545747279944;7244742369893 -52 22518545747279937;1493191\
    6501731 -52 22518545747279936;-1594459785099 -51 22518545747279888;5838616302711 -51 22518\
    545747279881;-35652347457663 -51 22518545747279880;2194014807897 -50 22518544082141704;-81\
    37649733365 -52 22518544082141256;-5370258109447 -52 22518544082141200;-11933756021575 -5\
    2 22518544082141193;129002266999113 -52 22518544082141192;14223083903647 -51 2251854381370\
    9832;-629134242683 -49 22518543813706248;-36210402556005 -52 22518543813705800;-6308872952\
    7953 -52 22518543813705744;8110952130661 -52 22518543813705737;-3975623913475 -51 22518543\
    813705736;4645280246093 -52 22518543811609096;7248354108873 -52 22518543811608648;31655842\
    13367 -52 22518543811608592;2110333581119 -50 22518543811608585;82501567745593 -52 2251854\
    3811608584;-645890164003 -50 22518543805321224;3390156105411 -50 22518543805317192;-380414\
    8066043 -52 22518543805317136;146303715813 -47 22518543805317129;-49317792423157 -52 22518\
    543805317128;-2287956223211 -52 22518543679492160;22878961585541 -52 22518543679492104;-87\
    5022068473 -48 22518543679488576;11362509837625 -52 22518543679488520;-39388205015261 -52 \
    22518543679488128;-873187230519 -48 22518543679488072;213826962411 -51 22518543679488065;-\
    25371963683233 -52 22518543679488064;18853660487493 -51 22518543679488016;1612551864153 -5\
    1 22518543679488009;-12883610653747 -52 22518543679488008;-5977264395837 -51 2251854367739\
    5008;1837418512269 -50 22518543677394952;154104240939 -49 22518543677391424;-512050801972\
    9 -52 22518543677391368;-28792124295321 -52 22518543677390976;-13727740220075 -50 22518543\
    677390920;3027381157255 -51 22518543677390913;50740534350525 -51 22518543677390912;-372554\
    32255543 -52 22518543677390864;-1332468391349 -51 22518543677390857;-36142835401407 -51 22\
    518543677390856;874926849409 -49 22518543675294272;-3325905694925 -51 22518543675294216;-2\
    418202000735 -52 22518543675293768;-42040437495 -50 22518543675293712;602742547277 -51 225\
    18543675293705;-86214368080683 -52 22518543675293704;4278437843005 -51 22518543673197120;6\
    341481205971 -52 22518543673197064;-4099810474905 -51 22518543673196672;719307089229 -52 2\
    2518543673196616;12728992405919 -52 22518543673196609;-5517295247631 -49 22518543673196608\
    \x3b1242131179957 -52 22518543673196560;1834436561605 -50 22518543673196553;2080683791744\
    5 -52 22518543673196552;-1870644779307 -50 22518543671103552;-5415216506933 -51 2251854367\
    1103496;19617769104059 -51 22518543671099520;-3576026116877 -51 22518543671099464;-2932997\
    78373 -51 22518543671099457;195679582634023 -52 22518543671099456;165273965471 -48 2251854\
    3671099408;4314135060811 -52 22518543671099401;-114015696875623 -52 22518543671099400;2860\
    524984421 -50 22518543669006344;-4584812510731 -51 22518543669002312;-3335485116997 -52 22\
    518543669002256;1363418731301 -52 22518543669002249;-57336859584147 -52 22518543669002248;\
    14896015361453 -52 22518543666909248;-14687000963699 -52 22518543666909192;-9907060922701 \
    -51 22518543666905216;-10138528650025 -51 22518543666905160;1488241905579 -48 225185436669\
    05153;36382861342037 -52 22518543666905152;9882123067085 -52 22518543666905104;-3542849255\
    651 -52 22518543666905097;2929371008159 -49 22518543666905096;11436206450959 -52 225184774\
    43043392;511689597051 -48 22518477443043329;-32623898993251 -52 22518477443039360;-8681089\
    8423391 -52 22518477443039304;4103731282305 -52 22518477443039297;3462071983123 -51 225184\
    77443039296;-1504073983731 -50 22518477443039241;-24549554482501 -52 22518477443039234;-17\
    122588220195 -51 22518477443039233;-2492546500255 -52 22518477440946688;1533940520871 -51 \
    22518477440946177;-1378004232051 -52 22518477440943104;3451940894549 -51 22518477440942600\
    \x3b23841607397541 -52 22518477440942593;75336393562807 -51 22518477440942592;669956382607\
    5 -51 22518477440942089;9925069456869 -51 22518477440942082;30291096070553 -50 22518477440\
    942081;-15068927835179 -52 22518477306728960;1602693410361 -51 22518477306728449;564676915\
    3215 -50 22518477306725376;293516393911 -52 22518477306724872;5828845538323 -48 2251847730\
    6724865;-16778673406965 -51 22518477306724864;22817386669881 -52 22518477306724361;5545701\
    9090811 -52 22518477306724354;83626697085629 -52 22518477306724353;2666336028463 -51 22518\
    477174608384;4251767021147 -51 22518477174607936;432195170955 -47 22518477174607880;235323\
    5665485 -50 22518477174607873;778516286215 -47 22518477174604800;38743229295 -49 225184771\
    74604296;-13004804639177 -52 22518477174604289;45730936336771 -50 22518477174604288;380470\
    4248185 -52 22518477174603904;40534148438137 -52 22518477174603848;7603527066097 -51 22518\
    477174603841;2994871903273 -52 22518477174603840;6157014651907 -51 22518477174603792;-1136\
    068056205 -48 22518477174603785;-76593836975475 -52 22518477174603784;5580831874993 -51 22\
    518477174603778;117924368752025 -52 22518477174603777;7294542257559 -52 22518477172511232;\
    -980459449103 -52 22518477172510784;-8265577991061 -52 22518477172510728;3941313826647 -5\
    1 22518477172510721;-86798023960011 -52 22518477172507648;-1535862984803 -51 2251847717250\
    7144;-130997584298917 -52 22518477172507137;-44884152330589 -52 22518477172507136;-1500141\
    8585673 -52 22518477172506752;6956608245417 -50 22518477172506696;3119355082505 -52 225184\
    77172506689;-40936041766801 -52 22518477172506688;-7545887145273 -52 22518477172506640;-19\
    035996258269 -52 22518477172506633;13960130960287 -52 22518477172506632;-79996573600759 -5\
    2 22518477172506626;-68961687192481 -52 22518477172506625;-8685095142641 -51 2251847716831\
    6928;-1892058907789 -50 22518477168316480;-25827293578525 -52 22518477168316424;-650072123\
    4447 -51 22518477168316417;-928770873797 -51 22518477168313344;-528386469465 -52 225184771\
    68312840;26869398826311 -51 22518477168312833;-98195720634701 -52 22518477168312832;186448\
    305723 -46 22518477168312448;-6016323838661 -51 22518477168312392;-18344734766061 -52 2251\
    8477168312385;15790034968767 -51 22518477168312384;28193705737839 -52 22518477168312336;-1\
    2088673185453 -49 22518477168312329;-19120800340641 -51 22518477168312328;-16229910888617 \
    -51 22518477168312322;-80456460181029 -50 22518477168312321;4524665415915 -51 225184771662\
    19328;19806405913 -48 22518477166219265;-4117912938749 -51 22518477166215296;1673462979675\
    9 -50 22518477166215240;461084521793 -49 22518477166215233;-94040074476335 -52 22518477166\
    215232;5343168661163 -50 22518477166215177;-231545864917 -47 22518477166215170;-1816449809\
    7525 -49 22518477166215169;7615447989995 -52 22518477164122624;6641035582725 -51 225184771\
    64122176;-1396202288509 -50 22518477164122120;13388019858863 -52 22518477164122113;1841967\
    4261945 -52 22518477164119040;10872413938679 -51 22518477164118536;-18005767087223 -51 225\
    18477164118529;171358194882251 -52 22518477164118528;2568459240033 -51 22518477164118144;3\
    517092825333 -49 22518477164118088;15213277600885 -52 22518477164118081;60489630841647 -5\
    2 22518477164118080;17120124307743 -52 22518477164118032;-6275904931409 -52 22518477164118\
    025;46836165650617 -52 22518477164118024;2822026065997 -50 22518477164118018;7865273035951\
    5 -51 22518477164118017;-18447608399129 -52 22518477040390656;1330773215809 -51 2251847704\
    0390208;1001264607783 -51 22518477040390152;-4189575072387 -51 22518477040390145;-10789988\
    703601 -52 22518477040387072;11102768754321 -52 22518477040386568;-5286700685255 -50 22518\
    477040386561;-30663037505781 -51 22518477040386560;-13332500572279 -52 22518477040386176;-\
    2669327310513 -52 22518477040386120;139791183893 -47 22518477040386113;17719745603367 -51 \
    22518477040386112;2767139603937 -52 22518477040386064;-7087817678285 -52 22518477040386057\
    \x3b26480904776227 -51 22518477040386056;2987019000627 -52 22518477040386050;-518500478934\
    91 -52 22518477040386049;-7458074994605 -52 22518477038293504;2342903614845 -50 2251847703\
    8292993;-19008012192173 -51 22518477038289920;9548915348399 -52 22518477038289416;-6844547\
    4009745 -52 22518477038289409;-52774957282319 -52 22518477038289408;2060005226415 -52 2251\
    8477038288905;-9185493987393 -52 22518477038288898;8689531419093 -49 22518477038288897;514\
    116624557 -48 22518477034099200;3419914758829 -50 22518477034098689;919291445165 -49 22518\
    477034095616;-2703029062181 -52 22518477034095112;10601905803743 -52 22518477034095105;822\
    22830582271 -52 22518477034095104;-70678132293 -47 22518477034094601;777182648807 -49 2251\
    8477034094594;134551560913243 -52 22518477034094593;-57811327241 -50 22518477032002048;186\
    5817695033 -51 22518477032001600;4612358278341 -51 22518477032001544;-955251115091 -51 225\
    18477032001537;709254307145 -48 22518477031998464;-1332648559755 -51 22518477031997960;-15\
    476731025313 -52 22518477031997953;-31892386231395 -50 22518477031997952;-1219251671533 -5\
    1 22518477031997568;-5366565765997 -50 22518477031997512;7641968932305 -52 225184770319975\
    05;52741115326419 -52 22518477031997504;-13944494751851 -51 22518477031997456;69776611981\
    9 -52 22518477031997449;-13938463810403 -50 22518477031997448;10030960312829 -51 225184770\
    31997442;-2806929370123 -49 22518477031997441;-79110911819 -46 22518477029904896;330093105\
    6073 -51 22518477029904448;246480330191 -48 22518477029904392;2372641801369 -51 2251847702\
    9904385;6606534317203 -52 22518477029901312;39320492555227 -52 22518477029900808;-15467638\
    476475 -50 22518477029900801;19906933496635 -49 22518477029900800;-1101954925021 -52 22518\
    477029900416;9385447908599 -52 22518477029900360;-806470652171 -52 22518477029900353;-2182\
    653282317 -49 22518477029900352;4387138164433 -51 22518477029900304;-2370733999919 -49 225\
    18477029900297;8311854859129 -51 22518477029900296;-33798205099205 -52 22518477029900290;-\
    32423223122873 -51 22518477029900289;-472114491311 -48 22518477027807296;11713355997169 -5\
    2 22518477027807233;-1117669321529 -50 22518477027803264;-3498514477423 -51 22518477027803\
    208;3640116328925 -52 22518477027803201;-629583935849 -46 22518477027803200;317728906793 -\
    52 22518477027803145;-2752267658273 -52 22518477027803138;-16363366048857 -52 225184770278\
    03137;6568610239513 -52 22518477025710592;7494279372233 -51 22518477025710081;-54578943365\
    13 -51 22518477025707008;7728648658981 -51 22518477025706504;8938219846437 -52 22518477025\
    706497;-6545822057251 -52 22518477025706496;2696564686571 -51 22518477025705993;-266803636\
    1253 -50 22518477025705986;-1185613036177 -51 22518477025705985;-6914045120865 -50 2251847\
    2946753536;-1096898316019 -49 22518472946749952;1803946279297 -52 22518472946749504;-30153\
    295952405 -51 22518472946749441;33548928157269 -52 22518472946749440;-19878538694579 -52 2\
    2518472946746368;16809046262595 -52 22518472946745864;-3437757382427 -52 22518472946745857\
    \x3b-57415202886237 -51 22518472946745856;20338788505109 -52 22518472946745409;-1035396963\
    2871 -52 22518472946745353;8679607949 -50 22518472946745346;-70227353174285 -52 2251847294\
    6745345;85522990655 -52 22518472944652800;-1965023981087 -50 22518472944649216;83170978699\
    99 -52 22518472944648712;20349200762217 -51 22518472944648705;-21970055856069 -52 22518472\
    944648704;442996374077 -52 22518472944648201;20618596382107 -51 22518472944648194;17801502\
    814629 -49 22518472944648193;-5091714138665 -52 22518472938364928;1889619543261 -51 225184\
    72938361344;124557871189 -50 22518472938360896;-23921584257853 -51 22518472938360833;-3455\
    3502259063 -52 22518472938360832;-10243028185587 -52 22518472938357760;3261834085749 -51 2\
    2518472938357256;-3472677524721 -51 22518472938357249;-3137670113035 -50 22518472938357248\
    \x3b-5437400527981 -52 22518472938356801;-199528796021 -47 22518472938356745;581505373817\
    9 -50 22518472938356738;-47731247276045 -52 22518472938356737"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "5707994675339 -52 2251847287\
    9641088;-2967539279201 -51 22518472879640577;-5701776464635 -52 22518472879637504;49157558\
    43225 -51 22518472879637000;-15260869311653 -51 22518472879636993;49815407903965 -50 22518\
    472879636992;-16288771142545 -52 22518472879636489;21257727267657 -52 22518472879636482;-4\
    19145181929 -52 22518472879636481;-5965223407435 -51 22518472877547520;-8132559194955 -51 \
    22518472877543936;-825040750273 -50 22518472877543488;-622510262623 -49 22518472877543425;\
    -16809396554237 -49 22518472877543424;-14676155245529 -51 22518472877540352;-226082235017\
    1 -49 22518472877539848;-150476937736141 -52 22518472877539841;-3338344484307 -47 22518472\
    877539840;10680937604883 -51 22518472877539393;5861657260153 -52 22518472877539337;-452215\
    1334261 -50 22518472877539330;40973658602339 -50 22518472877539329;171049383675 -46 225184\
    72873349632;13773740064113 -51 22518472873346048;16475599349021 -52 22518472873345544;-227\
    32547423 -50 22518472873345537;26655302987707 -49 22518472873345536;27194529871517 -52 225\
    18472873345033;64827087607027 -52 22518472873345026;190579256724395 -52 22518472873345025;\
    -37012963436583 -52 22518472871256064;-1024369699029 -49 22518472871252480;-2623617507322\
    1 -52 22518472871252032;-73146547795177 -52 22518472871251969;-107146163729315 -52 2251847\
    2871251968;-15146926879645 -52 22518472871248896;-4198413440387 -51 22518472871248392;-122\
    80921102449 -51 22518472871248385;-3494369380727 -49 22518472871248384;-27907175580835 -5\
    2 22518472871247937;4515589996977 -50 22518472871247881;-30350518148471 -50 22518472871247\
    874;-518593657700665 -52 22518472871247873;302558099239 -48 22518472869155328;68142897298\
    5 -49 22518472869154817;51832994277987 -52 22518472869151744;18698061413091 -52 2251847286\
    9151240"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem leftWindowLength6 :
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows.length = 301 :=
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.prefixPageLength

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2975).take 264) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows).drop 415).take 264 := by
  have h := PrefixCheckMain.two 415 264 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.leftWindowLength5
      EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.leftWindowLength6 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 17884).take 333) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows).drop 476).take 333 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 476 333 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 597
    (certificateNumeral% "352488834276835816022838883629336520787811081981143096191184948535550\
    4747047782139338054791975431558443522187876781736108796668560505620232842860659624096989\
    0152403155122039005428223353387068315440538030323878474896793649847841982475039044951384\
    7504271304240573614614910471951571395609176047552920173237589")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 2975).take 264)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 17884).take 333) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-25339983871873 -51 22518472869151233\
    \x3b273266824311105 -52 22518472869151232;3540887514599 -52 22518472869150729;452077088400\
    9 -50 22518472869150722;208848292704155 -52 22518472869150721;9065111153573 -51 2251847274\
    5423360;-15603419549499 -52 22518472745419776;11341308772993 -51 22518472745419272;-296715\
    6671415 -50 22518472745419265;893696296871 -52 22518472745419264;1215100756135 -52 2251847\
    2745418761;7321895587737 -52 22518472745418754;42912722961897 -52 22518472745418753;-16594\
    856918081 -52 22518472737038336;-18324191284101 -52 22518472737034752;-13466539473749 -52 \
    22518472737034304;-247159590495 -52 22518472737034241;-46908175012877 -52 2251847273703424\
    0;-2225526488887 -49 22518472737031168;-25951060771 -45 22518472737030664;-16793442141505 \
    -52 22518472737030657;-87151159541641 -52 22518472737030656;10478804583467 -51 22518472737\
    030209;-5741542758413 -52 22518472737030153;-1904249132045 -51 22518472737030146;-58091146\
    634011 -51 22518472737030145;-8676393874447 -50 22518472734941184;5479951654649 -49 225184\
    72734937600;15658897884005 -52 22518472734937152;-7604719105713 -52 22518472734937089;8097\
    3769019909 -52 22518472734937088;-235322202837 -46 22518472734934016;40428020055641 -52 22\
    518472734933512;-6213077533683 -52 22518472734933505;52100733006803 -51 22518472734933504;\
    -720681732895 -52 22518472734933057;13648127973733 -52 22518472734933001;4574827916467 -5\
    0 22518472734932994;-98097146164045 -52 22518472734932993;278036750979 -49 225184727307432\
    96;-2715853745133 -50 22518472730739712;106726105529 -47 22518472730739208;3661816432817 -\
    51 22518472730739201;11935403452239 -49 22518472730739200;-111319742755 -50 22518472730738\
    697;-1275207836075 -51 22518472730738690;10236183916963 -52 22518472730738689;-3301013856\
    1 -45 22518443083304961;-2350346615889 -49 22518443083300936;962532042291 -50 225184430833\
    00873;-15227036838021 -52 22518443083300866;-30536473952893 -52 22518443083300865;-4249537\
    037443 -51 22518443081207809;22742556561493 -51 22518443081204225;1344984490227 -51 225184\
    43081203721;36245067504321 -52 22518443081203714;57686932946145 -52 22518443081203713;2783\
    069885719 -50 22518442680652288;-4507064535547 -52 22518442680651784;-4997454410797 -51 22\
    518442680651777;-9783250287575 -52 22518442680648704;8090115361699 -51 22518442680648200;-\
    3763002152735 -50 22518442680648193;25963243207981 -52 22518442680648192;19708982172107 -5\
    2 22518442680647752;-23077151847823 -52 22518442680647696;3287275630781 -51 22518442680647\
    689;26541222193765 -51 22518442680647688;-4255377741907 -52 22518442680647682;-33001606151\
    023 -51 22518442680647681;-344917204935 -51 22518442678555136;213360372227 -49 22518442678\
    554632;-2776304186917 -52 22518442678554625;6995217434483 -51 22518442678551552;7164918063\
    585 -52 22518442678551048;-44382475682841 -52 22518442678551041;37199931515029 -50 2251844\
    2678551040;-4453510517419 -50 22518442678550600;14798022272055 -52 22518442678550544;21409\
    77896269 -51 22518442678550537;47687624811185 -51 22518442678550536;-845356140957 -48 2251\
    8442678550530;19731029485317 -50 22518442678550529;5864275086557 -52 22518442672263176;725\
    5834938493 -51 22518442672263169;-3294392277427 -50 22518442672259585;-34669760018363 -52 \
    22518442672259144;-55422754781487 -52 22518442672259088;-4594582477649 -51 225184426722590\
    81;-2929431002133 -47 22518442672259080;-1898349351223 -49 22518442672259074;-793780308077\
    91 -52 22518442672259073;205168882977 -50 22518442668068928;3055569120163 -50 225184426680\
    68865;-14002896873409 -52 22518442668065344;-3545271520791 -52 22518442668064896;913705324\
    0539 -52 22518442668064840;11974532933899 -52 22518442668064833;17487431173319 -52 2251844\
    2668064832;796461160845 -52 22518442668064777;-9473761644711 -52 22518442668064770;2451108\
    9451841 -51 22518442668064769;8837002921775 -52 22518442665972224;4991705186189 -52 225184\
    42665971720;36804457967 -46 22518442665971713;-3950663867961 -50 22518442665968640;-647154\
    3992549 -51 22518442665968136;-737168424023 -51 22518442665968129;-35636342717717 -51 2251\
    8442665968128;-9804093968341 -50 22518442665967688;-19426777061029 -51 22518442665967632;1\
    53426805149 -46 22518442665967625;6306384841415 -49 22518442665967624;-5142154305403 -51 2\
    2518442665967618;-16109633965695 -51 22518442665967617;-9205682883527 -51 2251840858515097\
    6;31540490223799 -52 22518408585150472;18008049962145 -51 22518408583053376;6250304873410\
    9 -52 22518408515944512;-14105873710631 -51 22518408515944456;11323285774481 -52 225184085\
    13847304;-4617878765595 -52 22518408320909824;-33604563989895 -52 22518408320909320;937458\
    2455097 -50 22518408314618368;8225968209419 -51 22518408314617920;8786531190473 -52 225184\
    08314617864;2198200911511 -52 22518408312521216;3812488986345 -49 22518408312520712;136462\
    50065421 -52 22518408308326464;-24332091981611 -52 22518408308326408;-7498160214593 -51 22\
    518408306229760;14429579663 -44 22518408306229256;-2006558319529 -48 22518399995216384;-87\
    37330472755 -51 22518399995215936;10706327503185 -51 22518399993118784;35535896844585 -52 \
    22518399928107520;-57416818124901 -52 22518399928107072;-3257003308941 -51 225183999260099\
    20;6696877087067 -49 22518399923912768;21803371947887 -52 22518399730975232;-214643432424\
    1 -50 22518399730974784;-8712742113963 -52 22518399726780928;25457119365711 -52 2251839972\
    6780480;29106767643467 -52 22518399724683776;-16982829704583 -52 22518399724683328;3027389\
    545339 -51 22518399722586624;-55699658647741 -52 22518399722586176;7517616229231 -51 22518\
    399718391872;-19338074979701 -52 22518399716295168;4874468600627 -52 22518399716294720;268\
    48418477825 -52 22518395905769480;-9005571025463 -50 22518395704442944;9920604967119 -52 2\
    2518395704442888;-11265324004413 -50 22518395700248584;10316192726489 -50 2251839569815148\
    8;10146804833851 -51 22518395698151432;25595144898097 -52 22518395637338120;-784030578133\
    1 -52 22518395637334536;6589237498739 -52 22518395637334088;-372635971537 -52 225183956373\
    34032;157890176765803 -51 22518395637334024;6417946701437 -51 22518395631046720;-281096947\
    697 -50 22518395631046664;14502447315047 -52 22518395631043136;7411794598351 -52 225183956\
    31043080;-6638367053293 -50 22518395631042688;-15584264472891 -51 22518395631042632;-51371\
    596444225 -52 22518395631042624;-12160751120649 -51 22518395631042576;-137825338680343 -5\
    2 22518395631042568;-119940297254809 -52 22518395436007432;14599264324135 -51 225183954297\
    16032;-5658538409929 -51 22518395429715976;-935187860659 -51 22518395427622920;30875623736\
    41 -52 22518395427619336;-65732180488601 -52 22518395427618888;-41226421025105 -51 2251839\
    5427618832;19180456209123 -51 22518395427618824;5608701036463 -50 22518395421327368;218672\
    83547915 -52 22518133707244032;11477027115813 -51 22518133707243528;12604378937019 -51 225\
    18133705146880;36895871668157 -51 22518133705146432;-10191935602059 -49 22518133638038016;\
    -66340986355161 -51 22518133638037568;-111448857901777 -52 22518133638037512;3690064527628\
    5 -52 22518133635940864;38046400567073 -51 22518133635940360;5217453480097 -50 22518133505\
    917440;15033015038807 -52 22518133505916992;21608521995471 -52 22518133505916936;-41210939\
    94227 -51 22518133503820288;907286239045 -51 22518133503819840;-52806948749697 -52 2251813\
    3501723136;-52504622754943 -52 22518133501722688;1606041389181 -52 22518133501722632;-7082\
    661589791 -51 22518133499625984;998948747467 -49 22518133499625480;19572861539057 -52 2251\
    8133497528832;20979897084187 -52 22518133497528384;-36570049080317 -52 22518133436711424;3\
    9170941806931 -52 22518133436710976;6946444619415 -49 22518133436710920;10051904138121 -5\
    1 22518133434614272;-38635577068247 -51 22518133434613768;-12587790802635 -52 225181334304\
    19968;19564475521707 -52 22518133430419520;-4013821483467 -51 22518133430419464;2912535556\
    1975 -52 22518133428322816;21382075118605 -52 22518133428322312;459821090807 -47 225181250\
    50204672;-7872893075399 -51 22518125050201088;4115058992781 -51 22518125050200640;-9377017\
    988275 -50 22518125050200584;54417198526435 -51 22518125050200577;64405004722177 -51 22518\
    125050200576;-4116498294771 -51 22518125050200192;25076125387477 -51 22518125050200129;-17\
    4530710663139 -52 22518125050200128;12611086758349 -51 22518125050200073;-67889359526019 -\
    51 22518125050200066;15821111124879 -50 22518125050200065;-53845097703301 -50 225181250502\
    00064;84364459435325 -52 22518125046013952;6584856534243 -51 22518125046010368;40336593929\
    91 -50 22518125046009920;-151231856617 -45 22518125046009864;1017113426227 -48 22518125046\
    009857;9331304481515 -51 22518125046009856;22992152669907 -50 22518125046006784;-426855693\
    6523 -51 22518125046006336;43099287831513 -51 22518125046006280;-45675747421795 -51 225181\
    25046006273;16013256009339 -52 22518125046006272;113160686210509 -52 22518125046005888;-11\
    396624410547 -51 22518125046005832;-13552568793027 -50 22518125046005825;105860303600739 -\
    52 22518125046005824;299343911304451 -52 22518125046005776;-78681873845269 -51 22518125046\
    005769;51685612088469 -51 22518125046005768;168919066860767 -52 22518125046005762;-1038398\
    32946703 -51 22518125046005761;27047041220571 -48 22518125046005760;-64948493315 -44 22518\
    124915990528;4989130299105 -50 22518124915986944;105806473469 -49 22518124915986496;-37266\
    85247765 -49 22518124915986440;48169219645 -43 22518124915986433;-3452019074933 -49 225181\
    24915986432;3093427026289 -50 22518124915983360;-13138533851451 -51 22518124915982912;3374\
    8965805861 -51 22518124915982856;2830188716787 -51 22518124915982849;-55813765600289 -50 2\
    2518124915982848;-96692643669 -50 22518124915982464;2058500108183 -51 22518124915982408;-1\
    768328901971 -49 22518124915982401;120459617258209 -51 22518124915982400;-21820768686389 -\
    50 22518124915982352;5265920877433 -49 22518124915982345;10196075135781 -49 22518124915982\
    344;5812480268073 -51 22518124915982338;26752797249707 -51 22518124915982337;-114860554486\
    59 -50 22518124915982336;-12732355542657 -51 22518124913889792;3419542188261 -50 225181249\
    13886208;1742112967485 -49 22518124913885760;-4189111120869 -48 22518124913885704;12831656\
    04259 -51 22518124913885697;20377373466203 -52 22518124913885696;533405814973 -49 22518124\
    913885312;9481893306759 -50 22518124913885249;-34558191989649 -50 22518124913885248;-85355\
    972207 -47 22518124913885193;-8135733264021 -51 22518124913885186;-10688382454439 -51 2251\
    8124913885185;12905105869279 -50 22518124913885184;1696308376205 -51 22518124911796224;-83\
    73417382199 -50 22518124911792640;-5303775351277 -50 22518124911792192;-2050513095013 -51 \
    22518124911792136;1135135683109 -47 22518124911792129;-7957337670361 -48 22518124911792128\
    \x3b-29431698114389 -51 22518124911789056;1317374624315 -48 22518124911788608;-60092843132\
    9 -46 22518124911788552;-7460882959439 -50 22518124911788545;-12000928954103 -51 225181249\
    11788544;-1104602584609 -49 22518124911788160;8183950636235 -51 22518124911788104;-1194402\
    50117 -42 22518124911788097;10952246112593 -50 22518124911788096;-52375797856013 -51 22518\
    124911788048;15674376908573 -50 22518124911788041;-144739632014165 -51 22518124911788040;-\
    46276960191 -47 22518124911788034;1567398490119 -46 22518124911788033;-134482373504979 -5\
    1 22518124911788032;72632814555655 -52 22518124907601920;1410267343123 -51 225181249075983\
    36;-10504122716989 -51 22518124907597888;2695496233509 -49 22518124907597832;-12996547302\
    9 -45 22518124907597825;71881083723417 -52 22518124907597824;76573828192517 -52 2251812490\
    7594752;6022484066363 -50 22518124907594304;-5742438414537 -50 22518124907594248;-32911615\
    57881 -50 22518124907594241;25480689273005 -52 22518124907594240;13752584448295 -50 225181\
    24907593856;-6184116205953 -51 22518124907593800;-2671222349199 -51 22518124907593793;-198\
    49578746167 -51 22518124907593792;84462557900857 -52 22518124907593744;-743354981853 -49 2\
    2518124907593737;21850099172921 -51 22518124907593736;20568844616075 -51 22518124907593730\
    \x3b-3163504953547 -51 22518124907593729;221223028831917 -52 22518124907593728;-1131910516\
    6587 -51 22518124844687360;-31303971013547 -51 22518124844683776;-21860766048153 -50 22518\
    124844683328;-1265354109605 -46 22518124844683272;4048103239113 -51 22518124844683265;-968\
    96051892331 -51 22518124844683264;-4144131430521 -50 22518124844680192;-34904830669505 -5\
    1 22518124844679744;5522917291859 -50 22518124844679688;-1265436811901 -49 225181248446796\
    81;-12310497414981 -52 22518124844679680;1549849167809 -51 22518124844679296;-359984427215\
    09 -51 22518124844679240;-1006304730565 -48 22518124844679233;-219814612061813 -52 2251812\
    4844679232;-1049646207417 -49 22518124844679184;-22680607605011 -51 22518124844679177;5915\
    9680663279 -51 22518124844679176;10987945543827 -50 22518124844679170;-35449130517563 -50 \
    22518124844679169;-14237404565591 -48 22518124844679168;2306653705997 -48 2251812484049305\
    6;-6576776717169 -50 22518124840489472;-644326437587 -50 22518124840489024;-1257003173315\
    3 -50 22518124840488968;7784883867561 -50 22518124840488961;116322473826025 -52 2251812484\
    0488960;-3821015694777 -50 22518124840485888;5884857631425 -51 22518124840485440;-19180144\
    903457 -51 22518124840485384;-1066654502651 -50 22518124840485377;27209062163627 -51 22518\
    124840485376;-7154768553337 -50 22518124840484992;228472439233 -51 22518124840484936;-9434\
    207939121 -50 22518124840484929;139417639540053 -52 22518124840484928;-29546162016997 -51 \
    22518124840484880;2178968058109 -50 22518124840484873;7942913201195 -51 22518124840484872;\
    6978770780481 -51 22518124840484866;-34784386047665 -51 22518124840484865;91563191197485 -\
    51 22518124840484864;-2514006078129 -50 22518124838392320;21204266922269 -50 2251812483838\
    8736;9343982984351 -51 22518124838388288;4598153310585 -49 22518124838388232;870367742682\
    1 -50 22518124838388225;14579759152239 -50 22518124838388224;24133833135049 -52 2251812483\
    8387840;179778982809 -45 22518124838387777;6228331466467 -52 22518124838387776;32445311680\
    3 -49 22518124838387721;14789530214973 -50 22518124838387714;-14933946658449 -51 225181248\
    38387713;152208564928971 -52 22518124838387712;3136394837347 -51 22518064985669696;4292821\
    4584233 -52 22518064851451968;-51635114076405 -52 22518064849354816;-3124311927211 -51 225\
    18064847257664;-20097863012027 -52 22518064717234688;-30543498029223 -51 22518064717234240\
    \x3b-9855479706741 -50 22518064713040384;-33236177118819 -52 22518064713039936;60584912550\
    21 -48 22518064710942784;-11185063536277 -52 22518064708846080;1105561654723 -51 225180647\
    08845632;-5410902351975 -52 18014430929355272;32489726939799 -51 18014430929354824;7612092\
    862669 -49 18014430929354768;58223236847823 -52 18014430929354761;385692414108679 -52 1801\
    4430929354760;14795833604297 -52 18014430862246408;-266313885532645 -52 18014430862245960;\
    -341276483549071 -52 18014430862245904;-9877556174627 -49 18014430862245897;-9363324756238\
    7 -50 18014430862245896;29398446908121 -52 18014430860149256;-19472745442499 -50 180144308\
    60148808;122387309602815 -52 18014430860148752;34372660226313 -51 18014430860148745;807597\
    55294303 -49 18014430860148744;-17398583384691 -52 18014430728028736;6287028667413 -50 180\
    14430728028680;6942719002783 -52 18014430728028288;68398048613257 -51 18014430728028232;-5\
    4766192263487 -52 18014430728028225;-306673950515695 -52 18014430728028224;23957841716051 \
    -51 18014430728028176;15191762231415 -52 18014430728028169;9842024886693 -50 1801443072802\
    8168;-9690297022311 -51 18014430725931584;-18062588778355 -51 18014430725931528;-113499009\
    11973 -50 18014430725931136;37905963511295 -52 18014430725931080;89261460647815 -52 180144\
    30725931073;8088834351411 -52 18014430725931072;-35285560684235 -51 18014430725931024;-412\
    6988629117 -52 18014430725931017;-445911708410735 -52 18014430725931016;-49783144916155 -5\
    2 18014430723834376;-97778575982715 -52 18014430723833928;13883059507535 -50 1801443072383\
    3872;-10203724901171 -50 18014430723833865;-137036184497997 -52 18014430723833864;11034277\
    615123 -51 18014430721737280;8960835497933 -50 18014430721737224;-106475967285 -47 1801443\
    0721736832;74765047085231 -52 18014430721736776;2947871757885 -51 18014430721736769;124695\
    84161171 -48 18014430721736768;10967392603241 -51 18014430721736720;-2294473145229 -51 180\
    14430721736713;83748554787581 -51 18014430721736712"
theorem prefixPageLength : rows.length = 433 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 3239).take 134) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.rows).drop 167).take 134 := by
  have h := PrefixCheckMain.one 167 134 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.leftWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.leftWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.leftWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.leftWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.leftWindowLength6 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 18217).take 330) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.rows).drop 297).take 330 := by
  have h := PrefixCheckMain.two 297 330 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 464
    (certificateNumeral% "734401802199370595234163424285634333518807687952755906779332228659493\
    81409144346171369811462955507185615368")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 3239).take 134)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 18217).take 330) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-22188527611975 -50 268434537;5811714\
    4638277 -51 268434536;12941415541187 -51 268434532;210038666466995 -52 268434531;-63800872\
    233727 -51 268434444;-738479718059 -50 268434443;-21916970496583 -50 268434435;10540489673\
    5769 -52 268434433;15876757395417 -51 268434432;23009007541145 -50 266337680;2873740165039\
    3 -50 266337679;-3165917089021 -48 266337677;200564918563341 -52 266337676;-1846106904481 \
    -50 266337389;24696457923999 -50 266337388;-23336086751405 -51 266337385;128016554717561 -\
    52 266337384;-55099783508505 -51 266337380;184494245355677 -52 266337379;-88476405586993 -\
    51 266337327;-23922587036193 -49 266337324;17102639247917 -51 266337320;-13344657330507 -5\
    1 266337319;2493234530665 -48 266337318;25784238365191 -51 266337315;117893015862227 -52 2\
    66337314;1187135630019 -51 266337313;-27941647506895 -51 266337292;-4462258863465 -48 2663\
    37283;-13092660880811 -51 266337281;15876757395417 -51 266337280;-7215923856817 -49 266336\
    365;-5705238172329 -50 266336364;30594288134061 -51 266336361;96222972280931 -52 266336360\
    \x3b2785688424489 -51 266336356;212809623319307 -52 266336355;16092138857387 -49 266336296\
    \x3b-4961276430381 -50 266336295;-27367669624465 -50 266336291;4487292816877 -49 266336290\
    \x3b5810115150527 -51 266336289;19154589735047 -50 266206704;253905358642665 -52 266206703\
    \x3b49759990620427 -51 266206480;4624818069179 -48 266206479;30444240047429 -50 266206477;\
    149832265792037 -52 266206476;945025120899 -47 266206473;13638858313337 -50 266206472;2017\
    4699658341 -51 266206415;-32249720807349 -50 266206408;139109366135 -49 266206406;-2048767\
    9856813 -50 266206320;-8599503417041 -50 266206319;6306494965143 -49 266206313;-2404118937\
    3849 -51 266206312;-31002584501241 -51 266206310;-30412094262809 -50 266206308;15690717472\
    3635 -52 266206307;3593071507407 -50 266206287;-3027889506319 -50 266206280;-1238367535474\
    5 -51 266206278;3726381596821 -48 266206275;67858921476415 -52 266206274;-33260361689163 -\
    51 266206223;-67137368092937 -51 266206220;-11688300002637 -51 266206216;-5779127222899 -5\
    0 266206214;-1356238491567 -47 266206211;3425237857873 -51 266206210;25302887833601 -52 26\
    6206209;1187135630019 -51 266206208;101545708399669 -51 266204560;-5038979109633 -49 26620\
    4559;1229170502857 -46 266204557;-13563665803753 -51 266204556;39124531327087 -51 26620427\
    2;-13460767113875 -50 266204271;22186550818543 -50 266204269;-7422285332925 -48 266204268;\
    -7938453684517 -48 266204265;-25766326697861 -50 266204264;41173444692387 -51 266204260;42\
    41820551979 -51 266204259;-5303676294581 -49 266204239;1074586844587 -51 266204236;9086420\
    021933 -49 266204232;-7345309452511 -50 266204230;-12159780213177 -51 266204227;3609269373\
    103 -50 266204226;-38622928192953 -51 266204172;-5655257005667 -51 266204163;-616000058697\
    3 -50 266204162;5810115150527 -51 266204160;-3460592561321 -51 266203248;54424627005463 -5\
    0 266203247;-51107578778673 -51 266203241;-18132038779913 -50 266203240;2780471145553 -50 \
    266203236;6724169625515 -47 266203235;-20386950868029 -51 266203208;-132877768247 -46 2662\
    03206;1889719722883 -49 266203203;6711238219109 -50 266203202;50249168449295 -51 266202608\
    \x3b160533910871409 -51 266202607;6426060119391 -47 266202224;82245359532699 -51 266202223\
    \x3b26375797600265 -51 266202217;157997683526653 -51 266202216;6664567094463 -50 266202212\
    \x3b238240431106265 -52 266202211;-50816087922369 -51 266202127;13571498478207 -50 2662021\
    24;32903820314417 -51 266202115;14547404952893 -50 266202113;139109366135 -49 266202112;41\
    302441875017008511 -72 266140941;341677887615548999241 -72 266140937;159938117048929122794\
    1 -75 266140936;360388366539205581223 -75 266140684;48074201850950620297 -73 266140680;-25\
    808871541141 -51 266140675;60284587232659 -52 266140673;31288814663921 -49 266140672;32997\
    36704335 -51 134217200;15903499115955 -50 134217199;8145044847693 -50 134216879;-957664896\
    7213 -51 134216874;15429682342313 -50 134216869;12710182434245 -51 134216816;2964883109928\
    5 -51 134216815;-17823948726335 -51 134216810;1777789156073 -51 134216809;1688450386845 -5\
    2 134216808;35457034550851 -51 134216805;-9155487009763 -49 134216804;8793127274401 -49 13\
    4216803;15546963490433 -50 134216783;-10474422936321 -51 134216778;-21405932252481 -51 134\
    216776;62217052885877 -52 134216775;2813943804205 -49 134216773;-26044331786089 -51 134216\
    771;19813875729603 -51 134216770;-26681290605209 -50 134216719;-23611205617119 -51 1342167\
    18;5202946451641 -50 134216716;6120385504011 -51 134216715;7556355619101 -51 134216709;-58\
    62023567707 -50 134216707;561863791875 -45 134216706;18455043125043 -52 134216705;-1673469\
    3934475 -51 134216704;2922553464579 -49 134151664;42855705996043 -51 134151663;-1928182909\
    9665 -51 134151503;1764443846129 -50 134151502;-11696427771389 -50 134151498;-204502610395\
    47 -50 134151440;-22631652331343 -49 134151439;-43008252207745 -50 134151438;1554030714036\
    5 -50 134151437;-27260285152355 -52 134151436;-35379549487113 -50 134151434;8263665636309 \
    -49 134151433;20228215665223 -50 134151432;-1056558986959 -51 134151407;83067282505 -46 13\
    4151406;-9459648369973 -50 134151404;51731660853823 -52 134151403;6482559255971 -50 134151\
    402;-60342952365771 -50 134151400;654087736327 -51 134151399;-8969387415 -45 134151343;427\
    3359433021 -48 134151338;-7472796816975 -49 134151336;2059176357875 -47 134151335;-3554480\
    9491457 -51 134151333;2592493962517 -49 134151280;-12185426564829 -51 134151279;3096752367\
    767 -48 134151274;178152679849 -48 134151273;1132425499097 -49 134151272;-10667251515351 -\
    51 134151271;-6446335541919 -49 134151269;14070356931883 -50 134151268;16937507436869 -51 \
    134151267;27603090234723 -51 134151247;3889614698557 -49 134151242;30081671728977 -50 1341\
    51240;11096964588747 -51 134151239;5244498435161 -51 134151237;-20364270952361 -51 1341512\
    35;19813875729603 -51 134151234;-1779285923427 -51 134151183;-8359134513855 -49 134151182;\
    22778602968265 -50 134151180;24709361105949 -51 134151179;21163645130921 -50 134151178;-19\
    393154378067 -51 134151176;-23087911953827 -50 134151175;-14876256451591 -50 134151173;-24\
    82951401217 -48 134151171;-8904812980359 -50 134151170;-29838801831369 -52 134151169;44133\
    81543413 -49 134151168;40427751449 -48 134149616;80837949677795 -52 134149615;-44543195077\
    681 -51 134149583;47756638597967 -52 134149582;8545448291363 -51 134149520;2795495937805 -\
    51 134149519;1067738754059 -51 134149518;-38164990403137 -51 134149517;-23846342443545 -5\
    2 134149516;-21993829156083 -51 134149487;-17522643931351 -51 134149486;-29278477703671 -5\
    1 134149484;25989091752487 -51 134149483;-31896605588083 -51 134149295;-9285577632407 -51 \
    134149294;-84283229337635 -51 134149292;25148623830931 -51 134149291;48193970901613 -51 13\
    4149290;-40744375786253 -51 134149285;-2733469730265 -50 134149232;34890597593899 -51 1341\
    49231;22537980243633 -49 134149230;-35792081693183 -51 134149229;59933565373859 -50 134149\
    228;-110435846777309 -51 134149227;-180022484233 -51 134149226;-57334528399403 -51 1341492\
    25;90853300280563 -52 134149224;1665490988455 -51 134149221;-16630679775229 -50 134149220;\
    67787908588555 -51 134149219;4023251439027 -49 134149199;-33823164533793 -51 134149198;471\
    77130692899 -51 134149196;5715706866885 -51 134149195;-1792091403559 -49 134149194;1271168\
    82488697 -51 134149192;30953537658259 -51 134149191;34783445655 -51 134149189;171903326564\
    51 -50 134149187;654087736327 -51 134149186;6945784264463 -51 134149135;25113310026865 -5\
    1 134149134;-39773428484613 -51 134149132;10442458045873 -50 134149131;25252203423853 -51 \
    134149125;-30448197465133 -50 134149123;1368752609121 -50 134149122;1055363254957 -48 1341\
    49120;22262713013061 -51 134148592;73177611641941 -52 134148591;-33903942026359158495 -73 \
    134148271;1076168344411021549149 -75 134148266;1466121944048085552757 -74 134148261;-65196\
    614714548268805 -73 134148208;-314024860189211792579 -74 134148207;5672647758023097264439 \
    -75 134148202;-161468557217737726359 -74 134148201;659092602462425628017 -73 134148200;-54\
    3783215587598818473 -75 134148197;756303171466147309819 -74 134148196;-3039020245058290402\
    47 -73 134148195;48968088150193 -51 134148175;1261163623461514669385 -75 134148170;2365056\
    3619378730285 -72 134148168;5260515970337 -48 134148167;85556403633013239165 -72 134148165\
    \x3b-1508701939980197644395 -74 134148163;231902117705883 -52 134148162;-6627776738611 -4\
    9 132120048;23181508321027 -50 132120047;-915584897361 -49 132120015;-6175324771029 -51 13\
    2120014;-21432965080237 -51 132119952;15672258023269 -50 132119951;3147386817851 -50 13211\
    9950;35800182571343 -51 132119949;24830773458119 -50 132119948;-49211524837187 -50 1321197\
    27;-284077076713 -48 132119726;-108729312412809 -51 132119724;4013736329051 -49 132119722;\
    26653350657947 -51 132119717;-26350531603599 -51 132119664;-3401738846981 -49 132119663;-1\
    8525008464097 -51 132119662;26478256103447 -51 132119661;-277603897049 -47 132119660;16589\
    677620007 -50 132119658;41082587812721 -51 132119657;20578257382717 -51 132119656;-4805273\
    7177693 -51 132119653;-24686834388473 -49 132119652;55727955275857 -51 132119651;499533293\
    2539 -51 132119631;4748478905315 -50 132119630;33667819079033 -51 132119628;-980016401777 \
    -45 132119626;20659730481567 -50 132119624;2450067605991 -49 132119623;31659993694991 -51 \
    132119621;2366934305205 -49 132119619;2214394123745 -51 132119618;21495624699647 -51 13211\
    9599;53579194140241 -51 132119598;-13533550302987 -51 132119596;9981801783099 -49 13211959\
    4;45594180633213 -51 132119592;13820558279181 -49 132119591;35530728661313 -51 132119590;1\
    0178187180327 -51 132119589;-2646211321785 -51 132119587;5219607265297 -51 132119586;43553\
    37774633 -49 132119585;-3453828068521 -49 132119567;502935239551 -48 132119566;21520673688\
    495 -51 132119564;-1361204114519 -47 132119557;-8495885544629 -50 132119555;995575926349 -\
    48 132119554;-13088974404345 -51 132119553;-16734693934475 -51 132119552;-9749817888289 -5\
    0 132119024;38678125918597 -50 132119023;-18205090969703 -49 132118991;18153938179065 -51 \
    132118990;23190645761071 -51 132118928;-6265527956511 -48 132118927;-2198390417975 -46 132\
    118926;30844004485889 -51 132118925;5925330460109 -51 132118924;-54162708232855 -51 132118\
    703;8207080037991 -51 132118702;-51121460719421 -51 132118700;28809389263887 -51 132118698\
    \x3b34983075969731 -51 132118693;-2281349611775 -45 132118640;-14807677962539 -51 13211863\
    9;-589054809265 -45 132118638;1069270915431 -51 132118637;-27940448762257 -51 132118636;-2\
    9022033424487 -51 132118634;3242623241 -44 132118633;20283203343041 -50 132118632;-1236311\
    9932251 -48 132118629;-4854486690075 -49 132118628;-32114336045539 -51 132118627;578828168\
    4501 -51 132118607;5808071359717 -48 132118606;-3773588993771 -50 132118604;-2333654236116\
    1 -51 132118602;6216355295505 -51 132118600;9974276336287 -50 132118599;1449525034715 -47 \
    132118597;1436440841171 -50 132118595;4661361205527 -50 132118594;46081658431829 -51 13211\
    8575;13607176462969 -51 132118574;-3082034745997 -48 132118572;9265380702999 -50 132118570\
    \x3b37753666980901 -51 132118568;26705176151403 -51 132118567;31719516956431 -51 132118566\
    \x3b15349433916441 -51 132118565;4907906689327 -51 132118563;-10826786127457 -50 132118562\
    \x3b-14834520832305 -51 132118561;35928900292859 -51 132054512;41556098768267 -51 13205451\
    1;-28104147356101 -49 132054479;5592455388075 -48 132054478;-99995439918909 -51 132054416;\
    -38539082914547 -51 132054415;-44231133265603 -51 132054414;28040740429983 -50 132054413;-\
    4477879393473 -48 132054412;-10435567763263 -49 132054351;-13011880419865 -49 132054350;-4\
    2151098066003 -50 132054348;-6742653726671 -50 132054346;2326532619051 -48 132054288;-7116\
    5714648241 -50 132054287;-3017934453525 -49 132054286;15315500230009 -49 132054285;-150639\
    89341901 -50 132054284;-72635281145197 -51 132054282;484176212143 -49 132054281;1159421334\
    9519 -48 132054280;-988142065721 -47 132054255;36318447513935 -51 132054254;1152279662463 \
    -51 132054252;-1152253545401 -50 132054250;-116690966497181 -51 132054248;2166124403051 -4\
    9 132054247;9613787336291 -50 132054191;1743056309617 -49 132054190;5218666732781 -51 1320\
    54188;50360289994797 -51 132054186;16375766684383 -50 132054184;15648060881105 -50 1320541\
    83;-41608154491045 -51 132054181;-26821251126393 -50 132054128;-37182681255813 -51 1320541\
    27;-5818042580815 -48 132054126;15975234140245 -50 132054125;-24045842119927 -50 132054124\
    \x3b205022696859479 -51 132054122;71410079557159 -51 132054121;1528952439413 -48 132054120\
    \x3b-114607024283 -51 132054119;-76953103811279 -51 132054117;-12013421862315 -50 13205411\
    6;-9158132770675 -50 132054115;36296847190025 -51 132054095;41479851309347 -51 132054094;-\
    10820829960273 -50 132054092;-32595075885945 -51 132054090;12409689710261 -49 132054088;-1\
    1678310880497 -51 132054087;4245105349437 -49 132054085;3303298174093 -49 132054083;221439\
    4123745 -51 132054082;56224462884109 -51 132054063;-16473799981089 -51 132054062;-64890355\
    452367 -51 132054060;5444649061625 -50 132054058;-1170805235723 -48 132054056;441803143595\
    7 -48 132054055;3931760208591 -49 132054053;-13251628190947 -51 132054051;-3365915505461 -\
    48 132054050;-11006223433923 -51 132054049;-36358678425953 -51 132054031;-2303653064953 -4\
    8 132054030;15630282878791 -50 132054028;59094896363947 -51 132054026;-3541132307649 -49 1\
    32054024;-18075256064365 -51 132054023;-43271396738941 -51 132054021;-2593717982489 -47 13\
    2054019;14464452807011 -51 132054018;-37395253214731 -51 132054017;4413381543413 -49 13205\
    4016;18082238943479 -51 132053488;13198509764291 -49 132053487;-102514219165045 -51 132053\
    455;30813856548917 -51 132053454;-2441401426487 -46 132053392;41107071586823 -51 132053391\
    \x3b852835514035 -50 132053390;2565306264149 -47 132053389;2336401868079 -49 132053388;-93\
    50171249047 -49 132053327;-101114335528879 -51 132053326;-34222496808361 -51 132053324;495\
    0056631427 -51 132053322;-131151258721109 -51 132053264;-39552337086359 -50 132053263;-941\
    09250379685 -51 132053262;4739569293881 -48 132053261;-7043204515827 -51 132053260;1903975\
    4415733 -50 132053258;-13030117056777 -51 132053257;-3165117229135 -51 132053256;-13515675\
    767863 -50 132053231;40790798571411 -51 132053230;-61283602769375 -51 132053228;3119062655\
    505 -47 132053226;16470047164567 -51 132053224;4471846280277 -50 132053223;15675282840537 \
    -50 132053167;46587568536393 -51 132053166;33652283046337 -50 132053164;-30409897471495 -5\
    0 132053162;-97965448904305 -51 132053160;14633839039753 -50 132053159;-2144338989177 -50 \
    132053157;-14971244592393 -51 132053104;28493898556601 -49 132053103;9079667668233 -49 132\
    053102;-17284889708083 -51 132053101;174074878172289 -51 132053100;-100297276757259 -51 13\
    2053098;-12646715809213 -48 132053097;45187292754951 -50 132053096;-12414648106383 -50 132\
    053095;-59296915964373 -51 132053093;-12806699060647 -49 132053092;96228181930211 -51 1320\
    53091;-740825605933 -48 132053071;-27573903133877 -51 132053070;3165793888523 -46 13205306\
    8;278651069379 -49 132053066;62524319301835 -51 132053064;-5704029055205 -50 132053063;196\
    29844794113 -51 132053061;21940555018601 -50 132053059;4661361205527 -50 132053058;8398655\
    3707117 -51 132053039;21405820566677 -50 132053038;22586951852339 -51 132053036;6706955676\
    533 -51 132053034;-36075725920449 -51 132053032;3735329150795 -49 132053031"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 845
    (certificateNumeral% "119823921276945146408997909215627093831186738323226554201377069679507\
    6631956852796305495880987934247636149620788424590013886867700532003266375024259577129062\
    4931207869032070048439253117634721872442644458911782642983192919674077507206590583165318\
    7059227164371530381624089688338355741607499436238917710319539541")
    (EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.take 378)
      (EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.take 467) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "41939268111 -51 132053029;-1548877271\
    905 -51 132053027;379873019331 -47 132053026;-2111958581683 -48 132053025;27363827661097 -\
    51 132052464;192779067412153 -52 132052463;-104885009340371 -50 132052431;122829367648801 \
    -51 132052430;-16910332636181 -49 132052368;-138756138142769 -51 132052367;13790489561395\
    3 -51 132052366;-37411701070167 -51 132052365;91567927027917 -51 132052364;-23576228603639\
    7 -51 132052143;-30755644114433 -51 132052142;4327804533373 -49 132052140;102348540275069 \
    -52 132052138;19472477333209 -51 132052133;14316793358621 -50 132052080;2918908301985 -50 \
    132052079;61453153246955 -50 132052078;61439606780153 -50 132052077;125489454174639 -51 13\
    2052076;150195068908037 -51 132052074;-39568507835273 -51 132052073;150521226731999 -51 13\
    2052072;111522690489221 -51 132052069;33409154644077 -51 132052068;15205848579993 -50 1320\
    52067;-6788763481775 -50 132052047;-42146998883203 -51 132052046;1079116508041 -47 1320520\
    44;27215612772957 -51 132052042;9279824875039 -49 132052040;67968224243973 -52 132052039;-\
    1158386225543 -50 132052037;6430376128907 -51 132052035;2166124403051 -49 132052034;135945\
    76741151 -51 132051983;3864224973069 -51 132051982;5092328690263 -51 132051980;30133522268\
    29 -51 132051973;-32389517198493 -51 132051971;28259194179381 -51 132051970;1055363254957 \
    -48 132051968;210092043624030761097 -73 132051406;1943969358183662945739 -75 132051118;186\
    0825442407136786415 -75 132051116;-43296761007523016873 -75 132051114;20261885057201976462\
    1 -74 132051109;924694972592346511899 -74 132051054;92790637224374387455 -75 132051050;-97\
    8901325036128574619 -75 132051049;1016220183968743385141 -74 132051045;1362028852841173672\
    271 -75 132051044;-618596881143039521511 -74 132051043;-67815006237191 -51 132051023;-5304\
    65381860692339841 -73 132051022;273913205899858450703 -74 132051020;-55889121979474022417 \
    -70 132051018;-3067764065099391913403 -75 132051016;53223555554629 -52 132051015;112355223\
    462226415793 -74 132051013;-265995551331812541655 -73 132051011;171155862720775 -52 132051\
    010;15770288124321 -51 131988976;9406173449817 -48 131988975;1881101808913 -51 131988815;4\
    5159575781383 -51 131988814;-15465796168677 -49 131988810;-108411581611413 -51 131988752;1\
    034956907671 -51 131988751;-28540708316699 -49 131988750;12874519074017 -51 131988749;1231\
    7925713251 -49 131988748;-28879731462181 -50 131988746;3651166149353 -47 131988745;4307829\
    5512853 -50 131988744;-11504463818039 -50 131988687;39986476019095 -51 131988682;-53940862\
    27665 -47 131988680;4187271282375 -49 131988678;29131059711279 -51 131988655;359079428961\
    7 -51 131988650;-92757592663287 -51 131988648;3221314695949 -47 131988646;28809580549407 -\
    51 131988645;-2538284011651 -48 131988592;10234776236761 -49 131988591;2725569136791 -51 1\
    31988586;47039113990511 -51 131988585;-19067221163003 -51 131988584;13450082345075 -50 131\
    988582;-35638101376043 -51 131988581;-33536253960641 -51 131988580;235135097847547 -52 131\
    988579;-971707630159 -50 131988559;-21920768201209 -49 131988554;60360813405661 -51 131988\
    552;35301742460981 -51 131988550;4792556127619 -50 131988549;16808540424509 -51 131988547;\
    28178580079539 -52 131988546;1622048631287 -46 131988495;3448083451209 -51 131988494;14684\
    390158163 -50 131988492;206052530397 -44 131988490;-6043832211165 -51 131988488;2687476293\
    7609 -50 131988486;-22916192247185 -51 131988485;44376947163453 -51 131988483;-66582500180\
    69 -50 131988482;4022282622193 -50 131988481;4355337774633 -49 131988480;6279614045037 -5\
    1 131986928;66878023106425 -51 131986927;-211530010421315 -51 131986895;-511614666643 -50 \
    131986894;-168482839052503 -51 131986832;-43113260087975 -51 131986831;-189635632024143 -5\
    1 131986830;20071940236751 -51 131986829;-21022375046403 -51 131986828;-120231586679423 -5\
    1 131986767;-3518056066671 -46 131986766;102679942607933 -51 131986764;-19041345703113 -5\
    0 131986762;-74385876691263 -51 131986704;-1000724934657 -44 131986703;-83442310476607 -5\
    1 131986702;1317101808891 -45 131986701;-6678429305769 -51 131986700;-28662402698645 -49 1\
    31986698;24865503427901 -51 131986697;4916948558251 -50 131986696;9565034339225 -48 131986\
    639;-15868737965789 -49 131986638;2140418658303 -47 131986636;1524098500465 -50 131986634;\
    14197257958717 -50 131986632;-917397665737 -51 131986630;1087141850279 -50 131986607;17301\
    544317291 -51 131986606;-38690599919017 -51 131986604;20039457543487 -50 131986602;3251710\
    6779805 -51 131986600;-22561894589703 -51 131986598;11341065370495 -50 131986597;-66319265\
    94953 -47 131986544;-57823483799377 -50 131986543;4842603528373 -48 131986542;884334260243\
    01 -51 131986541;1183597040361 -50 131986540;-45270038357157 -50 131986538;34079156760689 \
    -51 131986537;22561637526455 -51 131986536;-10456690704601 -51 131986534;-138984845149595 \
    -51 131986533;-54448094934699 -51 131986532;15537349192487 -51 131986531;-86016455751133 -\
    51 131986511;1258076576841 -51 131986510;-2142904399217 -50 131986508;-27216184444793 -50 \
    131986506;-11475772947043 -48 131986504;5590119597885 -50 131986502;407930202699 -46 13198\
    6501;6945041439655 -50 131986499;-1264491563247 -51 131986498;-2567752365683 -51 131986447\
    \x3b9286998137273 -50 131986446;-496275203395 -49 131986444;-5048939986209 -50 131986442;-\
    28984694210559 -50 131986440;5040198862475 -50 131986438;28296313561869 -51 131986437;6802\
    090051305 -51 131986435;-114074779017 -51 131986434;-14834520832305 -51 131986432;10135747\
    307369 -51 131985904;28560626865973 -49 131985903;-10715262781651 -47 131985743;2011124844\
    005 -51 131985742;173110451161 -45 131985738;-55295801935363 -50 131985680;56102398891539 \
    -50 131985679;-4825601303491 -51 131985678;21493367739 -40 131985677;261465802522739 -52 1\
    31985676;-10478623820687 -49 131985674;355987014849 -46 131985673;53705271762275 -51 13198\
    5672;67994025095569 -51 131985615;26515321227091 -51 131985610;25937853978515 -51 13198560\
    8;9696261347889 -51 131985606;-18804297531639 -49 131985583;-54694164391177 -50 131985578;\
    -4530222157261 -46 131985576;-25704687407399 -51 131985574;3185161533887 -49 131985573;-59\
    654909392567 -50 131985520;-31516840517547 -49 131985519;-241295978854869 -51 131985514;77\
    174479491701 -51 131985513;41157278608465 -50 131985512;-7257654191847 -48 131985510;55319\
    563037331 -51 131985509;16122582367277 -50 131985508;147483896417013 -52 131985507;-224376\
    82628783 -49 131985487;-14271427642093 -51 131985482;-136436290845651 -51 131985480;-91216\
    60837087 -50 131985478;48011007019175 -51 131985477;310248917513 -45 131985475;21876570550\
    7 -45 131985474;31006925159265 -51 131984880;107392724596105 -51 131984879;23577499863041\
    1 -51 131984559;75191600388081 -50 131984554;-1392208381401 -52 131984549;99467747189471 -\
    51 131984496;178144470445579 -51 131984495;115519372826033 -50 131984490;74077282849399 -5\
    0 131984489;192234152076323 -52 131984488;-20590069294103 -50 131984485;57692604446493 -5\
    1 131984484;193513227534743 -52 131984483;19026415850697 -51 131984399;43128324907609 -51 \
    131984398;22410277477189 -50 131984396;24967366181299 -51 131984389;-49661688577951 -51 13\
    1984387;19445230666815 -50 131984385;4187271282375 -49 131984384;-8793636483813934800735 -\
    76 131923279;-637731151511070983183 -75 131923278;1638398899736201863007 -76 131923274;-26\
    29791102012627826547 -76 131923214;-7758495166454701401793 -77 131923213;-4123537998403622\
    020291 -77 131923210;-7748432153888501232265 -77 131923209;-541797098835008537171 -77 1319\
    23208;8742076757326986694545 -77 131923023;263424340518151874481 -77 131923018;94375350761\
    0637922259 -75 131923016;458408369827 -50 131923013;82083079232535 -52 131923010;485150704\
    6427999708631 -76 131922959;-372240277460847522285 -73 131922958;-1405676799164360817047 -\
    77 131922956;2055072212536052692725 -76 131922954;-340971586294483307415 -76 131922952;133\
    23334088831 -51 131922949;17403377738047 -51 131922947;1438653925089 -48 131922946;-156932\
    13121991 -51 131922945;101504212666757 -52 131922944;-6979340451903 -50 125828560;37842472\
    53607 -50 125828558;17675193458319 -51 125828496;-7843516115961 -50 125828495;283441925834\
    57 -51 125828494;-3311050631881 -49 125828492;-117693163959 -51 125828462;188017178981 -5\
    1 125828460;3087992366627 -50 125828240;-3508686881049 -50 125828239;-182847454481 -50 125\
    828238;-28620216132553 -51 125828236;-10662791305307 -50 125828235;-32362932494421 -50 125\
    828234;3951879796669 -51 125828233;14677534411021 -49 125828229;-240246849465 -45 12582822\
    8;-8033933128049 -51 125828206;-13105693857495 -51 125828204;674152023381 -50 125828203;30\
    463511518243 -51 125828201;8350730609611 -50 125828200;12246094397627 -49 125828196;-17382\
    126741119 -51 125828195;-70053661478719 -51 125828144;-63458532983735 -51 125828143;100685\
    33563387 -50 125828142;7572173722321 -49 125828140;21333888378677 -51 125828139;-325808029\
    71913 -50 125828138;-25316224592145 -51 125828137;23540274827467 -51 125828136;-2983316875\
    013 -48 125828135;13801551739141 -51 125828134;-8931308185077 -51 125828133;-1766710402770\
    5 -51 125828132;18453628188245 -50 125828131;15056972604513 -51 125828130;-6590319414001 -\
    50 125828129;-8414066570621 -50 125828110;-2667056842173 -49 125828108;-4532928675531 -50 \
    125828107;-3820784601971 -51 125828100;16193880101407 -50 125828099;16256185125413 -50 125\
    828097;-10475377354003 -51 125828096;11156268625827 -50 125827536;-1711549973651 -50 12582\
    7534;-10224667487543 -50 125827472;-38217653403441 -51 125827471;-10195370887477 -51 12582\
    7470;7546715205839 -51 125827468;18543353043659 -51 125827438;-2416314775635 -50 125827436\
    \x3b-2588830617115 -48 125827216;-8588341978513 -49 125827215;3645520735143 -47 125827214;\
    -3632333738603 -50 125827212;515842692789 -50 125827211;-35999376133713 -51 125827210;-998\
    9022924591 -51 125827209;28228781408899 -51 125827205;58515950636199 -51 125827204;-569802\
    62072147 -51 125827182;30819933001227 -51 125827180;-2063343123735 -51 125827179;-82792733\
    111543 -51 125827177;-40697019418147 -51 125827176;-2515898468781 -51 125827172;-136199565\
    3597 -51 125827171;-36525171440769 -51 125827120;-19360913534317 -50 125827119;-4897304815\
    735 -50 125827118;-8386431668069 -51 125827116;397558995131 -50 125827115;16032864424073 -\
    51 125827114;2965534724855 -47 125827113;-11317757612559 -49 125827112;7078329379651 -50 1\
    25827111;-1808824251193 -51 125827110;-32994619250533 -51 125827109;-2050327382441 -48 125\
    827108;-6409408966347 -51 125827107;3509067338587 -50 125827106;-72852266475 -49 125827105\
    \x3b6983951564761 -50 125697552;88730148179001 -51 125697520;2778020996851 -46 125697519;1\
    294583560743 -47 125697488;29234620539233 -51 125697487;9853497020773 -51 125697486;804684\
    50611 -47 125697424;9762230634397 -50 125697423;4493636801189 -49 125697422;-138905945403\
    7 -49 125697420;2507540475263 -51 125697392;3160600781351 -51 125697391;-42203294013 -43 1\
    25697390;825056082339 -50 125697388;6851990408873 -50 125697360;-3987420927625 -50 1256973\
    59;8307139723565 -49 125697358;27003403768501 -51 125697356;-60844203393 -50 125697355;-28\
    82155759631 -48 125697354;6922708533381 -51 125697328;11454633434905 -48 125697327;-431369\
    75207763 -51 125697326;36243375500377 -51 125697324;20161886724387 -50 125697323;-89123017\
    12015 -51 125697322;4361826192827 -48 125697321;-10022074677787 -51 125697296;-13960984877\
    033 -50 125697295;-689806276905 -47 125697294;-1667861142989 -50 125697292;38246494061747 \
    -51 125697291;68461929225255 -51 125697290;27274264660667 -51 125697289;-24723128966113 -5\
    1 125697288;772330723511 -48 125697232;-51637356606819 -51 125697231;692157728729 -51 1256\
    97230;36107540995767 -51 125697228;8324622543745 -49 125697227;-39108814262645 -51 1256972\
    26;-16668977294715 -51 125697225;21344969587861 -51 125697224;-21657229209301 -51 12569722\
    2;-50589801527869 -51 125697200;-84017881188689 -51 125697199;-10584602917223 -49 12569719\
    8;-8160367261889 -50 125697196;-32662749184371 -51 125697195;7174029688041 -51 125697194;-\
    12870787062659 -50 125697193;16912685564559 -50 125697192;-45726942523379 -51 125697190;-4\
    585080691219 -48 125697189;-31473982343825 -51 125697168;-18631976423653 -50 125697167;305\
    31874066255 -51 125697166;-9980866676543 -50 125697164;-29740341465579 -51 125697163;32988\
    13838205 -50 125697162;216032509531 -45 125697161;16976125796777 -50 125697160;-2543021750\
    3841 -51 125697158;-33794671747303 -51 125697157;-14093852175445 -50 125697156;-4002420364\
    873 -51 125697136;-1976471914541 -48 125697135;-1405574230047 -51 125697134;3239780094849 \
    -50 125697132;13549483024295 -50 125697131;63147214884769 -51 125697130;-34150472714283 -5\
    1 125697129;-3086810452957 -49 125697128;-19630697210763 -51 125697126;2042753372121 -48 1\
    25697125;41064645355263 -51 125697124;-10747342418947 -51 125697123;11097751167877 -50 125\
    697104;1824181580441 -50 125697103;-40594207484805 -51 125697102;51991317788751 -50 125697\
    100;6698654992805 -50 125697099;4539756204529 -51 125697098;-9356666128351 -50 125697097;-\
    57732614673173 -51 125697096;6893525302567 -51 125697094;14965417755609 -51 125697093;-285\
    51373796931 -51 125697092;-70345320939675 -51 125697091;-102936467561 -50 125697090;-10347\
    969749893 -51 125697072;-819888506573 -48 125697071;9236219038911 -50 125697070;1967379403\
    931 -47 125697068;-847343319507 -50 125697067;-19944610084333 -50 125697066;-210257701690\
    1 -48 125697065;-30875548367583 -51 125697064;7385166887393 -51 125697062;16030036903377 -\
    51 125697061;-8452712828481 -51 125697060;39102019262167 -51 125697059;-14923628468939 -5\
    1 125697058;-6590319414001 -50 125697057;8775380844673 -51 125697040;-50465113962367 -51 1\
    25697039;-2455321660879 -49 125697038;-5978937674139 -49 125697036;4249757265755 -49 12569\
    7035;4354397028851 -49 125697034;13546228276751 -50 125697033;-12643419222415 -51 12569703\
    2;4352076137459 -51 125697030;-11402129124591 -49 125697029;-1169869753159 -46 125697028;5\
    8514178329955 -51 125697027;26345707168313 -50 125697026;32325977435383 -50 125697025;-183\
    63115365943 -50 125697024;63700684415801 -51 125696528;43416884574801 -50 125696496;950412\
    91632047 -51 125696495;-20321883329789 -51 125696464;-558129186773 -50 125696463;-10795687\
    51 -45 125696462;5137809132817 -50 125696400;40684147054065 -51 125696399;4170601919801 -5\
    1 125696398;3370533271561 -50 125696396;12156447664841 -51 125696368;-1000756378033 -49 12\
    5696367;499327798755 -47 125696366;-12408634947885 -51 125696364;-110324920857201 -51 1256\
    96336;-17188236080151 -48 125696335;-78743465702957 -51 125696334;-38672199907401 -51 1256\
    96332;-12108040887505 -49 125696331;181882099223825 -51 125696330;-44979180468039 -51 1256\
    96304;-21785616886743 -48 125696303;30410394296835 -51 125696302;-13708524519267 -50 12569\
    6300;-20423938004237 -51 125696299;-4289648276973 -48 125696298;5369159384567 -50 12569629\
    7;51299479688587 -51 125696272;1877666467195 -51 125696271;-51057001374615 -50 125696270;7\
    6463345567021 -51 125696268;901672618679 -50 125696267;15862911082085 -51 125696266;562596\
    36559883 -51 125696265;19974914966965 -51 125696264;24296664382595 -50 125696208;807655343\
    6349 -49 125696207;-37911414658345 -51 125696206;-6039040039887 -50 125696204;-24056372219\
    605 -51 125696203;-15621160045791 -49 125696202;-9488878473179 -50 125696201;123915354524\
    7 -49 125696200;-5527864692367 -51 125696198;-12771125018347 -49 125696176;-5083959646831\
    1 -51 125696175;-745026443691 -46 125696174;4835870236629 -50 125696172"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 920
    (certificateNumeral% "119493296895029011376298544888548704380115840873659454846635911402050\
    0641082043838168250282273438007212094975120632639887261675208450708549458324081436813875\
    8180113681881834067021103574680172604180757862547769307462705776424399168478622659386126\
    7595910602423718242642045691977147926951626179911476195223052394")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 378).take 502)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 467).take 418) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4588860527397 -51 125696171;-10634391\
    4621749 -51 125696170;103457006981027 -51 125696169;15108288321509 -50 125696168;-12557911\
    414583 -50 125696166;-23398396679395 -50 125696165;6075046995493 -51 125696144;12409482119\
    95 -47 125696143;6735692413019 -49 125696142;-23159372033 -45 125696140;49736413010751 -5\
    1 125696139;-37530421975885 -51 125696138;-61324456938079 -51 125696137;-1449334377163 -4\
    9 125696136;5820234003089 -49 125696134;7553879629853 -49 125696133;6595122378779 -51 1256\
    96132;5842165205585 -50 125696112;-8667713908541 -51 125696111;-27551376878627 -51 1256961\
    10;26413699055049 -50 125696108;25849625734801 -51 125696107;-5212155476857 -48 125696106;\
    80820412744387 -51 125696105;-106377098793839 -51 125696104;-9420180518031 -50 125696102;-\
    9850359277249 -49 125696101;-18580023243841 -51 125696100;-3493551133111 -47 125696099;-49\
    465875725711 -51 125696080;10780164040153 -51 125696079;-22896585365179 -50 125696078;6043\
    429951143 -51 125696076;16678988051591 -51 125696075;10142161115869 -51 125696074;57156693\
    09429 -49 125696073;-11430962192711 -49 125696072;25263615083265 -51 125696070;-8862063232\
    6541 -51 125696069;7942011186355 -48 125696068;-10173714527751 -51 125696067;-103074041247\
    9 -51 125696066;70483406132739 -51 125696048;3233325399675 -49 125696047;-502713862893 -5\
    0 125696046;-1805488674203 -50 125696044;-2518108380031 -50 125696043;-11390012463427 -51 \
    125696042;1524679689089 -48 125696041;-1389403159483 -46 125696040;-1793942691063 -49 1256\
    96038;-1970615030503 -48 125696037;-16012575031653 -51 125696036;-44696246422281 -51 12569\
    6035;-58320878214477 -51 125696034;-72852266475 -49 125696033;5427428225857 -51 125695440;\
    35327734372607 -51 125695438;2655461605823 -48 125695376;12771110634189 -49 125695375;7867\
    4189165573 -51 125695374;42228537486191 -50 125695372;-9291698798581 -51 125695342;1387797\
    8191931 -51 125695340;-8557987736855 -49 125695152;-15913899550719 -50 125695151;514702987\
    2359 -51 125695150;-22679071258169 -51 125695148;-33804290453909 -51 125695147;-9197080570\
    159 -49 125695145;-26258330443321 -51 125695141;11708548231065 -50 125695120;-118147813994\
    493 -51 125695119;1569519546169 -47 125695118;-11270272029593 -51 125695116;-1462789462563\
    1 -51 125695115;2856971921629 -49 125695114;3331875373009 -48 125695113;-67181313581671 -5\
    1 125695109;34644535219627 -51 125695108;-15084249811851 -50 125695088;52526203633955 -51 \
    125695087;-102658818421 -46 125695086;41736409635235 -51 125695084;5632009621503 -51 12569\
    5083;41859445613931 -50 125695082;-16843688171995 -51 125695081;-12861606077935 -49 125695\
    080;-15382167408853 -51 125695077;1306842148169 -48 125695076;-27964489617359 -51 12569507\
    5;2012335404527 -51 125695056;6048392597135 -49 125695055;10384183784381 -51 125695054;159\
    76641379237 -51 125695052;-56889853973 -49 125695051;-10896412556241 -50 125695050;-753495\
    1334231 -50 125695049;-124021115767 -50 125695048;-16784387207489 -51 125695046;-313818056\
    76035 -50 125695045;-17371256273827 -51 125695044;10673273064749 -50 125695043;80528744586\
    31 -51 125695042;2374595639885 -49 125694990;-22829913389309 -51 125694988;1774851575887 -\
    51 125694987;1166380645765 -46 125694981;3109234808797 -49 125694980;41943157954189 -50 12\
    5694979;-7300352410715 -51 125694978;5315466956493 -50 125694976;479527435531 -45 12569441\
    6;3240358437979 -51 125694414;52035243402671 -51 125694352;24059152580285 -49 125694351;65\
    19912393557 -47 125694350;126604702952269 -51 125694348;15904792719723 -50 125694318;-6006\
    74530835 -51 125694316;-64924484895827 -51 125694128;-40210285354137 -49 125694127;-748621\
    3286915 -47 125694126;-262122957595687 -51 125694124;-65051483843 -48 125694123;-311193150\
    4807 -47 125694121;5180583384781 -49 125694117;-82672807909433 -51 125694096;-832306653070\
    9 -50 125694095;-40034961155587 -51 125694094;-119028833642409 -51 125694092;300473961719 \
    -49 125694091;-5835756628427 -51 125694090;-172741433217813 -51 125694089;-69475355704875 \
    -51 125694085;32474879826275 -49 125694084;-14129695340783 -50 125694064;69513850491 -48 1\
    25694063;63547422439449 -51 125694062;29695675577613 -50 125694060;8992949477859 -51 12569\
    4059;11871733761005 -51 125694058;7390547443497 -49 125694057;-51092487275201 -51 12569405\
    6;107407138362605 -51 125694053;-35127474977635 -50 125694052;-331908756919 -44 125694051;\
    -12055642190329 -50 125694032;-26196261812561 -51 125694031;353930700841 -46 125694030;204\
    75022707837 -51 125694028;-3991270540569 -51 125694027;7998502430849 -51 125694026;-328184\
    5115911 -50 125694025;-23338991570027 -51 125694024;-5748261263251 -51 125694022;149493937\
    59925 -51 125694021;-54357982246717 -51 125694020;-32237934510249 -51 125694019;4049331913\
    89 -51 125694018;38962354784261 -51 125693456;18348598516935 -50 125693424;18085371469093 \
    -50 125693423;51446540165879 -51 125693392;-1166118065729 -48 125693391;2285002513559 -51 \
    125693390;3403592733589 -51 125693328;-694179190741 -48 125693327;-10369645378701 -51 1256\
    93326;480497794461 -47 125693324;-11245881816029 -49 125693296;-752306469747 -50 125693295\
    \x3b-10686350103369 -51 125693294;1462094985697 -51 125693292;-5657946802177 -47 125693104\
    \x3b-74043113319391 -50 125693103;114841825840167 -51 125693102;-5402409495453 -51 1256931\
    00;-42036396540815 -50 125693099;-1319656905033 -44 125693098;685952246183 -50 125693093;-\
    61627406594177 -51 125693072;-12303858643667 -48 125693071;15237209364411 -51 125693070;-4\
    2872749526267 -51 125693068;-30378010118579 -50 125693067;-15940042735347 -49 125693066;-3\
    4236130844595 -51 125693065;8558529787377 -50 125693061;-17397950456865 -51 125693060;6404\
    971071463 -51 125693040;-146352446210053 -51 125693039;-1380172059997 -50 125693038;-45862\
    784756095 -51 125693036;696840064403 -45 125693035;-40538440056203 -50 125693034;-20774369\
    461795 -49 125693033;-1968248843109 -47 125693032;-134943254481533 -51 125693029;-30585658\
    41881 -51 125693028;-17902841288195 -51 125693027;43559972259531 -51 125692976;-1185911059\
    0165 -50 125692975;-972471320223 -51 125692974;37296916569379 -51 125692972;1026991515728\
    9 -51 125692971;-64371536504537 -51 125692970;-42564890476583 -50 125692969;-6949930930605\
    9 -51 125692968;-1604096212937 -49 125692966;19432900589345 -51 125692965;22283032116633 -\
    51 125692964;41682386820891 -51 125692963;-21657229209301 -51 125692961;42229687728651 -5\
    1 125692944;-3092166724449 -51 125692943;12170469956773 -51 125692942;-6444267734389 -50 1\
    25692940;6880283765815 -51 125692939;-9015922320387 -51 125692933;12893410245015 -51 12569\
    2932;-8443791924673 -50 125692931;16884170267003 -51 125692929;-978967398241 -47 125692928\
    \x3b23143925676946254566499 -77 125692432;-12524823960987842766627 -77 125692400;157423041\
    4309247161041 -76 125692399;1049452903821360488823 -76 125692368;-443529748562028149515 -7\
    2 125692367;2089515983991 -51 125692366;474551216928972270223 -75 125692304;58044517740939\
    24046161 -77 125692303;39404559710321 -51 125692302;-17701317316181 -51 125692300;31174458\
    60017046190317 -76 125692272;25619733654211461897285 -77 125692271;11855172167465 -51 1256\
    92270;-33593643782205 -51 125692268;33719681822931 -51 125692267;-41794075981364151638661 \
    -77 125692080;-19565093569950313972105 -75 125692079;-4555855356511314655735 -76 125692078\
    \x3b-111392708033058662923 -76 125692076;-5294707097641756550865 -76 125692075;-4994580546\
    408094803387 -76 125692074;2538153846735514640531 -75 125692069;12665649527334266352247 -7\
    7 125692048;-3323350932138800152381 -74 125692047;-3385345631551117677197 -77 125692046;-1\
    565687732141467253231 -77 125692044;-5597752965585379394683 -77 125692043;-223363618622741\
    35852287 -77 125692042;-11305823495309360531 -69 125692041;-13945893097335163122575 -76 12\
    5692037;5776499951807768231195 -76 125692036;16973576418120413837143 -77 125692016;1633724\
    84310123513975 -77 125692015;-422286912284011750117 -76 125692014;-5755730801007558820301 \
    -77 125692012;757954242842380102647 -75 125692011;-2906263036667369814039 -74 125692010;-6\
    422164625167206846881 -77 125692009;-3902300719880240707461 -76 125692008;-381254556478921\
    494795 -77 125692005;5573993518566340182085 -76 125692004;-5700214299592311712449 -76 1256\
    92003;1466028120126125057921 -76 125691952;4798534029854661262361 -76 125691951;-616914893\
    6847 -51 125691950;2040116614283 -48 125691948;-2191390869269 -48 125691947;17986732768274\
    73386975 -76 125691946;6863403816061629507723 -76 125691945;-2517404186905762542327 -75 12\
    5691944;6164580961153 -51 125691942;5805954486656532987681 -76 125691941;63923136043068854\
    9459 -75 125691940;22762808755389328754217 -77 125691939;48678515581595 -51 125691937;2565\
    6469284063 -51 125631952;5301320272259 -50 125631950;121951009678981 -51 125631888;3652789\
    1596979 -51 125631887;32868284358835 -49 125631886;36618807654191 -50 125631884;5164296408\
    8665 -51 125631854;609486319749 -49 125631852;-11247379150995 -49 125631792;11240075160169\
    3 -51 125631791;-12107469184813 -49 125631790;-12465134011463 -49 125631788;-433932335997 \
    -48 125631787;8112882842391 -49 125631786;74018789424783 -51 125631785;-15181977767749 -5\
    0 125631758;39674054752299 -51 125631756;-3986916198865 -51 125631755;-8547733038299 -50 1\
    25631753;-9674928051261 -51 125631752;-16344932781627 -51 125631632;-3486880959803 -50 125\
    631631;-8092103073357 -51 125631630;-2419523029751 -46 125631628;10870511602819 -51 125631\
    627;3228377859367 -48 125631626;155311030052627 -51 125631625;-23961816174529 -51 12563162\
    4;-7396986521733 -49 125631621;-5603088143483 -49 125631620;12873148560437 -50 125631598;2\
    810057185961 -48 125631596;30616811632933 -51 125631595;-10496319469175 -49 125631593;-271\
    14534914511 -50 125631592;-46166295664681 -51 125631588;3233645363761 -48 125631587;-42279\
    65351839 -51 125631536;-2159356307241 -51 125631535;12927526134315 -51 125631534;106170638\
    21411 -51 125631532;19750359969755 -50 125631531;-747789202767 -50 125631530;1333389580182\
    7 -50 125631529;317190171613 -51 125631528;4596127156585 -48 125631525;-2944215736013 -49 \
    125631524;-5299711273463 -50 125631523;-5245876132539 -49 125631522;-102936467561 -50 1256\
    31521;-17652702367017 -49 125631502;8518754457815 -51 125631500;-11042306323721 -51 125631\
    499;-39438477643825 -50 125631497;12316634203263 -51 125631496;43059112923337 -51 12563149\
    2;3993601653359 -48 125631491;29508343083833 -51 125631489;387686269655 -51 125631488;8044\
    6080803513 -50 125630928;86370066801869 -51 125630926;216185501273099 -51 125630864;110465\
    66634617 -49 125630863;97867796424871 -50 125630862;40312909461463 -50 125630860;174836124\
    0543 -48 125630830;5448984842561 -47 125630828;-148684291130347 -51 125630768;-37241564979\
    5635 -51 125630767;-259485528393909 -51 125630766;-8410285461789 -47 125630764;-1934723031\
    07475 -51 125630763;103691586712075 -51 125630762;212367520571871 -51 125630761;-813976889\
    95715 -51 125630734;21057636029383 -50 125630732;-2931567543989 -49 125630731;-12550539562\
    3233 -50 125630729;-94893339260605 -51 125630728;-73668637297943 -51 125630608;44976522968\
    695 -51 125630607;-90085944148281 -51 125630606;-188088984591531 -51 125630604;60677737699\
    595 -51 125630603;-2494039155453 -46 125630602;-3782391635795 -47 125630601;-1171890424476\
    3 -50 125630600;-41196532818213 -51 125630597;3262124976977 -51 125630596;652094449373 -4\
    6 125630574;2400665473959 -46 125630572;12018882196353 -49 125630571;99046597673055 -49 12\
    5630569;1352857160117 -47 125630568;2601101120287 -50 125630564;-28808650580827 -51 125630\
    563;-129739310051585 -51 125630512;-15867446299329 -51 125630511;-13849895914261 -48 12563\
    0510;39268079761587 -51 125630508;-639635049679 -45 125630507;1321092201991 -47 125630506;\
    12156402778283 -50 125630505;20122696709949 -51 125630504;-48600029474241 -51 125630501;-8\
    918121544797 -51 125630500;-17138169727515 -51 125630499;-49005714790491 -51 125630498;-10\
    30740412479 -51 125630497;184057157233981 -51 125627920;20426391031723 -51 125627888;21957\
    500328549 -51 125627887;101850268268441 -50 125627856;100159891263449 -50 125627855;319624\
    71787603 -51 125627854;27456759833007 -48 125627792;197648269978455 -51 125627791;15177147\
    302739 -48 125627790;17199504595383 -49 125627788;2134151724285 -49 125627760;449969352787\
    81 -50 125627759;39843724814821 -51 125627758;1644415336197 -48 125627756;-7865905755697 -\
    51 125627728;-37161988231589 -49 125627727;23855385003559 -51 125627726;1203261035787 -46 \
    125627724;-81516952987823 -50 125627723;12223176567569 -50 125627722;82512805029899 -51 12\
    5627696;-15882580620661 -48 125627695;-79904511265569 -51 125627694;-26471709349235 -50 12\
    5627692;-19639861948631 -49 125627691;7983514272295 -47 125627690;-60378225935397 -51 1256\
    27689;-37396018352621 -49 125627664;-118967518705689 -51 125627663;-4088636555663 -50 1256\
    27662;9260373902925 -50 125627660;15087478748607 -51 125627659;-72468365675561 -51 1256276\
    58;-33076004121483 -49 125627657;-48740275414971 -51 125627656;1663102846985 -49 125627568\
    \x3b-12776805466625 -48 125627567;252413299380651 -51 125627566;125454271036173 -51 125627\
    564;45688349732965 -50 125627563;-40560671592251 -50 125627562;115833544507429 -51 1256275\
    61;-114934844416581 -51 125627560;42998850183983 -51 125627557;-28406447568065 -50 1256275\
    36;-92487445095909 -50 125627535;153617245631439 -51 125627534;2078351503929 -49 125627532\
    \x3b-8764628811615 -51 125627531;-2626204568803 -50 125627530;38413206253705 -51 125627529\
    \x3b-188223907671371 -51 125627528;1319245065517 -51 125627525;-8401158995765 -51 12562752\
    4;59220311189401 -51 125627504;-59299239311023 -51 125627503;22266254668809 -49 125627502;\
    33348495736879 -51 125627500;73692478600233 -51 125627499;-98306695669551 -51 125627498;-1\
    6265581556875 -51 125627497;-68123413143881 -50 125627496;-8919921352165 -50 125627493;117\
    65947305931 -51 125627492;12620984553131 -51 125627491;-43759385750139 -50 125627440;-1655\
    1620138365 -50 125627439;-453477549807 -47 125627438;31162271049069 -51 125627436;32344813\
    17251 -48 125627435;-51112311451521 -51 125627434;33709289033471 -51 125627433;12788879913\
    459 -50 125627432;1336548358011 -46 125627429;-7057452760359 -48 125627428;-1991950321900\
    9 -51 125627427;8052874458631 -51 125627425;-20414570474007 -51 125627408;-18370771431 -3\
    9 125627407;-32217734732975 -51 125627406;-2268913176333 -51 125627404;-15822001036505 -5\
    1 125627403;-508154654415 -50 125627402;-46920611565007 -50 125627401;4195899772827 -50 12\
    5627400;-29369244570999 -51 125627397;1829368009635 -51 125627396;-5559771334209 -51 12562\
    7395;24562801615379 -51 125627393;-22556500393019 -51 125627392;33640027698949 -51 1256267\
    34;25909740824047 -51 125626731;-134297159100814470701 -70 125626704;-13426154120012094264\
    653 -75 125626702;-9006582423621782310391 -75 125626699;19222173891124509959317 -76 125626\
    698;-12724797826057110438237 -77 125626667;-14057065729391809274863 -77 125626666;10598678\
    083960352659535 -76 125626665;-31365612289450902518191 -76 125626544;-70954566460461915896\
    843 -77 125626543;18457591723317208120185 -76 125626542;8990720056500544342075 -75 1256265\
    39;1655979348284269490857 -77 125626538;-31011662933266674370471 -77 125626537;82315089610\
    57669340197 -76 125626533;-4259464145051096559727 -75 125626512;-14607814920482429132065 -\
    75 125626511;9579551578906804812379 -77 125626510;4931990843889981604117 -76 125626507;-33\
    72267807387043802129 -77 125626506;-1391297859001259562045 -75 125626505;-2439051193892538\
    5155139 -77 125626504;-18852926154025358517983 -77 125626501;-547659349488706428229 -77 12\
    5626500;7856209768840287654095 -75 125626475;3056381063092712508249 -75 125626474;38430868\
    77590231139013 -76 125626473;4982257929613205545683 -77 125626469;-1124194957241718706194\
    7 -77 125626468;-929230710791216505825 -77 125626467;-6465124609393003707193 -75 125626416\
    \x3b5580233992060952311765 -76 125626415;2570766246619 -50 125626414"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 880).take 508) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.rows).drop 368).take 508 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 368
    508 EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 885).take 404) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.rows).drop 373).take 404 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 373 404
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 912
    (certificateNumeral% "299615522477052651225786567397977364876176626658619722371026329142787\
    7929700768928411060848759524379980252025213595889252954258051737432361814058656663163531\
    3738497681293365514161335557832094613696849091956494091547418648277247534713989511025117\
    023068727594272848227111437071777002745685447620851262636599976")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 880).take 508)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 885).take 404) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2291653908873 -51 125626412;379033800\
    56359 -49 125626411;6281445780544480569399 -75 125626410;-310863752595610112267 -74 125626\
    409;-20554498603184714245683 -77 125626408;18158999779496053756141 -77 125626405;429504401\
    72326683707 -70 125626404;13726153214059902140121 -77 125626403;112594163434537 -51 125626\
    401;478405578245 -43 125625808;18136850306215 -48 125625806;337849413811339 -51 125625744;\
    35137052472701 -49 125625743;-16270806002147 -51 125625742;-14213242609637 -51 125625740;6\
    690016770157 -48 125625710;2859327609283 -46 125625708;388550429906655 -51 125625488;-5682\
    310211381 -48 125625487;35343381591375 -49 125625486;-79784067770713 -50 125625484;1300261\
    9685141 -50 125625483;10322490974879 -49 125625482;-108744397033379 -51 125625481;53467454\
    02887 -48 125625477;20644952318071 -50 125625476;9715002862953 -49 125625454;-116416236039\
    383 -51 125625452;18979361058763 -49 125625451;-162048629023597 -50 125625449;-91370993651\
    761 -51 125625448;-52149636278503 -50 125625444;-96352380282819 -51 125625443;-64833633363\
    27 -51 125625358;-22800933126919 -50 125625356;3157514089899 -49 125625355;-5045222719199 \
    -47 125625348;1228447175279 -49 125625347;-587581122621 -50 125625344;15803716855849 -51 1\
    25566256;98744219273 -45 125566254;-2574261418037 -51 125566252;-2616440783253 -50 1255662\
    50;5399612077691 -51 125566249;-13755722436699 -50 125566159;-1124664812189 -49 125566154;\
    731226019857 -48 125566153;6412048814149 -51 125566151;5151686036243 -49 125566062;-148884\
    98201791 -50 125566060;3503099053971 -50 125566059;-9235343042407 -51 125566057;-133631844\
    72697 -51 125566054;-16578522944521 -50 125566052;-1424159182839 -51 125566051;13508112495\
    381 -51 125565966;-2464014724429 -51 125565964;-9992768535099 -51 125565963;-544897971215\
    1 -49 125565961;-4424454054855 -51 125565958;6671517708043 -50 125565956;-22774177950261 -\
    51 125565955;-487138406733 -51 125565953;4251247781291 -50 125565952;45484865539857 -50 12\
    5562352;38157311087255 -50 125562351;24944370087109 -51 125562192;17594046396739 -51 12556\
    2191;-696868629075 -47 125562190;10811476665521 -51 125562186;1782553257367 -47 125562160;\
    27228579255711 -51 125562159;-3452513272469 -49 125562158;-3945677744085 -51 125562156;678\
    618917385 -49 125562154;-5893882892903 -51 125562153;34056649537769 -51 125562096;69708066\
    44061 -49 125562095;5984717953241 -49 125562094;5270180488493 -48 125562092;-737945919407\
    5 -51 125562091;21872112031331 -51 125562090;-1491694505669 -49 125562089;12764318355797 -\
    50 125562063;10124987757865 -51 125562058;6312150761071 -50 125562057;-3769289782021 -51 1\
    25562055;-50037342546351 -51 125562031;-19549839256979 -51 125562026;-17142545504063 -51 1\
    25562025;3335850238363 -51 125562023;-429538089141 -46 125562022;1706842614595 -50 1255620\
    21;51960912063141 -51 125561968;10857400615739 -51 125561967;1114168884497 -47 125561966;6\
    008798100081 -49 125561964;3765439544587 -49 125561963;10512654950343 -50 125561962;182613\
    92743369 -50 125561961;-1987115130625 -49 125561959;3825750804127 -51 125561958;1448549089\
    953 -50 125561957;-11640110028057 -49 125561956;20184970012181 -51 125561955;322915164625\
    1 -51 125561872;-27738561347323 -51 125561871;-17494544311801 -51 125561870;4709484472173 \
    -51 125561868;14316649275577 -50 125561867;34357402354735 -51 125561866;-6593057067851 -5\
    0 125561865;-4547059217539 -51 125561863;-6551980091441 -51 125561862;-42732291202157 -51 \
    125561861;26168943906125 -51 125561860;4158482716229 -50 125561859;1151600949987 -48 12556\
    1857;16643035274407 -51 125561856;86194263246773 -51 125560272;42662997734513 -51 12556027\
    0;126290628656383 -51 125560208;16453214213771 -49 125560207;108498807184293 -50 125560206\
    \x3b40945862304333 -50 125560204;879019219171 -46 125560174;28923160002295 -51 125560172;3\
    8426021648997 -51 125560112;122822522470671 -51 125560111;-684693678095 -47 125560110;5248\
    6965432751 -50 125560108;56560135407 -49 125560107;-5360456738409 -50 125560106;-211213573\
    14507 -51 125560105;-5759981236835 -50 125560016;4366376910921 -49 125560015;2254361296639\
    9 -50 125560014;27901286887935 -51 125560012;4453556423113 -49 125560011;-1964378212711 -5\
    1 125560010;11006624312507 -50 125560009;-2847375939323 -51 125560007;-62354548925319 -51 \
    125559952;-16399286831981 -51 125559951;-84654461211495 -51 125559950;-15661114224573 -48 \
    125559948;-1162009119559 -47 125559947;-24969216348141 -50 125559946;-44116366499629 -51 1\
    25559945;-16221494459271 -51 125559943;43387977676689 -51 125559942;-5584087242519 -47 125\
    559941;-669298777815 -49 125559940;35583916585273 -50 125559918;12070069505027 -48 1255599\
    16;12914451166907 -51 125559915;49516503445965 -51 125559913;44095442432075 -51 125559910;\
    -130609347297917 -51 125559908;6704435800323 -51 125559907;14041980391051 -51 125559822;29\
    46698674205 -48 125559820;-18974243876121 -51 125559819;5604241378919 -51 125559817;-20665\
    744899557 -51 125559814;6321994785641 -49 125559812;36530894375299 -51 125559811;485977181\
    0405 -51 125559808;109483842611907 -50 125559088;62782836684419 -48 125559086;292368943527\
    13 -49 125559084;16799303790167 -50 125559082;21289323633143 -50 125559081;60234441471515 \
    -49 125558991;154053086737371 -51 125558986;17840879721209 -50 125558985;54165264374457 -5\
    1 125558983;68905719600115 -50 125558894;18726854836247 -48 125558892;113889339225963 -51 \
    125558891;-125404279402023 -50 125558889;99430303193973 -51 125558886;-59391690673429 -49 \
    125558884;-77514506545475 -50 125558883;-4553458400195 -49 123731408;5937718197111 -51 123\
    731406;4904117886403 -49 123731344;-24555343792757 -51 123731343;10206874284881 -51 123731\
    342;281044844505 -50 123731340;-32881006073315 -51 123731088;32969334363957 -51 123731087;\
    -1561253499861 -49 123731086;-16076139704491 -51 123731084;-712699370515 -46 123731082;-86\
    60401690995 -51 123731081;46372081385143 -51 123731077;8219018430371 -51 123731076;3302916\
    9831627 -51 123731054;8142490641091 -50 123731052;5218460528457 -48 123731049;177793535641\
    45 -51 123731048;-21064556660147 -51 123731044;-13371271268711 -50 123731043;-104251535987\
    781 -51 123730992;-17784389713503 -49 123730991;41971897540677 -51 123730990;-157903845209\
    41 -49 123730988;-822512187483 -51 123730986;-24225061196219 -51 123730985;41611896719505 \
    -51 123730984;5777806381759 -51 123730983;-9923544578679 -50 123730982;-13521498955205 -5\
    1 123730981;9485764832479 -49 123730980;19078312131635 -51 123730979;45959781539289 -51 12\
    3730978;-101768470005 -50 123730977;14858197625585 -51 123730958;435022488975 -49 12373095\
    6;-27575494107999 -51 123730948;18619850891469 -51 123730947;3631253299943 -50 123730945;-\
    10475377354003 -51 123730944;702762546601 -47 123730384;9478819989019 -50 123730382;913463\
    8901531 -51 123730320;-7637677837705 -49 123730319;941300731445 -51 123730318;-45813048116\
    3 -47 123730316;-45855681929635 -51 123730064;-71883072124567 -51 123730063;-260997794507\
    5 -51 123730062;-21647651527979 -50 123730060;-26842250009629 -51 123730058;-123652922310\
    9 -46 123730057;-13156321287091 -51 123730053;59585516703707 -51 123730052;-3766521475844\
    1 -51 123730030;7074590887457 -50 123730028;-80244125100529 -51 123730025;-40011664527 -4\
    8 123730024;27645067743073 -51 123730020;16594937207497 -50 123730019;-12752596321733 -51 \
    123729968;-564401511177 -44 123729967;-19033451178245 -51 123729966;-13657973964465 -50 12\
    3729964;1225409861189 -48 123729962;14394674397383 -49 123729961;-19458327144901 -50 12372\
    9960;4967614243243 -50 123729959;-9247951469793 -51 123729958;-29477567445121 -50 12372995\
    7;-13507517362491 -51 123729956;18934334701065 -50 123729955;22146885271679 -50 123729954;\
    -501159321909 -49 123729953;27095330509173 -51 123600400;9271237825559 -49 123600368;23550\
    405161479 -50 123600367;-14629097291879 -50 123600336;53393887776113 -51 123600335;1312584\
    8638753 -51 123600334;16821878089683 -51 123600272;-1127316305509 -49 123600271;1021669722\
    699 -48 123600270;1977879122897 -49 123600268;-46146577771229 -51 123600208;-22873276587 -\
    44 123600207;3037773541071 -49 123600206;-2542375155201 -48 123600204;-3651110081859 -50 1\
    23600202;-7937941692977 -50 123600176;8263325341063 -50 123600175;-482968045397 -47 123600\
    174;1732495678099 -51 123600172;-15860310465903 -49 123600170;31857376175245 -50 123600169\
    \x3b-3905015027779 -47 123600144;-25230605056035 -50 123600143;29814877920249 -50 12360014\
    2;-51057340314467 -51 123600140;74049395719049 -51 123600138;21541721982263 -51 123600137;\
    4593556407555 -51 123600136;12292601992877 -50 123600080;1497768690293 -49 123600079;42839\
    653078967 -51 123600078;1123952900747 -49 123600076;-56731431116261 -51 123600074;13043093\
    918725 -51 123600073;33507776283455 -51 123600072;2769766262871 -51 123600070;684789797186\
    3 -49 123600048;-18571635978527 -51 123600047;-129709942871 -43 123600046;10540981713913 -\
    50 123600044;8927316156143 -50 123600042;-5877765558181 -50 123600041;31744070516735 -51 1\
    23600040;-9081989973983 -51 123600038;-29082530919181 -51 123600037;41344810448899 -51 123\
    600016;-12059366384715 -50 123600015;-3472508155541 -48 123600014;43766585026037 -51 12360\
    0012;17283010861433 -50 123600010;29437252471471 -50 123600009;6319752094101 -49 123600008\
    \x3b4848110158609 -51 123600006;-17893199365407 -50 123600005;-708489388185 -51 123600004;\
    -25084590482841 -51 123599984;240615170831 -46 123599983;213384809 -46 123599982;-12937476\
    707255 -51 123599980;100202797450893 -51 123599978;2095687487103 -50 123599977;25389443526\
    813 -51 123599976;553687646281 -51 123599974;16155510726341 -50 123599973;-8885290223967 -\
    51 123599972;-17839065376319 -51 123599971;-16787740376431 -51 123599952;-7819023424807 -5\
    0 123599951;-60006124951953 -51 123599950;60477073358467 -51 123599948;-8810166759079 -49 \
    123599946;-1878094847023 -51 123599945;-45736645447311 -51 123599944;32780803240161 -51 12\
    3599942;16050808912027 -51 123599941;-44948481114995 -51 123599940;-50534670732743 -51 123\
    599939;2920672439777 -50 123599938;597720058173 -51 123599920;-14085768047065 -50 12359991\
    9;1774374788005 -49 123599918;-2601194196095 -47 123599916;-7461203154865 -51 123599914;-3\
    3954016648279 -51 123599913;-3273451990997 -51 123599912;-26145575161671 -51 123599910;395\
    19755785191 -51 123599909;66496161337343 -51 123599908;4919430511137 -48 123599907;2681886\
    074721 -51 123599906;-101768470005 -50 123599905;18298934082093 -50 123599888;-59287060093\
    057 -51 123599887;-289644052677 -48 123599886;-30579077059753 -51 123599884;-2143453300097\
    5 -51 123599882;-1630789747607 -50 123599881;-20576937170197 -50 123599880;21942512198171 \
    -51 123599878;-565887087629 -45 123599877;-9437167121905 -50 123599876;15209802293837 -50 \
    123599875;23928732377359 -51 123599874;1980947559283 -47 123599873;-18363115365943 -50 123\
    599872;87331197619381 -51 123599376;49774634486879 -51 123599344;17427101315131 -50 123599\
    343;-290371427381 -50 123599312;-5173399090783 -50 123599311;4863451509889 -50 123599310;3\
    9987789853829 -50 123599248;2482218805739 -50 123599247;22300447286581 -51 123599246;-1165\
    0190146631 -51 123599244;-39273360276447 -51 123599184;-115426253531865 -51 123599183;-698\
    34302156629 -50 123599182;-41849638930691 -51 123599180;161386833734359 -51 123599178;1036\
    3718031535 -51 123599152;-3445844695567 -46 123599151;-11108013569947 -51 123599150;-23408\
    55934293 -47 123599148;-1685293003049 -47 123599146;40325453296843 -51 123599145;-13919584\
    734367 -48 123599120;-91698684301653 -51 123599119;-132210579233213 -51 123599118;-8185855\
    278479 -50 123599116;66422056728875 -50 123599114;2044395020133 -48 123599113;906550941509\
    89 -51 123599112;6119645616035 -47 123599056;5919270874875 -51 123599055;-17482102893523 -\
    50 123599054;-1008971690289 -47 123599052;-8732793869911 -48 123599050;-111767321175 -45 1\
    23599049;-40971908800067 -51 123599048;-5095272972577 -49 123599046;-3138235862381 -49 123\
    599024;36047341786619 -51 123599023;17581174515433 -51 123599022;-14168529196201 -51 12359\
    9020;-104771814667933 -51 123599018;8407268411379 -48 123599017;2796600721503 -51 12359901\
    6;-16697714905209 -51 123599014;-21443001306481 -51 123599013;39457190609631 -51 123598992\
    \x3b113732582943707 -51 123598991;-2207308115905 -48 123598990;-41625165965145 -51 1235989\
    88;32130342033 -43 123598986;-108304041579135 -51 123598985;3204740557907 -51 123598984;32\
    500103530539 -50 123598982;-12525266509497 -51 123598981;2280951353379 -48 123598980;72926\
    221050787 -51 123598960;10903173578889 -50 123598959;-11228270309719 -50 123598958;5339260\
    9303657 -51 123598956;-25730236696197 -50 123598954;49763740394569 -50 123598953;-36618905\
    900637 -51 123598952;-77275248233797 -51 123598950;8209803962583 -50 123598949;-8158689789\
    881 -51 123598948;20460812012813 -51 123598947;4857176429809 -49 123598928;-1321677710147\
    3 -51 123598927;-6464758367075 -48 123598926;2915636257783 -49 123598924;32957788093845 -5\
    1 123598922;2892680072759 -48 123598921;7262893570373 -51 123598920;1872142292637 -48 1235\
    98918;-6094825086805 -48 123598917;65567098599015 -51 123598916;37980030956167 -51 1235989\
    15;-7306586021633 -51 123598914;24549844512827 -49 123598896;41149048360045 -51 123598895;\
    -12035325373053 -51 123598894;599977946487 -50 123598892;17977494172849 -50 123598890;-272\
    00037571013 -50 123598889;-2305255342159 -48 123598888;-4744252284793 -51 123598886;-20753\
    916934265 -50 123598885;-38988325551327 -51 123598884;7737597871601 -49 123598883;74618633\
    2109 -49 123598882;-501159321909 -49 123598881;-5954389696937 -51 123598288;-153001432251\
    9 -50 123598286;53328827979769 -50 123598224;25250421002895 -51 123598223;26345978026423 -\
    51 123598222;62567660503853 -51 123598220;-1054809486357 -46 123598000;1763877033081 -49 1\
    23597999;20433640693373 -50 123597998;-39909035851849 -50 123597996;-7726336758859 -48 123\
    597993;6122193814805 -51 123597989;38851259173385 -50 123597968;-97184596242515 -51 123597\
    967;-1285726015 -37 123597966;59681450288411 -51 123597964;4367915255311 -48 123597962;312\
    01199024495 -50 123597961;-33966462508515 -50 123597957;39599559867611 -51 123597956;-6885\
    4448647605 -51 123597936;21694590812147 -51 123597935;-33365190345221 -51 123597934;208290\
    62837183 -51 123597932;26240920552001 -49 123597930;716058202263 -50 123597929;-2642894313\
    9735 -51 123597928;-9211826820199 -49 123597925;48123604575303 -51 123597924;-537448554285\
    5 -49 123597923;-13135660149169 -50 123597904;-10718614078499 -50 123597903;1503945043728\
    3 -51 123597902;11357710652659 -50 123597900;-4456592189633 -48 123597898;-15913822685795 \
    -50 123597897;1587521948767 -48 123597896;-10270725325879 -50 123597894;-17633319788935 -5\
    1 123597893;-1157993577669 -47 123597892;11699606874647 -50 123597891;-8440033739793 -51 1\
    23597890;2977024248593 -49 123597838;-11594829986875 -49 123597836;968775652947 -49 123597\
    829;-2391838464905 -50 123597828;69742242007111 -51 123597827;12468687938571 -51 123597826\
    \x3b5315466956493 -50 123597824;14502534926139 -51 123597264;33758384118445 -50 123597262;\
    9298486830237 -48 123597200;65464293817253 -51 123597199;7439628849989 -51 123597198;48019\
    813711833 -51 123597196;-20331865114487 -51 123596976;-112260454009505 -51 123596975;89251\
    46104281 -49 123596974"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 1388).take 508) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.rows).drop 364).take 508 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 364 508
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 1289).take 301) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.rows).drop 265).take 301 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 265
    301 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 809
    (certificateNumeral% "118084991702433209213079852638352241390609193968864499540870455311044\
    0413631763503920181727469035893822591751229021736913767834673386356816953166974135736002\
    0423563403216658251229048153531669515695980327898276917028731941494961395365360536928596\
    7855717293494879921266936214622565496005736860738524302652517024")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 1388).take 508)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 1289).take 301) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-218968149346367 -51 123596972;-29526\
    710725487 -51 123596969;22746862721443 -50 123596965;-3064886473455 -47 123596944;-3023972\
    3482951 -51 123596943;4779434698453 -48 123596942;-19968605122867 -50 123596940;2269393284\
    87 -47 123596938;-43606615707269 -49 123596937;-57788894324723 -51 123596933;9174741462517\
    1 -51 123596932;-6628389046607 -48 123596912;21648528489203 -51 123596911;-10578801675332\
    7 -51 123596910;-18817561645717 -49 123596908;1595537466527 -46 123596906;83310686699529 -\
    51 123596905;-13348137448055 -51 123596904;52069500696533 -51 123596901;11737257783247 -5\
    0 123596900;45197643504319 -51 123596899;20601352423261 -51 123596880;-23083320305609 -51 \
    123596879;875311388865 -49 123596878;11292355204779 -49 123596876;423853571965 -51 1235968\
    74;-9214167004675 -51 123596873;-1353865738889 -46 123596872;-2953326933151 -49 123596870;\
    -5672530597719 -49 123596869;-84619323783389 -51 123596868;-10443607867653 -48 123596867;2\
    601580786779 -51 123596866;5341774873191 -50 123596304;-39802747369495 -50 123596272;29318\
    001215991 -50 123596271;18727051443389 -50 123596240;19662108932151 -50 123596239;35940652\
    20821 -50 123596238;6350017949801 -50 123596176;-4210992805673 -49 123596175;-203351650328\
    9 -51 123596174;3674713401289 -50 123596172;-73549714363853 -51 123595952;-18839327989793 \
    -49 123595951;28962150163303 -49 123595950;7132219334321 -50 123595948;-48103256657609 -5\
    1 123595946;807947622357 -45 123595941;-22926689778267 -49 123595920;-77853751399653 -51 1\
    23595919;10130391014801 -50 123595918;2028091882871 -50 123595916;-18053645815071 -51 1235\
    95914;-44639895053533 -51 123595913;-2860814835741 -48 123595909;31777437554103 -51 123595\
    908;-102160328318745 -51 123595888;-58936146606813 -51 123595887;55161952835895 -50 123595\
    886;-82573902202677 -51 123595884;-49847277258897 -51 123595882;-9765116916479 -50 1235958\
    81;-20893679745869 -51 123595880;-10523938936013 -48 123595877;-185799896295 -45 123595876\
    \x3b454559583337 -47 123595875;81617718375659 -51 123595824;12337612762361 -51 123595823;3\
    982627345155 -50 123595822;1627390159327 -47 123595820;-7608309842755 -51 123595818;-10727\
    7406563979 -51 123595817;-49121261378069 -51 123595816;-6298486004313 -51 123595814;-92084\
    18291337 -50 123595813;23955840608327 -51 123595812;723777321107 -45 123595811;27697662628\
    71 -51 123595809;15284406550401 -51 123595792;-3086280348537 -50 123595791;6588675382695 -\
    50 123595790;-2837530456325 -49 123595788;-30686022718503 -51 123595781;2660147072549 -50 \
    123595780;-37687804953649 -51 123595779;802491799933 -48 123595777;-978967398241 -47 12359\
    5776;18444179323363 -49 123534800;-2706336270305 -50 123534798;-17023780952211 -48 1235346\
    40;17623483001327 -51 123534639;66719006856369 -48 123534638;-104760364147487 -51 12353463\
    6;76476020498089 -51 123534634;137974549466425 -51 123534633;53314613795959 -51 123534606;\
    191323329847321 -51 123534601;-8887622478125 -51 123534600;-24364774171665 -51 123534384;-\
    58725069093817 -51 123534383;-78773449065289 -51 123534382;-35486728423383 -51 123534380;-\
    8706958213953 -49 123534378;89091216829295 -51 123534377;-10656638093715 -50 123534376;242\
    25909793279 -50 123534373;8647239020569 -51 123534372;-26761207866387 -50 123534370;-50884\
    94917233 -51 123534369;-160323356972485 -51 123534350;49953457581061 -51 123534348;-257511\
    63013927 -50 123534345;-4089690540627 -51 123534344;122060659908541 -51 123534340;55069214\
    9873 -46 123534339;-8529785832137 -50 123534337;14262771009337 -50 123534336;-328569556474\
    3 -51 123469264;-15776542994239 -51 123469262;-13619107545157 -50 123469200;423434647579 -\
    49 123469199;12149292052657 -50 123469198;-1440122098339 -48 123469196;19481440286959 -51 \
    123469104;-15025967346383 -50 123469103;10540719832581 -50 123469102;4292641364649 -51 123\
    469100;-2616440783253 -50 123469098;5399612077691 -51 123469097;-24721392482511 -51 123469\
    008;-1648016096681 -50 123469007;15486744454915 -51 123469006;-2050675307097 -48 123469004\
    \x3b-1124664812189 -49 123469002;731226019857 -48 123469001;6412048814149 -51 123468999;17\
    414181261703 -51 123468944;-24832619116195 -51 123468943;22050365709727 -50 123468942;8195\
    207499857 -51 123468940;16322838541783 -50 123468938;-1401916131341 -49 123468937;13531242\
    607715 -51 123468935;57375096627 -50 123468934;-19341020788391 -50 123468933;-87426077487 \
    -43 123468932;7411744649955 -50 123468910;-24668341351715 -51 123468908;-1875404246093 -4\
    9 123468905;-21666161375763 -51 123468902;-17946825287045 -50 123468900;16292727203385 -5\
    1 123468899;6792427190625 -49 123468848;20187743827441 -51 123468847;18983852124891 -51 12\
    3468846;6233773017201 -50 123468844;34140152136179 -51 123468842;-14170517953561 -51 12346\
    8841;-389222146673 -49 123468839;-14331355987935 -51 123468838;11659138041 -42 123468837;-\
    70388462404229 -51 123468836;2262092514429 -50 123468835;11317998763909 -50 123468834;-816\
    6252771949 -51 123468833;25486983657265 -51 123468814;4113954925197 -50 123468812;-5448979\
    712151 -49 123468809;-4424454054855 -51 123468806;-15146322669445 -50 123468804;-789993025\
    5705 -50 123468803;-12594198059239 -51 123468801;4251247781291 -50 123468800;-290337191011\
    1 -49 123468240;8386207343763 -51 123468238;11705352436047 -51 123468176;-1542570003873 -4\
    9 123468175;1321953246075 -49 123468174;10627635932445 -50 123468172;16487201847197 -50 12\
    3468080;17091458388021 -51 123468079;-454241635523 -48 123468078;3478142409411 -47 1234680\
    76;45484865539857 -50 123468074;38157311087255 -50 123468073;19436145843859 -51 123467984;\
    14837081384287 -50 123467983;7270289976117 -51 123467982;-5867096207179 -50 123467980;3405\
    6649537769 -51 123467978;6970806644061 -49 123467977;-7379459194075 -51 123467975;23660436\
    771197 -51 123467920;-15099525727791 -50 123467919;1192376198283 -49 123467918;-1173890746\
    2859 -51 123467916;30004679757195 -50 123467914;3288892118041 -50 123467913;2372179274065\
    5 -51 123467911;-2034384992325 -50 123467910;-35469182043599 -51 123467909;15798572333981 \
    -51 123467908;5298586086439 -50 123467886;-7754574835675 -51 123467884;-74435832871633 -5\
    1 123467881;-2591241728509 -48 123467878;-26506982943473 -51 123467876;-1109277327427 -50 \
    123467875;5725703010321 -50 123467824;-13573416993491 -51 123467823;-36852721605 -49 12346\
    7822;-4030975772767 -51 123467820;-3992732514823 -49 123467818;-1694397117097 -50 12346781\
    7;2392944919731 -47 123467815;768859183593 -48 123467814;-1039543071363 -48 123467813;2497\
    80828871 -50 123467812;-1144356412333 -50 123467811;1166580303235 -48 123467810;2428704764\
    257 -50 123467809;41422833156189 -50 123465232;78799850198767 -51 123465200;4402666274331 \
    -48 123465199;-527378317129 -50 123465168;26650729183795 -51 123465167;-3990806677383 -50 \
    123465166;21782984495435 -50 123465104;10320105684535 -50 123465103;6945949224003 -51 1234\
    65102;-8406949823963 -50 123465100;-1052761769709 -48 123465040;48767125515809 -51 1234650\
    39;-1924918431283 -50 123465038;8050210117719 -51 123465036;10811476665521 -51 123465034;1\
    4499586669331 -50 123465008;830051494449 -49 123465007;1839552058667 -49 123465006;1156400\
    416615 -47 123465004;678618917385 -49 123465002;-5893882892903 -51 123465001;1328963523418\
    7 -51 123464944;5752511519157 -51 123464943;-4390978669731 -49 123464942;-8365243175327 -5\
    1 123464940;21872112031331 -51 123464938;-1491694505669 -49 123464937;28955123633555 -51 1\
    23464912;-404686581411 -49 123464911;9312360556343 -51 123464910;12007826224843 -51 123464\
    908;10124987757865 -51 123464906;6312150761071 -50 123464905;-3769289782021 -51 123464903;\
    -23437718722341 -50 123464880;-7427400941479 -49 123464879;2648590693517 -51 123464878;-78\
    066723292797 -51 123464876;-14132030618005 -50 123464874;-19078810953299 -51 123464873;-45\
    876599863261 -51 123464871;-3089794646197 -49 123464870;24960746671345 -51 123464869;80081\
    78444581 -50 123464848;47584756584905 -51 123464847;6788397113315 -51 123464846;1257447556\
    6581 -51 123464844;6885666987413 -49 123464842;3854025038479 -51 123464841;-2710549209733\
    7 -51 123464839;-1690470719857 -51 123464838;12660255720337 -49 123464837;-14610927058745 \
    -51 123464836;-15425246006485 -50 123464816;-30823577409339 -51 123464815;-6690290967149 -\
    49 123464814;2215941590939 -50 123464812;4012402045655 -51 123464810;15132144221309 -50 12\
    3464809;-26630951468119 -50 123464807;-3709227104331 -49 123464806;3715066963931 -49 12346\
    4805;-193382299181 -47 123464804;-29905855436005 -51 123464803;1365645925725 -49 123464752\
    \x3b-25691004645845 -51 123464751;26629174184311 -51 123464750;-13001494530253 -51 1234647\
    48;-2437892678997 -49 123464746;947438938031 -49 123464745;10658240070743 -51 123464743;-1\
    5610572863815 -51 123464742;-802318430171 -50 123464741;-16112807358261 -51 123464740;1496\
    7520046275 -51 123464739;13072168196573 -51 123464737;4452348227807 -50 123464720;-1944923\
    222675 -49 123464719;6437291331457 -51 123464718;9833873272115 -49 123464716;3435740235473\
    5 -51 123464714;-6593057067851 -50 123464713;-4547059217539 -51 123464711;-6551980091441 -\
    51 123464710;-19030100768521 -51 123464709;19968777657923 -50 123464708;6824936835281 -49 \
    123464707;10729893851657 -50 123464705;16643035274407 -51 123464704;39010842583871 -50 123\
    464208;9568245026379 -51 123464176;126984077035771 -51 123464175;49928517022637 -50 123464\
    144;67570929907825 -50 123464143;1628469899559 -48 123464142;3833654094681 -46 123464080;3\
    3950717119141 -49 123464079;12186592123303 -50 123464078;2828017177805 -51 123464076;14904\
    3455319097 -51 123464016;148229174768685 -51 123464015;8008332415621 -47 123464014;1736138\
    5803133 -50 123464012;42662997734513 -51 123464010;30677952521465 -49 123463984;5528688062\
    6185 -50 123463983;169505351983909 -51 123463982;26524954159989 -49 123463980;108498807184\
    293 -50 123463978;40945862304333 -50 123463977;8106237242923 -48 123463920;23598971333933 \
    -51 123463919;2328705807051 -50 123463918;3182892722475 -47 123463916;879019219171 -46 123\
    463914;28923160002295 -51 123463913;31442070960197 -51 123463888;-3815571141275 -50 123463\
    887;6123344242227 -50 123463886;-1454796074115 -48 123463884;22543612966399 -50 123463882;\
    27901286887935 -51 123463881;4453556423113 -49 123463879;-136646141892261 -51 123463856;68\
    639048708927 -50 123463855;93203864495779 -51 123463854;-66808789625651 -51 123463852;-155\
    71613892667 -51 123463850;29546679240655 -51 123463849;-22855936984953 -51 123463847;-8635\
    823864883 -49 123463846;47051868676501 -50 123463845;-28609235191441 -51 123463824;7135610\
    101379 -50 123463823;41075036968879 -51 123463822;24271956001071 -50 123463820;14008529110\
    509 -51 123463818;33307409754217 -51 123463817;-5304745910395 -50 123463815;5607851885825 \
    -49 123463814;-150390593786113 -51 123463813;-1941144228277 -48 123463812;-25530100063049\
    3 -51 123463792;-27059446614653 -49 123463791;-26828290861615 -51 123463790;-1058003065212\
    55 -51 123463788;-52560603708561 -49 123463786;-193900485809107 -51 123463785;-88758135966\
    873 -51 123463783;41462522624877 -51 123463782;57645574236067 -51 123463781;-5862307261446\
    5 -49 123463780;6317316767569 -51 123463779;15984826549395 -50 123463728;70451043422839 -5\
    1 123463727;-9641654173907 -51 123463726;-6002725471769 -51 123463724;67359646808905 -51 1\
    23463722;53978317606227 -50 123463721;-689893513327 -51 123463719;6109559916371 -51 123463\
    718;1561932799707 -47 123463717;42467627416415 -50 123463716;42674891997033 -51 123463715;\
    -6289092634993 -50 123463713;274607544831767 -51 123463120;5015089684361 -46 123463118;153\
    497417654009 -50 123463056;-6996809959073 -47 123463055;-551416101220049 -51 123463054;425\
    1140211673 -48 123463052;17556719196889 -48 123462960;135521260082461 -51 123462959;-22046\
    4731907017 -51 123462958;174722920593709 -51 123462956;-8924160147645 -49 123462954;-71069\
    85834035 -49 123462953;40033726879461 -50 123462864;76868098132987 -51 123462863;254630301\
    522225 -51 123462862;-176209334117575 -51 123462860;-24157898281787 -50 123462858;27086306\
    495607 -51 123462857;-45399591090455 -51 123462855;39198839410031 -51 123462854;4588209899\
    7503 -50 123462800;-1066866215175527 -51 123462799;49465511697609 -50 123462798;-358653612\
    479091 -51 123462796;-298132975242309 -51 123462794;2933963714395 -47 123462793;2186270282\
    3731 -49 123462791;-122284153150729 -50 123462790;122677552550487 -50 123462789;-183878806\
    03035 -49 123462788;1351011713561 -46 123462766;59003833318933 -51 123462764;4927136339439\
    7 -50 123462761;-97206499277557 -51 123462758;-29352009113559 -51 123462756;-1360818371980\
    5 -48 123462755;-14540982665625 -49 123462670;139067519353449 -51 123462668;3399418833776\
    5 -50 123462665;20617869617285 -51 123462662;-64191996519907 -51 123462660;-5227899405659 \
    -50 123462659;2232110162947 -48 123462656;241114729301153 -51 123462096;187510375744105 -5\
    1 123462094;1642787706063391 -51 123461840;547258484334855 -50 123461838;154053086737371 -\
    51 123461834;17840879721209 -50 123461833;87763871954791 -51 123461831;21289323633143 -50 \
    123461830;92780368618031 -48 123461776;181402502393927 -50 123461775;659678706681951 -50 1\
    23461774;503370496167369 -51 123461772;883166228218587 -51 123461770;355951273739255 -51 1\
    23461769;1298871398691457 -51 123461767;207245777910409 -49 123461766;138856550604069 -49 \
    123461765;627669145015207 -51 123461764;529599503533749 -51 123461742;-161024553254083 -5\
    0 123461734;77255156720971 -51 123461732;-200215005174185 -51 123461731;16542982697 -48 12\
    3338224;8049568546315 -51 123338223;-14058369175485 -51 123338064;4824636832483 -51 123338\
    063;-8115524378319 -51 123338062;-15776542994239 -51 123338058;767988352967 -47 123338032;\
    -12471652037305 -50 123338031;-8139825683931 -49 123338030;1675830251755 -51 123338028;121\
    49292052657 -50 123338026;-1440122098339 -48 123338025;-505979802475 -51 123337935;1548674\
    4454915 -51 123337930;-2050675307097 -48 123337929;1014472474539 -51 123337903;25311436169\
    635 -51 123337898;-9890212945337 -51 123337897;6525044499773 -51 123337894;11615657432135 \
    -51 123337893;-5883316239105 -51 123337840;8443923348677 -50 123337839;1606644720061 -50 1\
    23337838;11722816908463 -51 123337836;17311619041517 -51 123337834;997233876067 -48 123337\
    833;-2047056677453 -49 123337830;-11159584007449 -49 123337829;-9567677400393 -50 12333782\
    8;-7026218222987 -49 123337827;-4277601932297 -50 123337807;-1619624496811 -47 123337802;1\
    4589310377337 -51 123337801;8435879948407 -51 123337798;968242455009 -47 123337797;-128130\
    38827707 -50 123337795;8791519215289 -51 123337794;5406554848911 -49 123337744;84685137674\
    99 -50 123337743;6282074451307 -49 123337742;-11142347257137 -51 123337740;18983852124891 \
    -51 123337738;6233773017201 -50 123337737;-14331355987935 -51 123337734;-2972217024961 -5\
    1 123337733;-21794935193235 -51 123337732;-48422520822353 -51 123337731;991676928953 -48 1\
    23337730;830407045207 -49 123337729;-8166252771949 -51 123337728;-5468232751871 -51 123336\
    208;144127435587 -48 123336176;-6662594773073 -51 123336175;15495996543789 -50 123336144;2\
    8034204242617 -51 123336143;41422833156189 -50 123336142;-296014459779 -47 123336080;-2627\
    859982811 -50 123336079;78799850198767 -51 123336078;4402666274331 -48 123336076"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 1896).take 511) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.rows).drop 360).take 511 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 360 511 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 1590).take 141) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.rows).drop 54).take 141 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 54
    141 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 652
    (certificateNumeral% "512513143096224091818271570464345021743444231323656178958998275961445\
    4459007206354159314322915651909244037104415289305180201135073172267673084676790589455755\
    1869847797458811641345831710787033887476902533045788571639416964324621686823019836425706\
    93713630767786")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 1896).take 511)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 1590).take 141) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004
end
end
