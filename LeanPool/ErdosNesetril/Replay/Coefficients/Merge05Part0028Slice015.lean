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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge05Part0019Slice014
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0114
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0053
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge04Part0057

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge05Part0023Slice001 -/
section
/- ENReplay.Coefficients.Merge05Part0023Slice001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 512).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 2560).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 3072).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 3584).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 4096).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 4608).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 5120).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 5632).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 6144).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 6656).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 7168).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice015



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-7122128882869024009340601 -94 681267\
    4;16181127686025 -50 6806796;-3727791881971 -50 6806764;47371646546245 -52 6806763;9018408\
    92051 -50 6806664;-158534069871 -46 6806663;56307643139831 -52 6806661;-5450365491159 -50 \
    6806600;-967007096975 -50 6806599;985303908069 -51 6806596;9084838712953 -50 6806594;11915\
    472219889 -51 6806540;-8829299576845 -51 6806539;-211565239423 -51 6806532;-7393335077667 \
    -51 6806530;32443474673259 -51 6806529;176605771072287 -52 6803724;73890629764415 -51 6803\
    692;4100126673005 -48 6803691;-58219834800153 -49 6803592;-106775191317505 -51 6803591;398\
    15785163577 -49 6803589;39703361285387 -51 6803528;10230325135515 -51 6803527;-75412344816\
    09 -48 6803524;25506950811085 -52 6803522;16181127686025 -50 6741260;-3727791881971 -50 67\
    41228;47371646546245 -52 6741227;901840892051 -50 6741128;-158534069871 -46 6741127;563076\
    43139831 -52 6741125;-5450365491159 -50 6741064;-967007096975 -50 6741063;985303908069 -5\
    1 6741060;9084838712953 -50 6741058;11915472219889 -51 6741004;-8829299576845 -51 6741003;\
    -211565239423 -51 6740996;-7393335077667 -51 6740994;32443474673259 -51 6740993;1766057710\
    72287 -52 6735212;73890629764415 -51 6735084;4100126673005 -48 6735080;-58219834800153 -4\
    9 6734987;-106775191317505 -51 6734983;39815785163577 -49 6734981;39703361285387 -51 67348\
    59;10230325135515 -51 6734855;-7541234481609 -48 6734852;25506950811085 -52 6734848;711259\
    9916323 -50 4193643;14587772170939 -51 4193387;65053159908493 -51 4193385;58726238796447 -\
    52 4193384;11573056881865 -51 4193320;-44033851039 -46 4193319;34468195243225 -52 4193318;\
    7112599916323 -50 4192619;14587772170939 -51 4192363;65053159908493 -51 4192361;5872623879\
    6447 -52 4192360;11573056881865 -51 4192296;-44033851039 -46 4192295;34468195243225 -52 41\
    92294;93664064948922500107 -75 4062571;-1304814591656145436481 -77 4062475;110665916427501\
    696205 -74 4062411;474884298594311722433 -75 4062315;-2458802205748766830013 -77 4062313;-\
    202696160721348981813 -77 4062312;683898013705493283503 -77 4062310;93664064948922500107 -\
    75 4061547;-1304814591656145436481 -77 4061451;110665916427501696205 -74 4061387;474884298\
    594311722433 -75 4061291;-2458802205748766830013 -77 4061289;-202696160721348981813 -77 40\
    61288;683898013705493283503 -77 4061286;286399880749100787288849296493 -103 4058475;-26524\
    8109818968499018598463327 -101 4058219;14542835544005399491438686796003 141976867225561692\
    967630759002112 4058217;93630063757011888506815244177 -103 4058216;42589335047563081362916\
    2319455 -103 4058155;-130220899463864890621639637357 -100 4058152;136671785214981890844578\
    641009 -102 4058150;286399880749100787288849296493 -103 4057451;-2652481098189684990185984\
    63327 -101 4057195;14542835544005399491438686796003 141976867225561692967630759002112 4057\
    193;93630063757011888506815244177 -103 4057192;425893350475630813629162319455 -103 4057131\
    \x3b-130220899463864890621639637357 -100 4057128;136671785214981890844578641009 -102 40571\
    26;566355256732424609565 -77 3995915;-23040093545074931513 -74 3995913;2603823814400525406\
    73 -76 3995755;474184143278624993935 -76 3995753;-165408504695046918479 -77 3995748;-62104\
    577390314925283 -76 3995691;-410720968973188876721 -75 3995688;531614318221337227451 -77 3\
    995683;6242812245681826519 -75 3995682;36250617542639516753 -76 3995681;7112599916323 -49 \
    3145067;14587772170939 -51 3144971;65053159908493 -50 3144872;11573056881865 -51 3144870;1\
    4587772170939 -51 3144811;58726238796447 -51 3144808;11573056881865 -51 3144744;-440338510\
    39 -45 3144743;34468195243225 -51 3144742;7112599916323 -49 3144043;14587772170939 -51 314\
    3947;191399154893752256126912153239 -104 3143945;191399154893752256126912153239 -103 31438\
    80;191399154893752256126912153239 -104 3143879;131933786172756872077773296023 -101 3143848\
    \x3b-1522803523648118068296101481 -101 3143846;17461811100968331961491621587 -101 3143845;\
    14587772170939 -51 3143787;-21958006818298513634147609833 -103 3143785;58726238796447 -51 \
    3143784;-21958006818298513634147609833 -103 3143782;-4276947145424940938919137287 -100 314\
    3781;65715080882053032972285536909 -104 3143780;30162407842406254712710845207 -103 3143720\
    \x3b-34649900266677926634310511849 -103 3143719;34468195243225 -51 3143718;-42769471454249\
    40938919137287 -100 3143717;65715080882053032972285536909 -103 3143715;6571508088205303297\
    2285536909 -104 3143714;93664064948922500107 -75 3140971;2497453991319331917889 -77 314087\
    5;201763429714415125931 -76 3140843;-1062303532601037734757 -77 3140779;-24588022057487668\
    30013 -77 3140776;-26775735242453732255 -75 3140715;119863449284960125661 -76 3140713;-669\
    636699855140884793 -77 3140712;-368107506742200568785 -77 3140711;-548191786590418555469 -\
    77 3140709;-45382387440258088707 -77 3140708;274992088776505295795 -77 3140707;11066591642\
    7501696205 -74 3140651;3598051357107718663 -70 3140648;637192071192161422115 -77 3140647;-\
    305716585625271738137 -77 3140645;-433606957121696776553 -77 3140643;21073580549676156475 \
    -75 3140619;-126920577828615007241 -75 3140611;1277401203656165693379 -77 3140609;93664064\
    948922500107 -75 3139947;474884298594311722433 -75 3139851;-370669552932526771419 -75 3139\
    755;-2458802205748766830013 -77 3139752;177863620073961649195 -77 3139691;-202696160721348\
    981813 -77 3139688;110665916427501696205 -74 3139627;683898013705493283503 -77 3139624;711\
    2599916323 -50 3128683;65053159908493 -51 3128489;14587772170939 -51 3128427;5872623879644\
    7 -52 3128424;11573056881865 -51 3128361;-44033851039 -46 3128359;34468195243225 -52 31283\
    58;7112599916323 -50 3127659;65053159908493 -51 3127465;14587772170939 -51 3127403;5872623\
    8796447 -52 3127400;11573056881865 -51 3127337;-44033851039 -46 3127335;34468195243225 -5\
    2 3127334;93664064948922500107 -75 3013995;-1304814591656145436481 -77 3013899;11066591642\
    7501696205 -74 3013835;474884298594311722433 -75 3013739;-2458802205748766830013 -77 30137\
    37;-202696160721348981813 -77 3013736;683898013705493283503 -77 3013734;936640649489225001\
    07 -75 3012971;-43973055056518284763 -72 3012875;-1706197209582575148516174731 -102 301287\
    3;110665916427501696205 -74 3012811;9893730495581711839622665333 -102 3012808;-34851066375\
    901636536951769149 -103 3012776;11753044252038815906108139011 -103 3012774;653509156258246\
    1672732688947 -100 3012773;250401426252005536683 -74 3012715;-308902176056310517719337018\
    7 -101 3012713;-202696160721348981813 -77 3012712;83566378329167097861597490511 -102 30127\
    10;-4884014973570145401999347847 -102 3012709;-7122128882869024009340601 -94 3012708;54255\
    761882103131049 -76 3012683;914155075821632851401716967 -101 3012680;968828597987616538122\
    1725415 -101 3012678;-4780988740945981664727620809 -99 3012677;296913172801881497860990897\
    31 -103 3012675;-286727140045960758185 -77 3012674;65653500106370204601766276635 -102 3012\
    648;-16080183334890999783188226033 -102 3012645;-14231867692243137975666361 -94 3012643;-6\
    532767585995530303136825021 -103 3012642;597916796942085028157 -77 3011851;201763429714415\
    125931 -76 3011787;420374679129069350919 -77 3011755;-284966561043776578215 -77 3011691;11\
    9863449284960125661 -76 3011689;-116735134783447975745 -75 3011688;-368107506742200568785 \
    -77 3011686;-548191786590418555469 -77 3011685;-45382387440258088707 -77 3011684;274992088\
    776505295795 -77 3011683;-223347439995705294639 -77 3011656;637192071192161422115 -77 3011\
    654;-305716585625271738137 -77 3011653;-433606957121696776553 -77 3011651;2107358054967615\
    6475 -75 3011595;-126920577828615007241 -75 3011587;1277401203656165693379 -77 3011586;286\
    399880749100787288849296493 -102 3009899;-265248109818968499018598463327 -101 3009803;4258\
    93350475630813629162319455 -103 3009739;-112481010782524127625991741787 -100 3009707;17808\
    65594440387484679920194411 8873554201597605810476922437632 3009704;-9783785742836661232673\
    48797455 -103 3009702;-40286088253920243766614979753 -101 3009643;295910788482299613999325\
    240715 70988433612780846483815379501056 3009641;93630063757011888506815244177 -102 3009640\
    \x3b-63388621427253001705768301401 -103 3009638;425893350475630813629162319455 -103 300957\
    9;-130220899463864890621639637357 -100 3009576;136671785214981890844578641009 -101 3009574\
    \x3b286399880749100787288849296493 -102 3008875;-265248109818968499018598463327 -101 30087\
    79;425893350475630813629162319455 -103 3008715;-112481010782524127625991741787 -100 300868\
    3;1780865594440387484679920194411 8873554201597605810476922437632 3008680;-978378574283666\
    123267348797455 -103 3008678;-40286088253920243766614979753 -101 3008619;29591078848229961\
    3999325240715 70988433612780846483815379501056 3008617;93630063757011888506815244177 -102 \
    3008616;-63388621427253001705768301401 -103 3008614;425893350475630813629162319455 -103 30\
    08555;-130220899463864890621639637357 -100 3008552;136671785214981890844578641009 -101 300\
    8550;93664064948922500107 -75 2997611;-370669552932526771419 -75 2997547;17786362007396164\
    9195 -77 2997515;110665916427501696205 -74 2997451;474884298594311722433 -75 2997355;-2458\
    802205748766830013 -77 2997353;-202696160721348981813 -77 2997352;683898013705493283503 -7\
    7 2997350;93664064948922500107 -75 2996587;-370669552932526771419 -75 2996523;177863620073\
    961649195 -77 2996491;110665916427501696205 -74 2996427;474884298594311722433 -75 2996331;\
    -2458802205748766830013 -77 2996329;-202696160721348981813 -77 2996328;6838980137054932835\
    03 -77 2996326;286399880749100787288849296493 -103 2993515;-11248101078252412762599174178\
    7 -100 2993323;1993001995291542894777148044939 -104 2993321;-4028608825392024376661497975\
    3 -101 2993259;295910788482299613999325240715 70988433612780846483815379501056 2993257;936\
    30063757011888506815244177 -103 2993256;425893350475630813629162319455 -103 2993195;-97837\
    8574283666123267348797455 -103 2993193;-63388621427253001705768301401 -103 2993192;1366717\
    85214981890844578641009 -102 2993190;286399880749100787288849296493 -103 2992491;-11248101\
    0782524127625991741787 -100 2992299;1993001995291542894777148044939 -104 2992297;-40286088\
    253920243766614979753 -101 2992235;295910788482299613999325240715 709884336127808464838153\
    79501056 2992233;93630063757011888506815244177 -103 2992232;42589335047563081362916231945\
    5 -103 2992171;-978378574283666123267348797455 -103 2992169;-6338862142725300170576830140\
    1 -103 2992168;136671785214981890844578641009 -102 2992166;815508924120881817167 -77 29473\
    39;193404561877397223379943084605 -104 2947337;201850949399209025467 -77 2947243;-42080716\
    890722235860346724237 -103 2947240;56310063835366446545078690999 -103 2947237;544392164939\
    549418967 -77 2947179;-25089327244278300991739607455 -103 2947177;-41459148314317450386027\
    67683 -102 2947173;150230835212634408357471725965 -104 2947172;-540216982613696356497 -77 \
    2947115;-8923692957586718956608493693 -102 2947112;-26233164755938000968006847799 -103 294\
    7109;-48067103866610746124045463315 -103 2947107;-71517803174390767460655527813 -104 29471\
    06;122959932200679692139 -75 2947105;-1706197209582575148516174731 -102 2619592;-170619720\
    9582575148516174731 -102 2619591;41492149441838506343442594207 -103 2619528;28335136875405\
    196565301349215 -103 2619526;-3195836886333802145207246025 -99 2619525;6535091562582461672\
    732688947 -100 2619524;22895242719619951699511635483 -102 2619494;-16710273543888930047647\
    825567 -103 2619492;53430425173500843627628391759 -102 2619432;381628339465603976635700136\
    21 -101 2619431;-30075091665873753612235317195 -103 2619428;-7122128882869024009340601 -9\
    4 2619427;-7122128882869024009340601 -94 2619426;597916796942085028157 -77 2616587;1214063\
    99084162576437767885373 -103 2616555;-13171023741165416850489217159 -103 2616459;119863449\
    284960125661 -76 2616456;-47523096302571170820436778893 -103 2616455;-83734909078307664412\
    47886647 -103 2616453;56310063835366446545078690999 -102 2616452;-284966561043776578215 -7\
    7 2616427;-116735134783447975745 -75 2616424;-9281035608326010289379547261 -102 2616423;-1\
    5187724272674064149950247215 -101 2616420;274992088776505295795 -77 2616419;-2233474399957\
    05294639 -77 2616360;26851548507934914054726403681 -103 2616359;-2761685687231640597157159\
    1577 -103 2616356;-433606957121696776553 -77 2616355;-10252791335173114972341746079 -103 2\
    616331;5309672065962276154072068797 -102 2616324;-51789891422178001559217319699 -103 26163\
    23;211952823630273872799332575629 -103 2616321;597916796942085028157 -77 2487563;121406399\
    084162576437767885373 -103 2487499;-13171023741165416850489217159 -103 2487435;11986344928\
    4960125661 -76 2487432;-47523096302571170820436778893 -103 2487430;-8373490907830766441247\
    886647 -103 2487429;56310063835366446545078690999 -102 2487428;-284966561043776578215 -77 \
    2487403;-116735134783447975745 -75 2487400;-9281035608326010289379547261 -102 2487398;-151\
    87724272674064149950247215 -101 2487396;274992088776505295795 -77 2487395;-223347439995705\
    294639 -77 2487368;26851548507934914054726403681 -103 2487366;-276168568723164059715715915\
    77 -103 2487364;-433606957121696776553 -77 2487363;-10252791335173114972341746079 -103 248\
    7307;5309672065962276154072068797 -102 2487300;-51789891422178001559217319699 -103 2487299\
    \x3b211952823630273872799332575629 -103 2487298;94326169954406089386475180605 -104 2354411\
    \x3b-41381890911881770367880663175 -103 2354279;-29290299479590012299065299443 -104 235427\
    6;56310063835366446545078690999 -103 2354275;-15909687539578164688035723679 -103 2354187;-\
    7100564105045689933892045209 -103 2354179;126227879980675946520895564173 -104 2354177;1913\
    99154893752256126912153239 -104 1046727;-14552907188824310155010715241 -102 1046694;174618\
    11100968331961491621587 -103 1046693;-21958006818298513634147609833 -103 1046567;-42769471\
    45424940938919137287 -101 1046565;65715080882053032972285536909 -104 1046562;-170619720958\
    2575148516174731 -102 522439;34913643158621851454371971711 -103 522374;-319583688633380214\
    5207246025 -100 522373;6535091562582461672732688947 -101 522372;38162833946560397663570013\
    621 -101 522279;-23392682604881341829941571381 -103 522276;-7122128882869024009340601 -94 \
    522274;94326169954406089386475180605 -104 260295;-41381890911881770367880663175 -103 26019\
    8;-29290299479590012299065299443 -104 260196;56310063835366446545078690999 -103 260195;-15\
    909687539578164688035723679 -103 260135;-7100564105045689933892045209 -103 260131;12622787\
    9980675946520895564173 -104 260130;14978388213107 -51 27091964379791360;193764214990849 -5\
    2 27091964363014144;80001322913779 -51 27091964360916992;-11300340965419 -50 2705678020693\
    1968;-12835127113721 -50 27056780204834816;80195320729669 -52 27056780198543360;1700790281\
    80727 -52 27056780196446208;156818468671975 -51 27056780009799680;-7327618092197 -49 27056\
    780007702528;-8547752140861 -49 27056779995119616;11054686719333 -49 27056779990925312;702\
    15959547415 -51 27056779988828160;3645754584209 -50 27055681175552000;35276788191599 -51 2\
    7055681171357696;84568545964945 -51 27055681169260544;-61869139896463 -51 2705568056947507\
    2;216140295115421 -51 27055680565280768;87384694945183 -51 27055680558989312;-427129159019\
    87 -51 27055680556892160;2320904257629 -46 27055680554795008;87790683221077 -51 2705568055\
    0600704;119393063029987 -51 27055680548503552;269828966686719 -52 27055680546406400;272587\
    41197171 -51 27055680498171904;27808545084825 -51 27055680479297536;49921238042291 -51 270\
    55680477200384;836089435773 -47 27055678411505664;8167492807933 -49 27055678409408512;4946\
    1640031911 -50 27055678403117056;66618329364301 -50 27055678401019904;68820484873321 -51 2\
    7055678398922752;5573092643965 -51 27039188633255936;62943747509 -51 27039188096385024;382\
    458581091 -45 27039188087996416;344881112866427 -52 27039188079607808;-6566813030877 -49 2\
    7039187962167296;243666078062735 -51 27039187953778688;76803405491235 -51 2703918795168153\
    6;9038946635489 -50 27039187949584384;-183559488465959 -51 27039187945390080;2500632892345\
    3 -49 27039187943292928;1955818566607 -48 27039187941195776;35284337335481 -50 27039187827\
    949568;-128823122767737 -51 27039187825852416;-6733494530071 -49 27039187821658112;-231927\
    9928363 -49 27039187811172352;278504615521869 -51 27039187806978048;14095178184815 -50 270\
    39187804880896;175807178846861 -51 27039187802783744;10245414527543 -49 27039119913779200;\
    -29489780866427 -51 27039119645343744;-40686698433985 -51 27039119643246592;6218403523754\
    3 -52 27039119636955136;65091883715637 -51 27039119511126016;68121254614681 -50 2703911950\
    9028864;-237068799992975 -51 27039119506931712;66938595579917 -51 27039119504834560;469490\
    733198897 -51 27039119502737408;402343855633089 -52 27039119500640256;3300244352993 -48 27\
    039119498543104;-62595665970727 -51 27039119376908288;991706970173 -47 27039119368519680;1\
    13472231387599 -50 27039119364325376;20119365297405 -49 27039119360131072;21511849354215 -\
    50 27039119242690560;223625918740621 -51 27039119234301952;69736770380685 -50 270391192322\
    04800;15467547653579 -49 27039119230107648;-2084190813467 -51 27039119225913344;1165932555\
    7303 -52 27039119223816192;-30308201906463 -51 27039119221719040;-24543813700045 -51 27039\
    119108472832;-120139054046715 -51 27039119106375680;-302577833834643 -51 27039119102181376\
    \x3b117254681120167 -51 27039119100084224;134000265594865 -50 27039119095889920;2338801158\
    9019 -49 27039119091695616;110652524861817 -51 27039119087501312;56573689846973 -51 270391\
    19085404160;213711550043975 -52 27039119083307008;140749741371639 -51 27039115549605888"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "82\
    628395405593 -51 27039115079843840;49443844875979 -48 27039115075649536;-31054601618139 -5\
    0 27039115073552384;-178013839515133 -52 27039115065163776;43724703319749 -50 270391149456\
    26112;262098158565673 -51 27039114939334656;-25466804884687 -49 27039114937237504;24338900\
    410957 -49 27039114930946048;170740914913513 -52 27039114928848896;16881088929343 -49 2703\
    9114926751744;3962915896399 -51 27039114813505536;-88701207188641 -51 27039114811408384;-1\
    39125358068897 -51 27039114807214080;-30583615808321 -51 27039114796728320;47376643678899 \
    -49 27039114792534016;118111451245145 -52 27039114788339712;-63153056570813 -50 2703698954\
    2891520;199614591535791 -52 27036989540794368;-178495058462971 -51 27036989406576640;10341\
    812896599 -51 27036989402382336;138810388787795 -51 27036989006020608;86577188062499 -50 2\
    7036989003923456;12527415158243 -49 27036988999729152;27093075679995 -50 27036988997632000\
    \x3b77554431176215 -52 27036988995534848;-37211871372789 -49 27036988989243392;-8461241897\
    657 -51 27036988987146240;-198071890732111 -51 27036988871802880;-310920501259 -50 2703698\
    8869705728;230318293791097 -51 27036988865511424;25100074841899 -50 27036988863414272;-171\
    613741899099 -50 27036988861317120;-278578311820233 -51 27036988859219968;428881871070559 \
    -52 27036988857122816;-30941615691139 -51 27036988855025664;-4880028591145 -48 27036988852\
    928512;23423132399347 -50 27036988850831360;-5986347935765 -51 27036988848734208;314449723\
    77827 -51 27036988802596864;-58939187935333 -51 27036988798402560;92400319969621 -51 27036\
    988785819648;42856802318481 -51 27036988781625344;42927155942949 -51 27036988779528192;-71\
    634953683735 -50 27036987395407872;150729617796555 -52 27036987393310720;-1698378868737 -5\
    1 27036987259092992;-15581038093135 -50 27036987254898688;-14634204767599 -49 270369868585\
    36960;-35291519674131 -50 27036986856439808;85834158026133 -51 27036986852245504;-11102537\
    3070187 -50 27036986850148352;79479206255229 -52 27036986848051200"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 7680).take 379) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows).drop 0).take 379 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 379 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 7680).take 379)
      (EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.take 133) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice015
end
end

/- ENReplay.Coefficients.Merge05Part0023Slice016 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice016



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "1319319817753 -49 27036986841759744;2\
    3839150583065 -48 27036986839662592;-149342116145385 -51 27036986724319232;67132637463563 \
    -50 27036986722222080;61040968281233 -50 27036986718027776;-4548661260399 -47 270369867159\
    30624;-160286728455809 -51 27036986713833472;-253961630189389 -51 27036986711736320;201231\
    324313383 -52 27036986709639168;105401287878891 -50 27036986707542016;531544593200231 -51 \
    27036986705444864;-28241402954875 -51 27036986703347712;4205242502701 -48 2703698670125056\
    0;196590009197991 -49 27036852171046912;3962871327663 -50 27036851902615552;-3817706611459\
    41 -49 27036851902611456;-3854857803649 -51 27036851900514816;7677095147261 -47 2703685190\
    0514304;752688306055 -49 27036851894226944;95676517178187 -49 27036851894222848;1039248634\
    14275 -51 27036851835502592;-3486500727259 -50 27036851833405952;33529601184681 -48 270368\
    51833405440;-11471997153189 -50 27036851829211136;863084887437 -48 27036851827118080;38044\
    08651883 -51 27036851827113984;-145499077301281 -50 27036851825016832;-133406130796715 -4\
    9 27036851701284864;11030160100993 -51 27036851692900352;925136286189 -43 2703685169289625\
    6;209087908607543 -50 27036851690799104;27539556949889 -51 27036851686604800;470086626135 \
    -49 27036851634176512;3180908436279 -48 27036851634176000;966758503057 -51 270368516257914\
    88;-36480559189 -49 27036851625787904;-94517173034669 -50 27036851625787392;-121957237389\
    5 -51 27036851623694336;-2562505617713 -50 27036851623690752;25181611920691 -50 2703685162\
    3690240;1334032757549 -51 27036851619496448;-38899165060037 -50 27036851619495936;40289602\
    770813 -51 27036851617398784;1325179452031 -50 27036851499991040;-3463365162087 -49 270368\
    51499962368;415375049454699 -51 27036851499958272;-1415970690427 -49 27036851497893888;-98\
    6229081577 -51 27036851497865216;-444500037399217 -51 27036851497861120;-447445733569 -50 \
    27036851493699584;5573882031 -42 27036851493670912;21436126527759 -51 27036851493666816;11\
    15603980639 -50 27036851491602432;9612023747 -51 27036851491573760;-57250123579173 -51 270\
    36851491569664;2383715733427 -49 27036851489505280;1704487748069 -51 27036851489476608;935\
    1990537101 -49 27036851489472512;-2593157006407 -51 27036851485282304;-30819541743753 -47 \
    27036851485278208;70006112971837 -50 27036851483181056;94859440213227 -51 2703685148108390\
    4;78244236113297 -51 27036851478986752;3809057814811 -51 27036851365744640;-51440837692662\
    3 -51 27036851365740544;-600870922049 -47 27036851363647488;27724444952189 -49 27036851363\
    643392;1913931661023 -49 27036851359453184;-7341121112251 -51 27036851359449088;1156401841\
    203 -50 27036851357356032;256165925597869 -51 27036851357351936;953465898957 -50 270368513\
    55258880;12671314171715 -50 27036851355254784;3707134811261 -51 27036851351064576;82049487\
    721459 -49 27036851351060480;-24644176171747 -50 27036851348963328;77979636157 -40 2703685\
    1346866176;504884602469 -50 27036851344769024;-2287199031913 -50 27036851342671872;2811531\
    648385 -51 27036851340574720;477965262675 -48 27036847808974848;-23187177420558860554881 -\
    75 27036847808970752;-4056389480289 -50 27036847806906368;61407386697336021020217 -76 2703\
    6847806873600;1594066723095 -50 27036847672688640;-12636403168493372766405 -76 27036847672\
    655872;434589720685023 -51 27036847668461568;-157813413401 -47 27036847339241472;104390204\
    85699 -51 27036847339212800;6364984970773312546637 -77 27036847339208704;-1692942405365 -5\
    1 27036847337144320;-36480559189 -49 27036847337115648;-40428416055592480841517 -77 270368\
    47337111552;-4268436288127 -51 27036847332950016;-2562505617713 -50 27036847332921344;-152\
    67433008641582638929 -77 27036847332917248;-3423818663317 -51 27036847328727040;-111430277\
    13125514042747 -77 27036847328722944;101929837632773 -51 27036847322431488;2490983190569 -\
    51 27036847272132608;5327121200229 -50 27036847272103936;114575773160390179983779 -78 2703\
    6847272099840;15512499028197 -51 27036847270035456;-182417499077918975110431 -78 270368472\
    70002688;281261542029 -49 27036847265841152;-78402496819695013149545 -78 27036847265808384\
    \x3b-21564154319085 -51 27036847263715328;-8542098299938362282029 -76 27036847263711232;-3\
    65760411995 -49 27036847261646848;-307500901801 -46 27036847261618176;43686520608303359877\
    893 -78 27036847261614080;863084887437 -48 27036847255355392;-42870228474755 -50 270368472\
    55322624;752688306055 -49 27036847253258240;387207951141739 -51 27036847253225472;13251794\
    52031 -50 27036847205023744;-4727015534865 -50 27036847204995072;3408088871034596948483 -7\
    6 27036847204990976;-1415970690427 -49 27036847202926592;-986229081577 -51 270368472028979\
    20;-807545588691649 -51 27036847202893824;-447445733569 -50 27036847198732288;5573882031 -\
    42 27036847198703616;47484606211533 -51 27036847198699520;1115603980639 -50 27036847196635\
    136;-985722056149 -49 27036847196606464;-144108440760234401034901 -78 27036847196602368;10\
    868895691257 -51 27036847194537984;-462922580213 -48 27036847194509312;2183710203685661340\
    9583 -77 27036847194505216;-2593157006407 -51 27036847190315008;-163605174115371 -51 27036\
    847190310912;236732836538165 -51 27036847188213760;11030160100993 -51 27036847186149376;25\
    105438318371 -51 27036847186116608;-87179797508165 -51 27036847184019456;3809057814811 -5\
    1 27036847068708864;-600870922049 -47 27036847068680192;216910718223045 -50 27036847068676\
    096;1913931661023 -49 27036847064485888;-43757900239839 -50 27036847064481792;95346589895\
    7 -50 27036847054028800;140467084077165 -51 27036847053996032;1156401841203 -50 2703684705\
    1931648;7133132341013 -50 27036847051898880;3707134811261 -51 27036847049834496;3799964845\
    777 -44 27036847049801728;65056191937699 -50 27036847045607424;-6472682577549 -51 27036845\
    181239297;268418300803647823565 -75 27036845181239296;354373954671503 -51 2703684517494784\
    0;-21564154319085 -51 27036845055410177;-8366646419558567432237 -76 27036845055410176;-540\
    7868389773 -51 27036845047025664;4049023811317 -50 27036845047021632;-157813413401 -47 270\
    36845047021576;8558673981159 -51 27036845047021569;-49116252366910119528049 -78 2703684504\
    7021568;-3952500248343 -51 27036845042831360;7586756372871 -51 27036845042827328;477965262\
    675 -48 27036845042827265;-53831409731287169838319 -76 27036845042827264;1594066723095 -5\
    0 27036845040730624;-2429800151037 -51 27036845040730176;-11532971262997 -51 2703684504073\
    0113;-116367445978420195802729 -78 27036845040730112;2199714789309 -50 27036845038633472;3\
    172920497109 -50 27036845038632968;5327121200229 -50 27036845038632961;2239674432668417752\
    08879 -78 27036845038632960;-4056389480289 -50 27036845036535809;41292789150204565351993 -\
    76 27036845036535808;-447884342557279322475 -78 27036783109734912;-52484635125933910489 -7\
    6 27036783109734408;35550612750875620212717 -78 27036783109734400;104637418544444977803 -7\
    6 27036783107641344;-143303053247673715381 -77 27036783107637249;-578595277562004276935 -7\
    2 27036783107637248;32677870733934212839 -76 27036783105540104;340739330532763976593 -72 2\
    7036783105540096;-125609657946343806201 -77 27036782644170752;256097178104417411913 -78 27\
    036782644167168;7173694717712858601 -75 27036782644166720;-15539642642659357713 -77 270367\
    82644166657;-4787352471056305236159 -77 27036782644166656;-821564059207974711975 -78 27036\
    782639972416;-142968133612227974071 -77 27036782639972353;4638666081721474737741 -78 27036\
    782639972352;81924262485463186115 -75 27036782635782144;67268020068965801529 -75 270367826\
    35778112;24683099560694524969 -75 27036782635778056;7508044340110994851 -74 27036782635778\
    049;2540749334636202826545 -75 27036782635778048;-35330819564715 -51 27036782627389440;247\
    96345220975 -51 27036782623195136;141287204649793 -51 27036782621097984;29927177425497 -5\
    1 27035890031263744;175046861085737 -52 27035890029166592;97744304992539 -51 2703588936017\
    5104;-20822355870167 -50 27035889358077952;-82756109477371 -51 27035889351786496;-25809320\
    5409081 -51 27035889347592192;4393852448419 -50 27035889345495040;268197298096789 -52 2703\
    5889343397888;93948165046073 -51 27035889339203584;362984540205257 -51 27035889337106432;-\
    3574947560415 -50 27035889290969088;-56680078866705 -51 27035889269997568;58378334059965 -\
    50 27035889267900416;-598162140247 -49 27035887883780096;43175176914719 -52 27035887881682\
    944;26963329986875 -50 27035887212691456;-152108414821971 -51 27035887210594304;-408805814\
    8797 -49 27035887204302848;-374947919390621 -51 27035887200108544;-76453655880377 -51 2703\
    5887198011392;17849089184527 -51 27035887195914240;-35111310413035 -50 27035887191719936;4\
    264415557647 -47 27035887189622784;91344517754965 -51 27034790381223936;-11101005845893 -4\
    9 27034790379126784;5719676564163 -51 27034790043582464;29814864784847 -51 270347900414853\
    12;308222726341185 -52 27034790033096704;-17680081410559 -48 27034789848547328;33819119464\
    877 -51 27034789842255872;-107567196018187 -51 27034789840158720;-69760997665519 -50 27034\
    789835964416;-97064330240047 -51 27034789833867264;-13910960279743 -51 27034789831770112;5\
    48279316535951 -52 27034789827575808;138369648665979 -51 27034789825478656;35791640781653 \
    -51 27034789775147008;25557655272821 -51 27034789764661248;35897238625377 -50 270347897583\
    69792;83829552715549 -52 27034789756272640;12409209586805 -52 27034788233740288;2248707515\
    8885 -51 27034788231643136;-18248893678445 -48 27034787896098816;16518807115331 -51 270347\
    87894001664;218927597626837 -52 27034787885613056;-54198118732185 -49 27034787701063680;-8\
    2057764826855 -51 27034787694772224;28497403845025 -48 27034787692675072;-447194643700465 \
    -51 27034787688480768;91943120089471 -51 27034787686383616;46143893157353 -51 270347876842\
    86464;666938017588153 -52 27034787680092160;284264528245051 -52 27034787677995008;40767442\
    1842439 -52 27034515574620160;-27883040549399 -51 27034515570425856;2939504425233 -47 2703\
    4515503316992;24804876145377 -50 27034515501219840;-917803041171 -50 27034515436208128;-45\
    378708180385 -51 27034515434110976;250241465262429 -52 27034515432013824;-275123174934867 \
    -51 27034515239075840;-165540497723799 -50 27034515234881536;114807748715045 -51 270345152\
    32784384;484407012506617 -51 27034515230687232;340742770178277 -51 27034515226492928;-1488\
    1927047489 -49 27034515224395776;413104455693793 -51 27034515167772672;-45637560833061 -5\
    1 27034515165675520;20917579359385 -50 27034515163578368;301136954338555 -51 2703451515728\
    6912;89786785235723 -51 27034515155189760;118997521148295 -51 27034515100663808;-624452953\
    20231 -50 27034515098566656;20737482331123 -50 27034515096469504;-379757583473093 -51 2703\
    4515090178048;-38400403602465 -50 27034515088080896;101073311081921 -52 27034515085983744;\
    -227780074455977 -51 27034514970640384;183755923857725 -51 27034514966446080;1475279612627\
    75 -51 27034514964348928;-17380937857143 -51 27034514962251776;-398889488270781 -51 270345\
    14958057472;-43680341664533 -49 27034514955960320;4369146466935 -46 27034514953863168;1921\
    73065254919 -50 27034514951766016;-109139639427239 -52 27034514949668864;30769088849489 -4\
    9 27034514947571712;-18399332547015 -50 27034514899337216;49329823421575 -51 2703451489724\
    0064;-68694764442303 -51 27034514895142912;203405749635119 -50 27034514888851456;-38779313\
    746769 -51 27034514886754304;-19077330141121 -49 27034514884657152;-46206802073023 -51 270\
    34514880462848;-12315917492731 -52 27034514878365696;-36480559189 -49 27034513427169280;-4\
    1474038154862198140985 -78 27034513427136512;28212860831159 -47 27034513422942208;57115753\
    319595 -49 27034513355833344;2353336195191 -51 27034513353736192;470086626135 -49 27034513\
    288757248;-22360926241700326722855 -76 27034513288724480;-33377246449939 -50 2703451328662\
    7328;6120091067019251105439 -73 27034513284530176;-6111240317003 -51 27034513091624960;127\
    7928234194595434187 -78 27034513091592192;-105534720326219 -49 27034513087397888;-62462140\
    77099 -49 27034513085300736;-3463365162087 -49 27034513083236352;17694854506162708499827 -\
    77 27034513083203584;5573882031 -42 27034513079042048;24161080453213624719 -69 27034513079\
    009280;-261787162404831 -50 27034513076912128;-1219572373895 -51 27034513020321792;-433781\
    21316410825251229 -77 27034513020289024;-317935163922331 -51 27034513018191872;-3703459771\
    401377281705 -74 27034513016094720;1704487748069 -51 27034513009836032;1608860714740170030\
    6663 -76 27034513009803264;-65784157518727 -49 27034513007706112;-180506206287 -47 2703451\
    2953212928;-3411176151990268073369 -75 27034512953180160;145747182455899 -51 2703451295108\
    3008;3962871327663 -50 27034512949018624;-40706494544497555493203 -76 27034512948985856;-6\
    963389430771 -51 27034512942727168;-580428495797510026947 -73 27034512942694400;8630848874\
    37 -48 27034512940630016;-61435312281123 -49 27034512940597248;752688306055 -49 2703451293\
    8532864;403825034686437 -52 27034512938500096;-8279901995235 -51 27034512823189504;1081059\
    492799013336449 -73 27034512823156736;6368844925875 -49 27034512818962432;85258005309913 -\
    51 27034512816865280;3809057814811 -51 27034512814800896;-14539196030844918877183 -75 2703\
    4512814768128;5062569637685 -51 27034512810606592;-790000315506708711941 -75 2703451281057\
    3824;213919277933333 -51 27034512808476672;953465898957 -50 27034512806412288;291514332251\
    1 -44 27034512806379520;13342963783399 -51 27034512804315136;208971779955211 -51 270345128\
    04282368;3707134811261 -51 27034512802217984;-12357412740065 -50 27034512802185216;-199185\
    84737353 -50 27034512800088064;159658120226843 -51 27034507118903296;105153628337472308001\
    1 -74 27034506917576704;-8922503691229 -50 27034506913382400;-65763303142209 -51 270345069\
    11285248;-54127028433396907356087 -77 27034506582032384;-1011556199604155129393 -73 270345\
    06577838080;-8102994945652490991393 -75 27034506575740928;-14647924812387485523359 -77 270\
    34506573643776;1554695518526171477365 -72 27034506565255168;-41975555023479 -51 2703450651\
    4923520;7244851324482031587395 -76 27034506510729216;-4519115487745389580921 -77 270345065\
    08632064;-14134083995918623758951 -77 27034506506534912;-240843648903465 -51 2703450650234\
    0608;1956572122079340496245 -77 27034506498146304;-4838101959043 -49 27034506496049152;-48\
    52434370397739234883 -77 27034506380705792;371893549705461 -51 27034506376511488;-40625525\
    4609279 -51 27034506374414336;2257674764713815230699 -74 27034506372317184;-15488594817999\
    300600715 -77 27034506368122880;702026420443 -50 27034506366025728;6723408075094905701951 \
    -76 27034506363928576;9818965308606115812185 -77 27034506361831424;22775896542715 -50 2703\
    4506357637120;-276664743393309 -50 27034506313596928;13858879925655950227451 -78 270345063\
    07305472;787421651381648961221 -76 27034506296819712;418163568612123 -51 27034506294722560\
    \x3b-1791365690877812736565 -76 27034506290528256;56938101966623 -51 27034506288431104;585\
    4203138805871732003 -76 27034504971419648;7508044340110994851 -74 27034504770097152;747175\
    8875958606851 -76 27034504770093120;-307500901801 -46 27034504770093064;-17847785628310320\
    267 -77 27034504770093057;1595225740648217902568609508955 -103 27034504770093056;-13824070\
    4367999 -51 27034504765898752;111310109451605 -49 27034504763801600;-4268436288127 -51 270\
    34504434548800;-157813413401 -47 27034504434548744;-1146451768215663046805 -78 27034504434\
    548737;2849687628891951226542990608271 -103 27034504434548736;-15539642642659357713 -77 27\
    034504430387200;-317320790345207697353 -77 27034504430354440;15473416291950627633085478120\
    35 -102 27034504430354432;-334386862006742589643 -78 27034504428290048;-142968133612227974\
    071 -77 27034504428261376;-298240542212807981459590599 -90 27034504428257280;-315243258820\
    6398927456906026953 -103 27034504426160128;1005483860386986425460791546495 -101 2703450441\
    7771520;-143303053247673715381 -77 27034504367472640;-1692942405365 -51 27034504367439936;\
    104637418544444977803 -76 27034504367439880;-5059225899542219596497 -75 27034504367439872;\
    24683099560694524969 -75 27034504363278336;5327121200229 -50 27034504363245632;12011155130\
    2644652355 -77 27034504363245576;373310992269558702723 -75 27034504363245569;4201254253745\
    535757779658685841 -105 27034504363245568;373185489096352230831 -78 27034504361181184;1198\
    1945774928993197 -73 27034504361148480;-15900271557377 -51 27034504361148424;-236687335633\
    99121652304311611 -102 27034504361148416;-52484635125933910489 -76 27034504359084032;-4478\
    84342557279322475 -78 27034504359055360;477965262675 -48 27034504359051328;-718407655537 -\
    50 27034504359051272;1250270788895556929973 -77 27034504359051265;380135471217127476500605\
    9921141 -103 27034504359051264;-447884342557279322475 -78 27034504354861056;12721774987357\
    1419687 -76 27034504354856968;1114004007050485780393 -72 27034504354856960;104637418544444\
    977803 -76 27034504350695424;1594066723095 -50 27034504350662720;104696551755041027403 -7\
    7 27034504350662664;1713500901951716313308385896587 -103 27034504350662656;326778707339342\
    12839 -76 27034504348598272;-4056389480289 -50 27034504348565568;32677870733934212839 -76 \
    27034504348565512;12664426648615448608395 -77 27034504348565504;-317320790345207697353 -7\
    7 27034504233254912;7173694717712858601 -75 27034504233226240;-421460059795142657331 -77 2\
    7034504233222208;-163464107101984994321 -77 27034504233222152;122072682702413237249 -76 27\
    034504233222145;-528858279620164076681670028487 -104 27034504233222144;342069620987819 -5\
    0 27034504229027840;-51573142561645 -50 27034504226930688"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "11981945774928993197 -73 2703450\
    4224866304;256097178104417411913 -78 27034504224837632;7173694717712858601 -75 27034504224\
    833600;2825142064919839871153483235069 -103 27034504224833536;-821564059207974711975 -78 2\
    7034504220643328;-254418200113316336759 -76 27034504220639296;431394754609709919305 -77 27\
    034504220639240;-375175685378116900249 -77 27034504220639233;47337329923754903835657983429\
    1 -103 27034504220639232;9139212014959 -49 27034504218542080;207585498639208092105 -77 270\
    34504216477696;67268020068965801529 -75 27034504216449024;7508044340110994851 -74 27034504\
    216444936;-215884465339239489054712487581 -101 27034504216444928;156376766094967765379 -7\
    6 27034504214380544;141078200386228969017 -75 27034504214347840;-1068394969354720215 -75 2\
    7034504214347784;1402193636367156113024227629557 -103 27034504214347776;88062102990093 -5\
    1 27034504210153472;14873127620493 -49 27034497987903488;109286279884011 -51 2703449798370\
    9184;-101095557307107 -50 27034497975320576;-292633921269777 -50 27034497782382592;-194186\
    476828847 -51 27034497778188288;357160566149525 -51 27034497773993984;9113474432723 -50 27\
    034497769799680;5668668385103 -47 27034497767702528;282433638449 -44 27034497719468032;575\
    64992792875 -51 27034497717370880;-84595961716305 -50 27034497706885120;-8752773159583 -5\
    1 27034497700593664;3174643295567 -47 27034497698496512;-38233005858107 -50 27034378269884\
    416;1949338577377 -48 27034378068558336;-63138955911031 -50 27034378068557824;134740039538\
    13 -51 27034378064364032;62322807479167 -51 27034378064363520;-1545016335019 -50 270343780\
    62266880;274024896390247 -51 27034378062266368;-8378501906075 -51 27034378001481728;173198\
    034732087 -50 27034378001448960;6981427504511 -51 27034377995190272;-6005295330335 -51 270\
    34377995158016;-10094456125429 -49 27034377995157504;-8564522519225 -51 27034377993093120;\
    133367819436409 -52 27034377993060352;-125341513270633 -50 27034377800122368;-88395301972\
    1 -50 27034377793831424;1537282561023 -48 27034377793830912;1082531506169 -48 270343777917\
    66528;-127284175428663 -51 27034377791733760;223392497955703 -52 27034377785442304;-619854\
    224357 -51 27034377733046272;1439107283173 -51 27034377733014016;-69730365357461 -50 27034\
    377733013504;-6183031201525 -51 27034377726754816;669959750593 -49 27034377726722560;-3062\
    06030153363 -51 27034377726722048;63068667975 -50 27034377724657664;6064604247687 -51 2703\
    4377724625408;-162984410175861 -51 27034377724624896;1259536647343 -49 27034377718366208;8\
    374710663725 -51 27034377718333952;3013471099727 -51 27034377718333440;1875779593061 -46 2\
    7034377716236288;-227102758853 -48 27034377598828544;-626129982301 -51 27034377598796288;9\
    8391323872069 -50 27034377598795776;-12805024974597 -51 27034377594634240;4554073509257 -5\
    1 27034377594601984;-231956680681685 -51 27034377594601472;-1150566563569 -50 270343775925\
    37088;-160622431079 -49 27034377592504832;-78508853156971 -51 27034377592504320;3394483773\
    669 -49 27034377590439936;-1419415201849 -51 27034377590407680;109459459025297 -51 2703437\
    7590407168;-6911525265037 -51 27034377584148480;-207258910529 -50 27034377584116224;-14266\
    3982798053 -50 27034377584115712"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 8059).take 333) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows).drop 379).take 333 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 379 333 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 651
    (certificateNumeral% "913113973044153860510132502838120079804865349815694104936942684639122\
    5360011421355470358802939889002367305583444247583920645889078887515030404089062340255526\
    6303917215737889404874859896336292434338910054202152523805770450290332341737083709703750\
    143554456658558241706530926159968341448613879533538068579833173")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 8059).take 333)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 133).take 318) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice017



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "1633343279541 -45 27034377582018560;8\
    022885869479 -47 27034377579921408;-8460850664629 -50 27034377577824256;7300069954899 -51 \
    27034377531687424;-203591832147935 -51 27034377531686912;-1660624008665 -51 27034377525395\
    968;28267015874283 -48 27034377525395456;-4514873608977 -51 27034377523298816;-16902194576\
    53 -46 27034377523298304;-752264167651 -49 27034377517007360;-42074936883931 -51 270343775\
    17006848;-35430371165773 -51 27034377514909696;-111223954938097 -51 27034377510715392;4459\
    05472083261 -52 27034377508618240;93947210148783 -51 27034377464578048;-9656967078699 -47 \
    27034377458286592;55104958478737 -50 27034377456189440;-9129807010687 -50 2703437744989798\
    4;-7413996607673 -50 27034377447800832;-9782140540305 -48 27034377443606528;-669443731905\
    7 -47 27034377441509376;84132000773953 -51 27034377439412224;-255502596647 -45 27034376122\
    400768;26899401306256625172567 -76 27034375853965312;13393405726415927904559 -77 270343758\
    45576704;1439107283173 -51 27034375585530368;1065942316997542124161 -76 27034375585529856;\
    6064604247687 -51 27034375577141760;-4490527392526026072821 -74 27034375577141248;83747106\
    63725 -51 27034375570850304;21958763258058213105135 -77 27034375570849792;-70221867372191 \
    -50 27034375568752640;11207680492963 -51 27034375451344896;-626129982301 -51 2703437545131\
    2640;-5355394276558083783383 -76 27034375451312128;-612224315145 -49 27034375447118336;437\
    16982627156943982369 -77 27034375447117824;-2367296852817 -50 27034375445021184;-157045227\
    73812573117849 -78 27034375445020672;-997612662141 -50 27034375442956288;-1419415201849 -5\
    1 27034375442924032;55790360351604392762971 -77 27034375442923520;-1214171946291 -48 27034\
    375436664832;-207258910529 -50 27034375436632576;39331423105637350008801 -78 2703437543663\
    2064;-883953019721 -50 27034375434567680;206690989767427 -51 27034375434534912;13474003953\
    813 -51 27034375432470528;567642681400019 -51 27034375432437760;-1545016335019 -50 2703437\
    5430373376;265844149074687 -51 27034375430340608;7300069954899 -51 27034375384203776;-8243\
    044690699 -50 27034375384203264;-4514873608977 -51 27034375375815168;-165836077447459 -51 \
    27034375375814656;-752264167651 -49 27034375367458816;252506027896021 -51 2703437536742604\
    8;-1660624008665 -51 27034375363264512;20457835303427 -47 27034375363231744;3269604548630\
    3 -50 27034375361134592;46791120435649 -51 27034373974917120;-9881937718374106567715 -76 2\
    7034373773590528;-1374926521358087584375 -75 27034373769396224;26373176347642642510145 -7\
    7 27034373767299072;-8378501906075 -51 27034373706514432;64823153605809 -48 27034373706481\
    664;6981427504511 -51 27034373700222976;-51495365346203543121 -73 27034373700190208;-85645\
    22519225 -51 27034373698125824;-402854551119077 -52 27034373698093056;-61937951998597 -50 \
    27034373505155072;-2034979109469160878461 -76 27034373498863616;1082531506169 -48 27034373\
    496799232;-109417228315543 -48 27034373496766464;492335584768885 -52 27034373490475008;-61\
    9854224357 -51 27034373438078976;10747325690050970104929 -78 27034373438046208;-6183031201\
    525 -51 27034373431787520;-156870953353091340222135 -78 27034373431754752;63068667975 -50 \
    27034373429690368;-6980665320405418578919 -77 27034373429657600;1259536647343 -49 27034373\
    423398912;-86857649360531867026271 -78 27034373423366144;1084391096656730223989 -72 270343\
    73421268992;-227102758853 -48 27034373303861248;444663443764712670273 -74 2703437330382848\
    0;-12805024974597 -51 27034373299666944;47285368776094022329079 -77 27034373299634176;-115\
    0566563569 -50 27034373297569792;-52626092400361733644909 -77 27034373297537024;3394483773\
    669 -49 27034373295472640;86757130440767284681837 -77 27034373295439872;-6911525265037 -5\
    1 27034373289181184;-6366196278212318058349 -77 27034373289148416;28433696672519726764531 \
    -77 27034373287051264;2684335022867968234329 -77 27034373284954112;-55977909957465 -50 270\
    34373282856960;327485381004651 -51 27034373169610752;1583250156928671840251 -78 2703437316\
    3319296;-33852456366347 -49 27034373161222144;-354550582610655 -51 27034373154930688;59978\
    86701378730536645 -76 27034373152833536;13427746019143028243915 -76 27034373148639232;-420\
    0955140719 -47 27034373144444928;4801768035349 -51 27034371827433472;178324345337203825694\
    05 -77 27034371558998016;-36650183189708110424703081775 -102 27034371550609408;24573156972\
    46982250307 -78 27034371290562560;-926359236591949998079823785419 -101 27034371282173952;1\
    250270788895556929973 -77 27034371275882497;1698659093650112564086917336071 -103 270343712\
    75882496;2791218808554707302054112981125 -103 27034371273785344;-4387028126053 -51 2703437\
    1156377600;-10421048466471769079223 -77 27034371156344832;-7002970769837 -51 2703437115215\
    1040;122072682702413237249 -76 27034371152150529;-2255429552031599708074780913521 -104 270\
    34371152150528;-2046051990659 -50 27034371150053888;5510615838605181888737 -78 27034371150\
    053376;4010070006053 -51 27034371147988992;-1688108587215891683830087274139 -103 270343711\
    47956224;-3098303643175 -49 27034371141697536;-1146451768215663046805 -78 2703437114166886\
    4;-375175685378116900249 -77 27034371141664769;1433572905245820168865959367203 -101 270343\
    71141664768;373310992269558702723 -75 27034371139571712;-12263377975523820826811054064891 \
    -105 27034371139567616;-17847785628310320267 -77 27034371137474560;-6806491666647930602185\
    18032747 -103 27034371137470464;-758694986340007687753 -75 27034371135373312;-837850190607\
    5 -51 27034360821580288;1825258452153 -51 27034360821579777;25707855287684362888331 -76 27\
    034360821579776;-8564522519225 -51 27034360813223936;1111142357623 -52 27034360813191169;1\
    024444654111390968449 -74 27034360813191168;-1233921247261 -51 27034360553177088;-21962819\
    90025 -49 27034360553144832;28869962284451402499721 -78 27034360553144320;-577497437239 -4\
    8 27034360548950528;-4725904124844821338459 -74 27034360548950016;7570762641913 -50 270343\
    60544788480;-965952375525 -51 27034360544756224;-595566097247 -50 27034360544755713;-11037\
    1455124276906535895 -78 27034360544755712;2695482281733 -51 27034360536399872;-75139114320\
    3213379187 -77 27034360536367104;2570206055229 -51 27034360418959360;8034122067051 -51 270\
    34360418927104;2680218250825 -51 27034360418926600;-9110275664469256376599 -77 27034360418\
    926592;1807074125055 -49 27034360414765056;9592220098629 -51 27034360414732800;2750506743\
    7 -44 27034360414732296;-38955524168265142924037 -77 27034360414732288;9567865088623 -51 2\
    7034360410570752;-1419415201849 -51 27034360410538496;-27548836279123 -52 2703436041053799\
    2;9849087205193 -51 27034360410537985;-10189303628874001543465 -76 27034360410537984;50671\
    71486605 -51 27034360404247040;-26710744161467 -52 27034360404246529;-99969943007574451228\
    95 -76 27034360404246528;-43678976919 -51 27034360402182144;20409835169116965152645 -77 27\
    034360402149376;72328815892611 -49 27034360397955072;1409402838267 -48 27034360343461888;1\
    96835230123 -48 27034360343429632;-6093845029520232448397 -77 27034360343429120;-123819368\
    51245 -51 27034360335073280;-1441994361949254678115 -75 27034360335040512;-919383542121 -4\
    9 27034360330878976;-11284159213908202970259 -77 27034360330846208;3409799678673 -48 27034\
    360328749056;-6005295330335 -51 27034360284741632;7637791858971 -51 27034360284709376;-912\
    099026627 -48 27034360284708872;-1342915033261 -46 27034360284708864;-9137252448535 -50 27\
    034360280547328;546099689 -49 27034360280515072;-1359780266259 -49 27034360280514568;-2835\
    7096746682902046567 -78 27034360280514560;-501112804375 -49 27034360278417409;112608748205\
    425 -51 27034360278417408;1949338577377 -48 27034360276353024;3184104138513 -51 2703436027\
    6320264;-8201082517817 -52 27034360276320257;2114948617748415492309 -75 27034360276320256;\
    -160622431079 -49 27034360270061568;447742713545 -49 27034360270029312;2176191499497 -49 2\
    7034360270028808;-690825279181 -50 27034360270028801;13136407633789261487549 -77 270343602\
    70028800;6587531382927 -50 27034360267964416;-424466441385608244047 -72 27034360267931648;\
    -883953019721 -50 27034360263770112;-147482968896115 -51 27034360263737344;13634864897013 \
    -51 27034360261672960;8030421261612349642539 -76 27034360261640192;-1545016335019 -50 2703\
    4360259575808;92359538781771 -49 27034360259543040;-164091088615 -49 27034356258177536;-61\
    9854224357 -51 27034356258177088;4170651311306802304407 -75 27034356258177024;-61852156002\
    81 -51 27034356253983232;-8378501906075 -51 27034356253982784;1825258452153 -51 2703435625\
    3982721;13253731626730822130257 -74 27034356253982720;63068667975 -50 27034356249792512;-5\
    95566097247 -50 27034356249788417;-19966187656810252803677 -77 27034356249788416;-85645225\
    19225 -51 27034356241403904;1111142357623 -52 27034356241399809;-4683521368616555500927 -7\
    4 27034356241399808;9567865088623 -51 27034356115603456;1259536647343 -49 2703435611557478\
    4;-725256775595 -48 27034356115570752;-27548836279123 -52 27034356115570696;1336973583712\
    9 -51 27034356115570689;15433508509071901112745 -77 27034356115570688;5481689307663 -51 27\
    034356109279296;-26710744161467 -52 27034356109279233;9566354914287946795 -70 270343561092\
    79232;1082531506169 -48 27034356107186176;2570206055229 -51 27034356107182144;268021825082\
    5 -51 27034356107182081;-91994374244573355765519 -77 27034356107182080;21507234257817 -50 \
    27034356102987776;546099689 -49 27034355985547776;7637791858971 -51 27034355985547328;-318\
    3978319513 -49 27034355985547272;73675012760176188177113 -78 27034355985547264;-5011128043\
    75 -49 27034355983450113;158461868836943 -51 27034355983450112;3184104138513 -51 270343559\
    72964360;-8201082517817 -52 27034355972964353;22957898346254721440621 -76 2703435597296435\
    2;447742713545 -49 27034355968770112;2176191499497 -49 27034355968770056;-690825279181 -5\
    0 27034355968770049;-1412916855192703861891 -73 27034355968770048;11232047657916070834497 \
    -77 27034355964575744;-84638481910937 -52 27034309344886784;452382573316697 -52 2703430934\
    2789632;6144175806225 -48 27034309275680768;14137939980773 -50 27034309273583616;-19627778\
    828523 -51 27034308812210176;84112892170615 -51 27034308805918720;8965197736477 -51 270343\
    08803821568;264563748068725 -52 27034308791238656;340753377177757 -52 27034308789141504;41\
    900036730373 -49 27034308738809856;-30220005939329 -50 27034308736712704;141016341061149 -\
    52 27034308728324096;49354767086899 -50 27034308722032640;43046494154661 -50 2703430871993\
    5488;-1757639155803 -49 27034292236353536;-61668744013296960834251 -78 27034292236320768;4\
    65191328446989 -51 27034292232126464;186237429929157 -51 27034292165017600;10763558433781\
    5 -52 27034292162920448;-9567870888813 -51 27034292097941504;-22916525264567915677557 -77 \
    27034292097908736;-26796346653681 -50 27034292095811584;22908636823461 -51 270342920937144\
    32;671574718201 -47 27034291632373760;-18427297100829777423445 -78 27034291632340992;12772\
    6929786325 -50 27034291628146688;-19938469477305 -51 27034291626049536;3975152751237 -51 2\
    7034291623985152;-3497437143638928892131 -77 27034291623952384;-83559687235 -48 2703429161\
    1402240;-2720213472331812396179 -77 27034291611369472;724563121203819 -52 2703429160927232\
    0;-20003174819977 -51 27034291561070592;3091448938748353275911 -78 27034291561037824;17101\
    9010040301 -50 27034291558940672;3753846986969 -49 27034291556876288;489873815120477166580\
    7 -77 27034291556843520;-298941187959 -51 27034291548487680;186163400836144141489 -72 2703\
    4291548454912;1434936538757 -50 27034291542196224;27574792748795726363727 -77 270342915421\
    63456;2695482281733 -51 27034291540099072;1151938913506658384269 -77 27034291540066304;-29\
    672534725507 -50 27034283512168448;84270921389235 -51 27034283503779840;-17691561063297 -5\
    0 27034283034017792;231497475491799 -52 27034283019337728;-182480675072051 -49 27034282975\
    297536;962381381811 -49 27034282969006080;14702777793671 -47 27034282966908928;25309332537\
    81911 -52 27034282958520320;-46540629413419 -50 27034282952228864;228546422237617 -51 2703\
    4282950131712;-38502194942319 -51 27034240361168896;54141963729377 -50 27034240348585984;-\
    2945926434137 -51 27034240346488832;-29089554966619 -51 27034240279379968;166392530309891 \
    -52 27034240277282816;2920670806249 -49 27034240019333120;-15172966598923 -51 270342400109\
    44512;-6905818147195 -48 27034240008847360;-110869386203885 -52 27034240002555904;12204718\
    3877203 -52 27034240000458752;456954983200079 -51 27034223311323136;-9842449935245 -48 270\
    34223305031680;-307010518293035 -51 27034223181299712;153174979736957 -51 2703422317081395\
    2;-88959082905189 -51 27034223168716800;31147113798797 -50 27034223166619648;2910129285162\
    01 -51 27034223103705088;-3525876010309 -49 27034223099510784;38000666728065 -52 270342230\
    97413632;17994166287711 -49 27034222841561088;940522450961 -45 27034222839463936;-81931295\
    44603 -47 27034222835269632;28374630349341 -48 27034222831075328;43306214167813 -49 270342\
    22828978176;27202060960657 -48 27034222822686720;-99551223042373 -51 27034222820589568;-20\
    665264810641 -51 27034215061127168;-3872497359623 -50 27034214658478080;552505774251195004\
    0555 -76 27034214658473984;-4166903371981 -48 27034214654280192;-172741199727002412020771 \
    -78 27034214654279680;-153789275427 -48 27034214652183040;-26047694571513824912683 -77 270\
    34214652182528;354689510058873 -50 27034214647988224;67418006357725 -49 27034214645891072;\
    -129320622524603 -51 27034214591365120;355343272617785 -51 27034214578782208;4801744351413\
    3 -52 27034214576685056;-2383567615583 -50 27034214524256768;6952717511385482444519 -76 27\
    034214524256256;15482224948195 -51 27034214511677440;28726173168263 -51 27034214511673856;\
    -22206401961160609377403 -77 27034214511673344;80216870869801 -50 27034214509576192;-15152\
    23754829 -48 27034214507479552;-4997851517971682999405 -76 27034214507479040;898397524944\
    1 -51 27034214255824896;-2214681076809201792859 -75 27034214255820800;-59846397661543 -51 \
    27034214249533440;20263225492219 -51 27034214249529856;45125363436547357181605 -78 2703421\
    4249529344;301386930723051 -51 27034214243237888;29635049063589 -50 27034214241140736;8102\
    358590615 -51 27034214239047680;-12867919134499 -51 27034214239044096;-3942335050990647102\
    07 -76 27034214239043584;22431916255911 -51 27034214232752640;3896017653132431436307 -76 2\
    7034214232752128;104385850733689 -52 27034214230654976;86958811925121 -50 2703421056063897\
    6;-15633809851049 -50 27034210558541824;51815737803139 -51 27034210296397824;-165394300734\
    789 -51 27034210290106368;4435616897319 -44 27034210283814912;130745702864557 -51 27034210\
    281717760;-19178950797771 -48 27034210222997504;83501669820283 -50 27034210214608896;31302\
    5338195677 -51 27034210212511744;-50280575309351 -50 27034209954562048;13121746668341 -51 \
    27034209946173440;48430031989861 -48 27034209944076288;2753369998433 -48 27034209935687680\
    \x3b46719084028147 -50 27030391858659328;206044533340545 -51 27030391856562176;16738388281\
    6297 -51 27030391850270720;14273144160717 -48 27030391848173568;-11886583554409 -47 270303\
    91728635904;75100749999831 -51 27030391713955840;59363475892413 -52 27030391711858688;2307\
    8588793753 -48 27030391709761536;-7871421859464123838861 -75 27030323413909504;53730015332\
    29381180157 -77 27030323411812352;345286989026670457555 -76 27030323407618048;936298387813\
    4924553551 -77 27030323405520896;2589766218523818124355 -75 27030323139182592;775919910258\
    8582732427 -76 27030323137085440;-136759049485535 -52 27030323130793984;19790593636315 -5\
    2 27030323128696832;-4018488298716360567385 -75 27030323009159168;1108528995119259275085 -\
    76 27030323002867712;37150988918313 -51 27030322994479104;42867838101499 -52 2703032299238\
    1952;155096829285567 -52 27030322990284800;36582586549314304539941953849 -99 2703031932026\
    8800;54756605254079586412209785505 -100 27030319318171648;-13493309716752116916888725929 -\
    97 27030318850506752;113087444184641371542802886755 -99 27030318848409600;-772490652487343\
    122425991403 -98 27030318844215296;6864704831198488754584606277 -98 27030318842118144;-154\
    77161718996163319021 -77 27030318835826688;11320952069138519161061 -77 27030318833729536;5\
    463285047263213969007 -77 27030318714191872;14617172516549780364207 -77 27030318699511808;\
    58901272848765 -52 27030318695317504;-22337031326263368356823866015 -99 27030316696731648;\
    848804297474023812521340116837 -103 27030316688343040;174264465527511632208653999567 -102 \
    27030316686245888;-34704880317923 -51 27025994288201728;5666922725423 -51 2702599428610457\
    6;241801596036163 -51 27025993950560256;47668165804797 -51 27025993948463104;-186605832200\
    513 -52 27025993940074496;-560227957609801 -51 27025993818439680;222375577702995 -51 27025\
    993816342528;-58757922110703 -51 27025993814245376;-115928657787427 -49 27025993812148224;\
    1405516675901 -46 27025993810051072;209537277807051 -51 27025993805856768;268757743571317 \
    -52 27025993803759616;-74957358248357 -50 27025993801662464;-13208756667265 -49 2702599374\
    9233664;-73180305859413 -50 27025993747136512;-418775844013795 -50 27025993742942208;-5057\
    5479263793 -50 27025993740845056;65992625445531 -50 27025993738747904;59222788877777 -48 2\
    7025993734553600;63564377802803 -50 27025993732456448;17726614084211 -51 27025993682124800\
    \x3b46656612876385 -51 27025993671639040;156788594284603 -51 27025993667444736;72007451097\
    645 -51 27025993665347584;9594122515737 -52 27025993663250432;70850277000393 -52 270259921\
    40718080;-643969027279 -46 27025992138620928"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "13136284862611170009765 -76 27025991803076608\
    \x3b330049510566938657357 -76 27025991800979456;19598229574419665957487 -76 27025991792590\
    848;-27013252872297105213351 -77 27025991670956032;-1268358715403041961307 -77 27025991668\
    858880;-19770985873759110402429 -76 27025991666761728;-60701890453239799620417 -77 2702599\
    1664664576;-1148779580840356855637 -76 27025991662567424;-19563589541433594054911 -77 2702\
    5991658373120;-1412825691754551155681 -77 27025991656275968;15905562884130788623745 -77 27\
    025991654178816;-40017193957727 -50 27025991601750016;-579657010827377825919 -76 270259915\
    99652864;-13209941217726690354165 -76 27025991595458560;-6401355785125 -51 270259915933614\
    08;24768168224950631827751 -77 27025991591264256;12241831915889137348987 -76 2702599158706\
    9952;196230110199107 -52 27025991584972800;-21714679571554930771233 -77 27025925568724992;\
    28428882687155476707817 -77 27025925566627840;96258747818215940187 -74 27025925499523072;9\
    519059867508566329607 -77 27025925499518976;63102414755949739513 -77 27025925497425920;863\
    5629490031096066221 -75 27025925497421824;-46516724141762515922731 -77 27025925367398400;-\
    5127462986549501025691 -76 27025925365301248;7212434331726595565 -76 27025925363208192;-27\
    07088116243096981559 -74 27025925363204096;9385864464650915644839 -77 27025925361106944;19\
    424761828629214426429 -77 27025925359009792;-173631554961682643113 -76 27025925231087616;1\
    748443983050388699383 -76 27025925231083520;80423909293888359717 -76 27025925228990464;-38\
    46402301700703092109 -76 27025925228986368;322391560255616170821 -77 27025925224796160;-20\
    25044135283502553479 -76 27025925224792064;118132313089255 -51 27025925220597760;409217996\
    813550994463 -76 27025925098995712;-27514333959671639747749 -77 27025925098962944;-6740892\
    21714720441893 -76 27025925096898560;9370179301558770478219 -76 27025925096865792;11884475\
    14891113314755 -77 27025925094801408;3369680512514521194487 -77 27025925094768640;-5329118\
    20912481957753 -76 27025925092704256;-25094056464694587973457 -77 27025925092671488;657320\
    235988892770197 -77 27025925090607104;358942336951670170929 -71 27025925090574336;-5154726\
    3901273 -50 27025925086380032;-299792113229829 -52 27025925084282880;74059337235771 -51 27\
    025925082185728;1341038256024187921325 -77 27025925029789696;-360301248237102607475 -77 27\
    025925029761024;8452397943547040532339 -76 27025925029756928;-982110028740113286015 -77 27\
    025925027692544;19687273603384581273 -75 27025925027663872;-18174331849785534689163 -77 27\
    025925027659776;-712240088225050278733 -77 27025925023498240;-155454139491841469599 -77 27\
    025925023469568;-45201595454726041838493 -77 27025925023465472;-63391038976103 -51 2702592\
    5019271168;150453052938815 -50 27025925015076864;140483045076903 -52 27025925012979712;461\
    164544351415968831 -77 27025924962652160;929555387783857286675 -75 27025924962648064;10192\
    416655302816857 -76 27025924960555008;-3530647014034304231537 -77 27025924960550912;-40826\
    659417270645713 -74 27025924956360704;13378593434504607121561 -76 27025924956356608;-35978\
    529076543 -51 27025924952162304;-9541348588133 -47 27025924947968000;-18796695634341 -48 2\
    7025924945870848;-179178959373335 -52 27025924943773696;-36480559189 -49 27025923421274112\
    \x3b2638862714943576532471 -78 27025923421241344;39569880042192554272167 -77 2702592341914\
    4192;470086626135 -49 27025923352068096;5945891494599979563607881425165 -103 2702592335203\
    5328;6290960870851552636683831356007 -103 27025923349938176;-6111240317003 -51 27025923219\
    947520;-257115223446088657963767490427 -101 27025923219914752;2020494799238716410540155736\
    97 -101 27025923217817600;-3463365162087 -49 27025923215753216;-13159777535102946624505409\
    35051 -103 27025923215720448"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 8392).take 319) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows).drop 200).take 319 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 200 319 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 664
    (certificateNumeral% "970183467665770983785049571608283471648304502895425612315199440935274\
    8361416720108865445629153424088840031708793622084826187584202360065496707069030714695752\
    1317846902440251054861204473799579317571407816588086931619760081502906309690129495292188\
    282241808565115356369544974995820656027392338429547261020217877")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 8392).take 319)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 451).take 345) = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "5573882031 -42 27025923213656064;2897\
    0780870235797152663785725 -100 27025923213623296;122310939157032852130198532211 -99 270259\
    23211526144;-1219572373895 -51 27025923083632640;-290191645459339847950098799847 -99 27025\
    923083599872;-864614457365841181498706398139 -103 27025923081502720;1704487748069 -51 2702\
    5923077341184;-1367067977903064230671253836589 -102 27025923077308416;64519638183338126190\
    71 -75 27025923073114112;131390588347773862943 -76 27025922951512064;543419669351630740214\
    552332301 -100 27025922951479296;-674089221714720441893 -76 27025922949414912;494233963458\
    919191535848915279 -101 27025922949382144;1444069057753401899459 -77 27025922947317760;218\
    918812443828813748275357049 -100 27025922947284992;-363040172259515987833 -76 270259229452\
    20608;-141005539671820278767970040539 -99 27025922945187840;657320235988892770197 -77 2702\
    5922943123456;3895120644913712168439647165 -95 27025922943090688;953465898957 -50 27025922\
    938929152;-22127936756660592404937 -76 27025922938896384;3707134811261 -51 270259229368320\
    00;-7600428391910084971069 -76 27025922936799232;16135117382280784810139 -77 2702592293470\
    2080;1147221192842264273837 -77 27025922882306048;-591499852612089892670356278751 -104 270\
    25922882273280;-450222442784841876351 -77 27025922880208896;-26547329933069026734784612619\
    65 -103 27025922880176128;-1179545242513698732877 -77 27025922876014592;225235009912464497\
    0592052464419 -104 27025922875981824;863084887437 -48 27025922871820288;231785553373439451\
    1383 -77 27025922871787520;13342963783399 -51 27025922867625984;31644991382688115894015 -7\
    6 27025922867593216;752688306055 -49 27025922865528832;440202343777127 -52 270259228654960\
    64;29522634242616450179132769895 -101 27025921273757696;637124491292231153084174278555 -10\
    1 27025921271660544;-997809240989525893228982248671 -102 27025920936116224;-27369524684820\
    71879902130306477 -103 27025920934019072;31957599713176507860631 -77 27025920925630464;-61\
    11775608180660166430611337251 -103 27025920803995648;-310394588205545798468779906781 -100 \
    27025920801898496;-1786295774654026444773764158195 -103 27025920799801344;4590115328987288\
    47890962730293 -102 27025920797704192;-1042452035032134355488605060131 -103 27025920795607\
    040;-6431526018402505641639 -77 27025920791412736;2200129935286540012937 -75 2702592078931\
    5584;16436204709998422433285 -77 27025920787218432;-15913301114736923601879 -77 2702592066\
    7680768;693349462856033719827 -77 27025920657195008;19353412074442981544033 -77 2702592065\
    3000704;-18896983593169 -51 27025920648806400;2940009055446253612649479258599 -103 2702591\
    8788632576;-3432051098849818410575949750487 -103 27025918786535424;74871563585498117875208\
    53333 -99 27025918778146816;-870407311812853020078649208427 -103 27025918652317696;1854994\
    756358037151172858351569 -103 27025918650220544;-954959345379241537761625881943 -103 27025\
    918643929088;397121737062503597394932560689 -102 27025918641831936;56141143515319014550494\
    1619083 -102 27025918639734784;103930549404807 -51 27025719343185920;-2264134903195 -47 27\
    025719338991616;-546698649573 -50 27025719209000960;16058009680003 -51 27025719208972288;4\
    1154244342207 -51 27025719208968192;2882794187175 -49 27025719206871552;10205112125629 -4\
    8 27025719206871040;26680279799 -47 27025719204806656;-1599375785295 -49 27025719204777984\
    \x3b-15810881864489 -48 27025719204773888;-10448930196515 -51 27025719200583680;4827088541\
    57 -50 27025719200579584;6514523196149 -51 27025719137697792;-3462664905987 -49 2702571913\
    7665024;2094778326317 -49 27025719133474816;286790494890441 -51 27025719133470720;43862463\
    750723 -51 27025719131373568;-1644820197179 -51 27025719007645696;12538978086691 -48 27025\
    719007641600;7031272260917 -51 27025719005577216;-1297276287135 -48 27025719005548544;-453\
    258142868169 -51 27025719005544448;-2144911379211 -51 27025719003451392;-13701382292993 -5\
    0 27025719003447296;869351818537 -50 27025718999285760;-151994059897 -49 27025718999257088\
    \x3b-510149208624133 -51 27025718999252992;-1684058951025 -51 27025718997188608;1251046172\
    7239 -51 27025718997159936;-393828500834231 -50 27025718997155840;40725139841135 -50 27025\
    718995058688;-97690244380571 -50 27025718992961536;-1778759745477 -50 27025718936342528;19\
    27556751497 -51 27025718936338944;-4011364136843 -49 27025718936338432;-901079880471 -51 2\
    7025718932148224;10820000803153 -51 27025718932144640;19310069643807 -50 27025718932144128\
    \x3b-857646742249 -50 27025718930047488;-456311403097777 -51 27025718930046976;80177117410\
    5379 -51 27025718925852672;154181180447203 -51 27025718923755520;-469517231409 -48 2702571\
    8806319104;-137379732690005 -51 27025718806315008;2083312048437 -51 27025718804250624;-139\
    6019421603 -49 27025718804221952;-481518944679 -48 27025718804217856;-26639771861533 -51 2\
    7025718802124800;-34386876940523 -49 27025718802120704;-271051973689 -50 27025718797959168\
    \x3b-7175719423055 -51 27025718797930496;17790629403193 -50 27025718797926400;-45006657701\
    25 -51 27025718795862016;3092260594967 -51 27025718795833344;-147922061734327 -51 27025718\
    795829248;245689170776113 -51 27025718793732096;247886040208629 -51 27025718791634944;3263\
    71130023307 -51 27025718789537792;-29976108453735 -51 27025718787440640;166890015389505 -5\
    1 27025718785343488;14258068974450342908491368601 -98 27025715182436352;1702792135417 -51 \
    27025715115360256;-5400335694396445780183199568053 -103 27025715115327488;9103296295854702\
    04575 -74 27025715113230336;-173631554961682643113 -76 27025715048251392;-2013534405783843\
    513084414645593 -103 27025715048218624;-210319880284860758185 -76 27025715046154240;-75130\
    797483724571922738903133 -103 27025715046121472;154836665404505 -50 27025715044024320;-539\
    4242867169 -51 27025714914033664;948035390676553417759 -76 27025714914004992;7908998586221\
    722081963 -74 27025714914000896;-287167135620485203493 -76 27025714911907840;-205250124752\
    9090673521 -76 27025714911903744;26680279799 -47 27025714909839360;-1599375785295 -49 2702\
    5714909810688;-42789162664113 -49 27025714909806592;-10448930196515 -51 27025714905616384;\
    45248825343943 -51 27025714905612288;-286218545266492353651 -77 27025714846924800;-7439132\
    467936907607 -74 27025714846896128;-281470232190557410609991956317 -103 27025714846892032;\
    -360301248237102607475 -77 27025714844827648;1400551315767683182181 -77 27025714844798976;\
    104636832526753819951497489507 -103 27025714844794880;6514523196149 -51 27025714842730496;\
    -219120727346439 -50 27025714842697728;2094778326317 -49 27025714838507520;12472316107976\
    1 -51 27025714838503424;-80660685054531 -51 27025714836406272;96258747818215940187 -74 270\
    25714779815936;517489555891988811299261486527 -102 27025714779783168;10296234418411478229\
    9 -74 27025714777718784;-13276331547444277454919 -78 27025714777686016;8042390929388835971\
    7 -75 27025714775621632;47499699972619043695801192121 -102 27025714775588864;313195517562\
    3 -50 27025714771427328;1188447514891113314755 -77 27025714771398656;535702052512080451255\
    73 -78 27025714771394560;3354908390918298777 -74 27025714769330176;-982110028740113286015 \
    -77 27025714769301504;-5765099170220910687844418527235 -103 27025714769297408;631024147559\
    49739513 -76 27025714767233024;39847973685244172427613 -76 27025714767200256;-164482019717\
    9 -51 27025714712678400;-4114125696313148897857286667335 -103 27025714712674304;7795765970\
    211 -51 27025714710609920;-1297276287135 -48 27025714710581248;-30587346375550010016781 -7\
    7 27025714710577152;322391560255616170821 -77 27025714708512768;-2144911379211 -51 2702571\
    4708484096;-4955090489696875163441042975543 -104 27025714708480000;974794865605 -51 270257\
    14704318464;-553312118301353211769 -76 27025714704289792;-49349401406957730628717 -77 2702\
    5714704285696;-398269889880400850079 -77 27025714702221312;613684006728860369045 -76 27025\
    714702192640;-4355301370495401168029113685891 -103 27025714702188544;7212434331726595565 -\
    76 27025714700124160;-14601015353386084754393 -76 27025714700091392;1748273829565033375707\
    5 -76 27025714697994240;1927556751497 -51 27025714645569536;129483889123503104265336310421\
    5 -103 27025714645565440;10820000803153 -51 27025714643472384;-232601138303950902891 -71 2\
    7025714643468288;322391560255616170821 -77 27025714641403904;-1778759745477 -50 2702571464\
    1375232;6996866946837643237773417405679 -104 27025714641371136;596849788837228175253 -77 2\
    7025714637180928;18954808600800143477501 -77 27025714637176832;-155454139491841469599 -77 \
    27025714635112448;-1215156624223546260599 -77 27025714635083776;78370747233434995626084218\
    137 -100 27025714635079680;7212434331726595565 -76 27025714633015296;-38693212868144193137\
    539 -77 27025714632982528;18603372750017256192681 -76 27025714630885376;230531900872536631\
    55147 -77 27025714628788224;461164544351415968831 -77 27025714511380480;-469517231409 -48 \
    27025714511351808;-1110827013657013015525 -73 27025714511347712;600973249279536014399 -77 \
    27025714509283328;-1396019421603 -49 27025714509254656;68289759831970537904635 -78 2702571\
    4509250560;-26639771861533 -51 27025714507157504;-36848184315829 -49 27025714507153408;-27\
    1051973689 -50 27025714502991872;-7175719423055 -51 27025714502963200;-156744872718273 -5\
    0 27025714502959104;-4500665770125 -51 27025714500894720;3092260594967 -51 270257145008660\
    48;-16579587694831 -49 27025714500861952;10192416655302816857 -75 27025714498797568;-91442\
    73784091639949905 -76 27025714498764800;-40826659417270645713 -74 27025714496700416;979576\
    5173317887790687 -76 27025714496667648;-40826659417270645713 -74 27025714494603264;1454145\
    8642414778567777 -76 27025714494570496;159322137011303 -51 27025714490376192;-426843628812\
    7 -51 27025712900734977;-1235472749183270564069350335045 -103 27025712900734976;-824053549\
    104038804913294200641 -102 27025712896540672;-5394242867169 -51 27025712766550016;50111520\
    3281894291573 -77 27025712766521344;-15539642642659357713 -77 27025712766517760;-540786838\
    9773 -51 27025712766517256;-8416686244619336474613038349 -100 27025712766517248;-674089221\
    714720441893 -76 27025712764420608;-2764667582160623603583654427673 -103 27025712764420096\
    \x3b1702792135417 -51 27025712762355712;7471758875958606851 -76 27025712762327040;75080443\
    40110994851 -74 27025712762323456;-17847785628310320267 -77 27025712762322952;-30750090180\
    1 -46 27025712762322945;1644487791737116287963555250367 -101 27025712762322944;-2637412763\
    909921264733 -77 27025712758128640;1103918298641 -51 27025712695246848;1046374185444449778\
    03 -76 27025712695218176;-202816112991168976237 -77 27025712695214592;1594066723095 -50 27\
    025712695214088;-1692942405365 -51 27025712695214081;-242578655112755039460605777993 -104 \
    27025712695214080;120111551302644652355 -77 27025712691023872;1499283714010461282057 -77 2\
    7025712691020288;447121172586821870211 -75 27025712691019784;5327121200229 -50 27025712691\
    019777;-7867888193174935205934155128033 -105 27025712691019776;32677870733934212839 -76 27\
    025712688923136;-4056389480289 -50 27025712688922625;11136178594470490789803 -77 270257126\
    88922624;3544273573839298646120336877699 -102 27025712565190656;1316521913568005483951 -7\
    8 27025712563126272;1380158647289977205907 -77 27025712563094016;-15900271557377 -51 27025\
    712563093512;119696929546994407975827503773 -101 27025712563093504;-133929785482362856667\
    7 -78 27025712560996360;-157813413401 -47 27025712560996353;210319339617945609009238295032\
    21 -104 27025712560996352;-329659419858201518283 -78 27025712556834816;-532911820912481957\
    753 -76 27025712556806144;-142968133612227974071 -77 27025712556802560;-3952500248343 -51 \
    27025712556802056;1557234790865660965760780086345 -103 27025712556802048;-9688031205092198\
    32171 -78 27025712554737664;193902569413616795797 -76 27025712554708992;-10870792989919811\
    06993 -77 27025712554705408;1609675558894567590325 -77 27025712554704904;477965262675 -48 \
    27025712554704897;13525783111483014408392432646441 -104 27025712554704896;923870522539 -4\
    9 27025712552607745;802481088088716252831963273649 -102 27025712552607744;-122463066093466\
    4575260845134721 -102 27025712550510592;-58544155495967409459 -77 27025712493891584;717369\
    4717712858601 -75 27025712493888000;122072682702413237249 -76 27025712493887496;-110212314\
    4711 -50 27025712493887489;1274913233854485570944590569921 -102 27025712493887488;65732023\
    5988892770197 -77 27025712489697280;2487012532806182879125733226437 -103 27025712489693184\
    \x3b-1343633825652899931493 -77 27025712487596544;199187202843820993127 -77 27025712487596\
    033;2062049062425678700306549060487 -104 27025712487596032;192641980887290878403 -77 27025\
    712483434496;67268020068965801529 -75 27025712483402240;-1534908683899 -51 270257124834017\
    36;-3720977469408708167960129985589 -102 27025712483401728;12362582980004733723557596521 -\
    97 27025712481304576;-328994459455 -46 27025710417711104;8257221914693 -51 270257104177075\
    20;-4158417421556013079837 -77 27025710417707008;101483586109 -44 27025710413516800;-62959\
    62670043 -50 27025710413513216;5605892103646726678387 -75 27025710413512704;1235314698933\
    1 -51 27025710409322496;-53312027573084459653715 -78 27025710409318400;-1094697170029 -48 \
    27025710405156864;26680279799 -47 27025710405124608;-813548095983347497353 -76 27025710405\
    124096;-10405357998379 -51 27025710403059712;5741058500067871396881 -77 27025710403026944;\
    12730064383663 -51 27025710214316032;1333500719611 -50 27025710214287360;-1684058951025 -5\
    1 27025710214283776;-1954623131714968386929 -75 27025710214283264;19288107189213 -51 27025\
    710203830272;34345044563152728301339 -77 27025710203797504;-2827097277191 -50 270257102017\
    33120;-271051973689 -50 27025710201704448;6514523196149 -51 27025710201700864;-15765784249\
    451034054011 -77 27025710201700352;-4185780851267 -50 27025710197538816;-4500665770125 -5\
    1 27025710197506560;-12038768646690046358375 -77 27025710197506048;153453895030643 -51 270\
    25710195408896;-11507995161489 -51 27025650623741952;434539362978341 -51 27025650623709184\
    \x3b72040542425 -49 27025650619547648;-52702702301157 -51 27025650619514880;1692872918287 \
    -51 27025650489524224;12939036066323 -52 27025650489491464;34909088158805 -52 270256504894\
    91456;7531086176817 -52 27025650487394305;-252094124174391 -51 27025650487394304;839649389\
    1081 -51 27025650485329920;-23935243326027 -52 27025650485297160;-1001797928401505 -52 270\
    25650485297152;2078307155943 -52 27025650481102856;305896326495187 -51 27025650481102848;-\
    2662298278385 -49 27025650288197632;-808002773231 -52 27025650288164872;-38079755525765 -4\
    9 27025650288164864;-116025327921 -50 27025650286100480;156516174219 -50 27025650286067720\
    \x3b-289170018597741 -52 27025650286067712;-774088346521 -49 27025650284003328;-3429109297\
    025 -52 27025650283970568;712883503734245 -52 27025650283970560;4923697306229 -51 27025650\
    279809024;3201599093579 -51 27025650279776264;-1229901421471195 -52 27025650279776256;2736\
    1643362917 -51 27025650275581952;-6647984097179 -51 27025650273484800;-1635580584931 -50 2\
    7025650216861704;1653985159031 -50 27025650216861697;-10735886405483 -46 27025650216861696\
    \x3b4231433081081 -52 27025650212667400;-13256801474141 -52 27025650212667393;745383938313\
    791 -52 27025650212667392;88785570495211 -51 27025650206375936;390610030730863 -51 2702565\
    0204278784;-532224211985 -48 27025650086838280;59675301600101 -51 27025650086838272;130526\
    42473275 -52 27025650084741128;-191458624397897 -52 27025650084741120;9139882684587 -52 27\
    025650082643976;166253453513127 -51 27025650082643968;-284537641839 -50 27025650078449672;\
    -422435144207865 -52 27025650078449664;143571017527135 -51 27025650074255360;-520087475555\
    65 -49 27025650072158208;-119566494055461 -51 27025650070061056;748610051829 -47 270256500\
    67963904;-360634873481 -49 27025650065866752;-165590932983896368276113 -77 270256464629596\
    16;-965952375525 -51 27025646395883520;-74265881527221 -51 27025646395851264;4897356999175\
    68076307261507175 -101 27025646395850752;6970139364901 -50 27025646393754112;8942438139136\
    5903296818683803 -101 27025646393753600;-11507995161489 -51 27025646328774656;510014802399\
    3731226267537589149 -102 27025646328741888;-6435890687353 -51 27025646326677504;5691515871\
    4497 -51 27025646326645248;3474617984719986571561890631525 -103 27025646326644736;72040542\
    425 -49 27025646324580352;606473891758605347457 -74 27025646324547584;-1419415201849 -51 2\
    7025646194556928;12939036066323 -52 27025646194524168;2671475922298668144956748013673 -10\
    2 27025646194524160;47958603093439 -52 27025646192427520;7531086176817 -52 270256461924270\
    16;-1895439184502632013448139816853 -103 27025646192427008;1942590977195 -49 2702564619036\
    2624;-23935243326027 -52 27025646190329864;-4841627016872559576773 -77 27025646190329856;2\
    078307155943 -52 27025646186135560;19511668622975 -51 27025646186135552;-2587728799961 -5\
    1 27025646060339200;-45159079541215 -50 27025646060306944;625898974339557763323611 -79 270\
    25646060306432;-50614196387 -46 27025646058242048;2106835747419 -48 27025646058209792;-530\
    3903518915691052684008955997 -103 27025646058209280;14429666289911 -51 27025646056144896;3\
    3242650905211 -50 27025646056112640;-3860703006435379342552233639341 -103 2702564605611212\
    8;3688116912341 -50 27025646051950592;46168073736911 -52 27025646051918336;344058101262010\
    919473936964347 -101 27025646051917824;2695482281733 -51 27025646047756288;546556124220043\
    70853897 -77 27025646047723520;-10063471455575 -51 27025645993230336"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-808002773231 -52 270\
    25645993197576;-3627346203563713862387 -75 27025645993197568;9976139733713 -51 27025645991\
    133184;156516174219 -50 27025645991100424;-3503493892488829928613617348853 -103 2702564599\
    1100416;-1122691609027 -51 27025645989036032;-3429109297025 -52 27025645989003272;-2774398\
    676193008874990291335939 -104 27025645989003264;1923517467981 -49 27025645984841728;320159\
    9093579 -51 27025645984808968;-189971007987839512478486082251 -102 27025645984808960;-4367\
    8976919 -51 27025645980647424;19461665375163684328697 -76 27025645980614656;17619474759011\
    401257513 -77 27025645978517504;196835230123 -48 27025645926121472;145863031053813 -52 270\
    25645926089216;1653985159031 -50 27025645926088712;54259929427446643500053 -78 27025645926\
    088704;-1236911088013 -48 27025645923992064;-13256801474141 -52 27025645923991560;-2108085\
    749782287544181154117459 -103 27025645923991552;1409402838267 -48 27025645921927168;-10867\
    5375213201 -52 27025645921894912;-1635580584931 -50 27025645921894408;-2722674338785890584\
    439495803579 -104 27025645921894400;-10924341265369 -51 27025645917700608;4231433081081 -5\
    2 27025645917700104;-778364016046155206287852157987 -103 27025645917700096;-1238193685124\
    5 -51 27025645913538560;-41014968698152257269 -69 27025645913505792;-919383542121 -49 2702\
    5645911441408;10108743047322002849029 -76 27025645911408640;31953533428180110557745 -77 27\
    025645909311488;-6005295330335 -51 27025645791903744;-532224211985 -48 27025645791870984;-\
    19009490810041003172869 -77 27025645791870976;-9137252448535 -50 27025645789806592;1305264\
    2473275 -52 27025645789773832;-96502127657271379253925 -78 27025645789773824;194933857737\
    7 -48 27025645787709440;9139882684587 -52 27025645787676680;1264222650974198018261 -75 270\
    25645787676672;-160622431079 -49 27025645783515136;-284537641839 -50 27025645783482376;147\
    10902070158275452385 -78 27025645783482368;6587531382927 -50 27025645779320832;23818710018\
    175705813425 -77 27025645779288064;-883953019721 -50 27025645777223680;1466379347966517202\
    2791 -76 27025645777190912;13634864897013 -51 27025645775126528;86960273807747041975911 -7\
    7 27025645775093760;-1545016335019 -50 27025645770932224;38142316167959 -49 27025645770899\
    456;1517040032401201055347735373167 -102 27025644181258240;-15812710671627287519150659667\
    1 -103 27025644177063936;33242650905211 -50 27025643845718016;-74265881527221 -51 27025643\
    845713928;-1210415587160144290157575959257 -101 27025643845713920;46168073736911 -52 27025\
    643843616769;947399185670254532715216366281 -103 27025643843616768;-45159079541215 -50 270\
    25643841523712;56915158714497 -51 27025643841519624;6578550145404258265645830850307 -104 2\
    7025643841519616;2106835747419 -48 27025643837325320;-149480341320824329169005065395 -102 \
    27025643837325312;47958603093439 -52 27025643833131009;-445678772322749409334449804713 -10\
    2 27025643833131008;6970139364901 -50 27025643831033864;158835303588598402379418436229 -10\
    0 27025643831033856;-108675375213201 -52 27025643774410760;145863031053813 -52 27025643774\
    410753;-9358990453351106007803790722603 -104 27025643774410752;-1236911088013 -48 27025643\
    763925000;-10924341265369 -51 27025643763924993;404712864738445830753121127145 -101 270256\
    43763924992;98498041265714185596219486363 -103 27025643761827840;-11507995161489 -51 27025\
    642033807360;399565480107 -50 27025642033775104;15945056807750708210197 -75 27025642033774\
    592;72040542425 -49 27025642029613056;-157863735862849 -50 27025642029580288;-980565512265\
    3 -51 27025641899589632;7795765970211 -51 27025641899560960;-22583108009839 -51 2702564189\
    9556928;22738307986434479327957 -77 27025641899556864;-328994459455 -46 27025641897492480;\
    -62895839968677 -52 27025641897459776;-194487451450286574558675 -78 27025641897459712;8396\
    493891081 -51 27025641895395328;1702792135417 -51 27025641895363072;76703059216085 -52 270\
    25641895362624;-73265815719085749260431 -77 27025641895362560;-8010946520941 -51 270256418\
    91168320;11733456776327597015325 -75 27025641891168256;-2391971198847 -51 2702564169826304\
    0;-30696109961049 -52 27025641698230336;52448532725165463495 -75 27025641698230272;5726576\
    105193 -51 27025641696165888;-5394242867169 -51 27025641696137216;-46026003650055 -52 2702\
    5641696133184;501569612855589879704895 -79 27025641696133120;-774088346521 -49 27025641694\
    068736;3131955175623 -50 27025641694040064;-546698649573 -50 27025641694036480;40061476027\
    093 -52 27025641694036032;35815300558563540555569 -76 27025641694035968;7769070329243 -50 \
    27025641689874432;974794865605 -51 27025641689845760;185426527689 -48 27025641689841728;-2\
    7118915203047026746201 -75 27025641689841664"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 8711).take 472) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows).drop 7).take 472 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 7 472 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength0 :
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge03Part0095Slice000.prefixPageLength
private theorem rightWindowLength1 :
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice001.prefixPageLength
private theorem rightWindowLength2 :
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice002.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 796).take 234) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0047Slice002.rows).drop 284).take 234 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 284 234
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength1
      EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 706
    (certificateNumeral% "902361129278997359563090336255595287584836539639544311414982958180892\
    4414881830642467409636822242437900080840089182602453051607561989089615252759057417066826\
    9709525818059839103001304151757907346884093602804987234411443523818787916481435786289072\
    881618514933449639040743492762080892526297497349621718272018968")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 8711).take 472)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 796).take 234) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice019



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-1094697170029 -48 27025641685680128;\
    26680279799 -47 27025641685647872;4688566762969617991287 -76 27025641685647360;-1040535799\
    8379 -51 27025641683582976;-5091919358378167266287 -77 27025641683550208;1333500719611 -5\
    0 27025641496936448;2083312048437 -51 27025641496907776;-973484826831 -50 2702564149690419\
    2;-651823951533 -48 27025641496903744;7525210496938653540165 -74 27025641496903680;5323376\
    167613 -50 27025641494839296;-3618236636945 -51 27025641494807040;12903763195143 -51 27025\
    641494806592;-9491424341394160225583 -77 27025641494806528;1446319138617 -49 2702564149270\
    9440;57348534104239318106359 -78 27025641492709376;1103918298641 -51 27025641488515584;336\
    027580553 -51 27025641488515136;-19880903764481466587991 -77 27025641488515072;19288107189\
    213 -51 27025641484353536;24503145949731866615579 -77 27025641484320768;-2827097277191 -5\
    0 27025641482256384;-271051973689 -50 27025641482227712;6514523196149 -51 2702564148222412\
    8;18732195143808695792261 -77 27025641482223616;-4185780851267 -50 27025641478062080;-4500\
    665770125 -51 27025641478029824;-2023043039619425121127 -77 27025641478029312;-63987470589\
    813 -50 27025641475932160;-14925948354440598469573 -75 27025637805916160;74668473382252445\
    19055 -75 27025637803819008;-1973661777057 -51 27025637470404608;1692872918287 -51 2702563\
    7470375936;1757101015135 -49 27025637470372352;1644134050509466611455 -76 2702563747037184\
    0;-3184890386753 -51 27025637468307456;-11507995161489 -51 27025637468278784;35222188745 -\
    51 27025637468275200;79503314393836674596069 -78 27025637468274688;-585721657965 -51 27025\
    637466181632;1537741578518396792745 -76 27025637466177536;72040542425 -49 2702563745779302\
    4;391121918526056573569 -74 27025637457788928;-10063471455575 -51 27025637403295744;-30696\
    109961049 -52 27025637403263040;-62895839968677 -52 27025637403262984;-7757935761662904073\
    8505 -78 27025637403262976;-3054210971267 -51 27025637401198592;-46026003650055 -52 270256\
    37401165888;-22583108009839 -51 27025637401165832;245386757501220528193103 -79 27025637401\
    165824;-1122691609027 -51 27025637399101440;2822160315425 -51 27025637399072768;-539424286\
    7169 -51 27025637399069184;40061476027093 -52 27025637399068736;-21662392597420240786165 -\
    76 27025637399068672;4054293846491 -50 27025637394878464;185426527689 -48 2702563739487437\
    6;38277686586587490240789 -77 27025637394874368;8396493891081 -51 27025637390684160;170279\
    2135417 -51 27025637390680576;76703059216085 -52 27025637390680072;3068856003730437347578\
    5 -77 27025637390680064;-8010946520941 -51 27025637388582920;5127592311145638066661 -76 27\
    025637388582912;-1940573669791 -50 27025637199839744;12903763195143 -51 27025637199839296;\
    -651823951533 -48 27025637199839240;-94085608318259318940515 -78 27025637199839232;1446319\
    138617 -49 27025637189353480;-69134083266878397842617 -78 27025637189353472;1103918298641 \
    -51 27025637187256832;336027580553 -51 27025637187256328;-34270873344669753472927 -78 2702\
    5637187256320;-11498363023409535527957 -76 27025637180964864;10219122633111560466601 -76 2\
    7025635251585024;-52540493126024669970271 -78 27025635247390720;7683775737935847412187 -7\
    6 27025635243196416;-103302873298431764125 -76 27025635241099264;-135453046555337 -50 2702\
    5444331061248;217005571699513 -52 27025444328964096;23716966296373 -49 27025444324769792;1\
    7137128963685 -48 27025444322672640;51328665750479 -50 27025444255563776;31649318536197 -5\
    0 27025444253466624;482995762828849 -51 27025444188454912;-39836646813503 -50 270254441863\
    57760;-152436111487789 -51 27025444184260608;-186538320972665 -51 27025444056334336;209704\
    263177841 -51 27025444054237184;55060278760633 -50 27025444052140032;80374475799319 -50 27\
    025444050042880;-386779337622555 -52 27025444047945728;-50353286833279 -51 270254440458485\
    76;15193634785475 -50 27025443926310912;103185785250467 -51 27025443920019456;245785249394\
    97 -51 27025443917922304;3009818395167 -47 27025443915825152;94455090035535 -51 2702544391\
    1630848;-186769921808267 -52 27025443909533696;159483107057379 -52 27025443907436544;-6159\
    037302734326032337 -77 27025440237420544;3784221266500799486075 -77 27025440235323392;-622\
    42741430672890568985 -77 27025440036093952;4558764425040051961895 -76 27025440033996800;-3\
    0140687420539 -51 27025440029802496;41049874838583 -51 27025440027705344;85099688501584401\
    6775 -77 27025439966920704;3686735635077462938893332762947 -103 27025439966887936;81689299\
    784507 -51 27025439960596480;-50641800978723 -51 27025439958499328;1124865774053289006373 \
    -77 27025439899811840;637191311936101763000113837227 -101 27025439899779072;20115756676382\
    548321313 -77 27025439893487616;-42895870245845772133 -75 27025439891423232;-9017034965813\
    70656795454779189 -102 27025439891390464;9585300552535036347 -75 27025439889326080;2316569\
    448039025451767667288901 -103 27025439889293312;-7592614508573377859093 -76 27025439767658\
    496;12253821617706375910745 -77 27025439765561344;7270041335691671790261 -76 2702543976136\
    7040;11899131898197191906769 -76 27025439759269888;-299752747875829328867 -76 270254397572\
    05504;-4287537963842480262699127089557 -103 27025439757172736;216543863018527605197 -76 27\
    025439755108352;-535300026786581100823601911185 -100 27025439755075584;1854835097014387628\
    225 -77 27025439752978432;4260002619236025891453 -75 27025439750881280;-774192380229999402\
    57 -77 27025439631376384;-448500671568499919010973369531 -102 27025439631343616;1482874685\
    18341 -50 27025439625052160;-182120416242155 -51 27025439622955008;2765841914204314741 -7\
    4 27025439620890624;-603376740665764143438152877789 -103 27025439620857856;319760111393611\
    789997 -77 27025439616696320;2354223144658708436861240584337 -103 27025439616663552;-16187\
    72146901 -51 27025439612469248;-4166903371981 -48 27025437888610312;-275956859935606509237\
    7220973405 -102 27025437888610304;4871207625813510779927465845 -101 27025437886513152;-153\
    789275427 -48 27025437882318856;-28426073927017433521603 -77 27025437882318848;44487408633\
    90949491751 -75 27025437880221696;-3872497359623 -50 27025437813112896;2493922650945385117\
    3079 -77 27025437813112832;16049235569947 -51 27025437811015680;15482224948195 -51 2702543\
    7746004032;28726173168263 -51 27025437746003976;-434033134492216440282251814657 -102 27025\
    437746003968;-2383567615583 -50 27025437743906824;-1064197239116500655431 -77 270254377439\
    06816;-1515223754829 -48 27025437741809672;-97115346055762800872662208027 -103 27025437741\
    809664;-59846397661543 -51 27025437613883456;20263225492219 -51 27025437613883400;25060973\
    35359197270797490187593 -103 27025437613883392;364721902347850341835402068485 -103 2702543\
    7611786240;8983975249441 -51 27025437609689152;3337077399023419524959 -77 2702543760968908\
    8;8102358590615 -51 27025437607592000;-12867919134499 -51 27025437607591944;42078785213959\
    4329223205033799 -103 27025437607591936;22431916255911 -51 27025437605494792;4604371893783\
    8667419018103997 -102 27025437605494784;764714512375879920156933597441 -103 27025437603397\
    632;-1644820197179 -51 27025427218333696;2011208499477 -48 27025427218301440;1852146084891\
    8706155035 -77 27025427218300928;-44415884503949 -50 27025427212009472;-8450653545583 -51 \
    27025427151224832;856096805597848784481 -74 27025427151192064;10820000803153 -51 270254271\
    49127680;-259766085331389 -51 27025427149094912;312728517298557 -51 27025427144900608;-192\
    48108338777 -51 27025427142803456;-27326192609039 -50 27025427077791744;-118474407742061 -\
    51 27025427075694592;9289425167561 -48 27025427073597440;-2144911379211 -51 27025427010715\
    648;11412869914061 -51 27025427010686976;-3506574465537 -49 27025427010683392;145996636118\
    331012526535 -78 27025427010682880;-1778759745477 -50 27025427008618496;360067557994962907\
    4749 -77 27025427008585728;-86205192549997 -50 27025427006488576;-9415498004417 -51 270254\
    27004391936;-9485652116487533767599 -76 27025427004391424;15450033440415 -51 2702542687649\
    7920;-6281288355560644475761 -78 27025426876465152;10630096868229 -51 27025426874400768;87\
    925388666511 -51 27025426874368000;-46103263136967 -50 27025426872270848;-1599375785295 -4\
    9 27025426870206464;-5850235100627846503141 -75 27025426870173696;-10448930196515 -51 2702\
    5426866012160;-13393342011865 -49 27025426865979392;8754323875967 -51 27025426748571648;17\
    489534863157 -51 27025426748542976;-48135226477991457335465 -78 27025426748538880;-3649685\
    585455 -50 27025426746474496;3333415156614498100703 -75 27025426746441728;23137138306461 -\
    50 27025426742247424;330360762999227 -51 27025426740150272;29733551648583 -48 270254267380\
    53120;-26639771861533 -51 27025426735988736;28971056724895 -51 27025426735960064;-43581315\
    51291783269095 -76 27025426735955968;1203393882213 -51 27025426731794432;-1882744561503941\
    85295 -76 27025426731761664;3092260594967 -51 27025426729697280;-13633853228671821443801 -\
    76 27025426729664512;-57156098959795 -51 27025426727567360;1111142357623 -52 2702542312466\
    0232;-343896606139303 -51 27025423124660224;-3872497359623 -50 27025423057551424;268021825\
    0825 -51 27025423057551368;-6968295832138386993685 -76 27025423057551360;273463814367467 -\
    51 27025423055454208;-3005648814137 -48 27025422923337728;-3190267162219 -52 2702542292333\
    3640;-57624999967163657699619 -78 27025422923333632;-4742944416649 -49 27025422921240576;-\
    4166903371981 -48 27025422921236544;1916840490187 -50 27025422921236488;-70971752223522313\
    674335 -76 27025422921236480;-115518425133 -46 27025422917042176;1653985159031 -50 2702542\
    2856224776;-33212628991133968370307 -78 27025422856224768;-13256801474141 -52 270254228541\
    27624;11293715419080223749485 -77 27025422854127616;103308678878577 -50 27025422849933312;\
    -1226679848791 -50 27025422847836160;-8201082517817 -52 27025422789115912;570708006888553 \
    -51 27025422789115904;-153789275427 -48 27025422787018816;-690825279181 -50 27025422787018\
    760;-53827499827227313284395 -77 27025422787018752;230460851787471 -49 27025422782824448;3\
    6820194614391 -50 27025422780727296;162958307599055 -50 27025422778630144;-4848686957897 -\
    51 27025422722011136;-2383567615583 -50 27025422722007104;1825258452153 -51 27025422722007\
    048;13063333549240524591975 -74 27025422722007040;2825181427199 -49 27025422719913984;1548\
    2224948195 -51 27025422719909952;-27548836279123 -52 27025422719909896;-484804687589735433\
    1741 -77 27025422719909888;-1932206550873 -51 27025422715719680;26693159418377 -51 2702542\
    2715715648;-3429109297025 -52 27025422715715592;-459608614933819293445 -73 270254227157155\
    84;-1635580584931 -50 27025422713618440;420501783088367 -52 27025422713618432;101650687494\
    3 -50 27025422711521344;752712009990811076619 -75 27025422711521280;772869059243 -50 27025\
    422709428224;-1515223754829 -48 27025422709424192;-7707267508179989717541 -75 270254227094\
    24128;8983975249441 -51 27025422587789376;-1654548359709 -52 27025422587789320;73064366156\
    1322607673 -78 27025422587789312;7531086176817 -52 27025422585692168;-13673520621760569581\
    201 -77 27025422585692160;127626143285 -43 27025422581501952;-14663822903877 -49 270254225\
    81497920;-2237521971457 -51 27025422581497864;38780623108690379834543 -77 2702542258149785\
    6;4231433081081 -52 27025422579400712;13269857324415183250427 -77 27025422579400704;-11911\
    06046035 -51 27025422577303616;-501112804375 -49 27025422577303560;-122057823533284565519 \
    -71 27025422577303552;-3512165126291 -50 27025422575210496;8102358590615 -51 2702542257520\
    6464;-17567035049001 -52 27025422575206408;1126836695094289047371 -73 27025422575206400;20\
    78307155943 -52 27025422571012104;4140125681796229506905 -76 27025422571012096;56111982590\
    39 -49 27025422453575680;5591293509313 -51 27025422453571592;-35803704141566942896765 -78 \
    27025422453571584;-34377157350793 -51 27025422451478528;20263225492219 -51 270254224514744\
    96;-106703919439 -45 27025422451474440;7063750385825152106097 -78 27025422451474432;505853\
    609865735 -51 27025422447280128;-94110936980061 -51 27025422445182976;10611764566701 -47 2\
    7025422443085824;-569396165297 -49 27025422440992768;-12867919134499 -51 27025422440988736\
    \x3b9139882684587 -52 27025422440988680;-1585577525667070874769 -77 27025422440988672;9465\
    537420257 -51 27025422436798464;22431916255911 -51 27025422436794432;4067845357155 -50 270\
    25422436794376;-21784341577946817069709 -77 27025422436794368;179368689629127 -51 27025422\
    432600064;33242650905211 -50 27025420775882752;4089930490436518058123 -76 2702542077584998\
    4;309400697569 -45 27025420769558528;-31253650738145 -51 27025420708773888;-28583348113379\
    7428040285 -79 27025420708741120;-10924341265369 -51 27025420706676736;1069344819743467011\
    6571 -76 27025420706643968;-462675197620831 -51 27025420702449664;62556606654783 -51 27025\
    420700352512;459130954058633 -51 27025420635340800;-129926544629515 -51 27025420633243648;\
    13737278701589 -51 27025420631146496;-45159079541215 -50 27025420568264704;-43021339674405\
    797802749 -79 27025420568231936;145863031053813 -52 27025420566167552;70590243816576243782\
    155 -78 27025420566134784;-58332732273849 -48 27025420564037632;41244128668119 -51 2702542\
    0561940480;73769844693849 -51 27025420434046976;30601879035898036709289 -79 27025420434014\
    208;28168025685231 -52 27025420431949824;50467103314966761406545 -78 27025420431917056;150\
    288610639001 -51 27025420429819904;-74265881527221 -51 27025420427755520;-2523021463693215\
    1331641 -78 27025420427722752;6970139364901 -50 27025420423561216;392680689116340093305 -7\
    7 27025420423528448;-133460018354149 -51 27025375611584512;352314068061177 -52 27025375605\
    293056;45335445855309 -51 27025375603195904;-57021906748261 -51 27025375468978176;17233334\
    2867203 -52 27025375464783872;-155980216673099 -51 27025375206834176;-6437536325285 -49 27\
    025375200542720;-320254753824169 -51 27025375196348416;-208855696489131 -50 27025375192154\
    112;-339974815560899 -52 27025375190056960;31796985553341 -51 27025375187959808;-164482019\
    7179 -51 27025358498856960;2011208499477 -48 27025358498824704;1414705034093646268659 -73 \
    27025358498824192;1706618492328704564109 -74 27025358492532736;-8450653545583 -51 27025358\
    431748096;7154963146905756870565 -75 27025358431715328;10820000803153 -51 2702535842965094\
    4;-24842675114917 -49 27025358429618176;4327544130004071127787 -75 27025358425423872;93181\
    681593709 -51 27025358423326720;-2144911379211 -51 27025358291238912;11412869914061 -51 27\
    025358291210240;-3506574465537 -49 27025358291206656;-21348438595551094237069 -78 27025358\
    291206144;-1778759745477 -50 27025358289141760;24783511200913774492233 -77 270253582891089\
    92;-9415498004417 -51 27025358284915200;13197067409505086700449 -77 27025358284914688;1545\
    0033440415 -51 27025358157021184;-409074726216148498949 -78 27025358156988416;106300968682\
    29 -51 27025358154924032;965550910381 -44 27025358154891264;-1599375785295 -49 27025358150\
    729728;-2984259142787627931505 -75 27025358150696960;-10448930196515 -51 27025358146535424\
    \x3b-20701403063417 -51 27025358146502656;8754323875967 -51 27025358029094912;174895348631\
    57 -51 27025358029066240;-135091400704629603454927 -78 27025358029062144;-3649685585455 -5\
    0 27025358026997760;46526110626555607100413 -77 27025358026964992;-270631200555749629467 -\
    75 27025358022770688;-2904179579087831436037 -75 27025358020673536;-26639771861533 -51 270\
    25358016512000;28971056724895 -51 27025358016483328;-51388400958098322876373 -77 270253580\
    16479232;1203393882213 -51 27025358012317696;20114715278268640003379 -77 27025358012284928\
    \x3b3092260594967 -51 27025358010220544;-14705506964165201299 -70 27025358010187776;178216\
    1033517428126349 -73 27025358008090624;-577914410485075 -51 27025354405183488;-30056488141\
    37 -48 27025354203860992;-808002773231 -52 27025354203856904;44369350643705802964701 -78 2\
    7025354203856896;-4742944416649 -49 27025354201759808;156516174219 -50 27025354201759752;-\
    47558466817299418842457 -78 27025354201759744;-9862252004917 -48 27025354197565440;1653985\
    159031 -50 27025354136748040;31737338404331461932413 -78 27025354136748032;-1325680147414\
    1 -52 27025354130457088;6175019532779431523693 -77 27025354130456576;24688108053709 -50 27\
    025354128359424;-4848686957897 -51 27025354002530368;51296495875095229402805 -76 270253540\
    02530304;-1932206550873 -51 27025353996242944;2825181427199 -49 27025353996238912;-3429109\
    297025 -52 27025353996238856;19472104849632232151805 -76 27025353996238848;-1635580584931 \
    -50 27025353994141704;-123239179085737 -52 27025353994141696;772869059243 -50 270253539899\
    47456;-2329210043135432198109 -76 27025353989947392;5611198259039 -49 27025353734098944;12\
    939036066323 -52 27025353734095360;-532224211985 -48 27025353734094856;-434216773700957426\
    6075 -76 27025353734094848;-34377157350793 -51 27025353732001792;3201599093579 -51 2702535\
    3731998208;127626143285 -43 27025353731997760;13052642473275 -52 27025353731997704;5192769\
    6433217588411605 -77 27025353731997696;7531086176817 -52 27025353727803904;-19054155623220\
    691771025 -77 27025353727803392;4231433081081 -52 27025353725706752;260029763062475577036\
    3 -77 27025353725706240;-569396165297 -49 27025353721516032;-23935243326027 -52 2702535372\
    1512448;-3512165126291 -50 27025353721512000;9139882684587 -52 27025353721511944;399924351\
    12351548377245 -77 27025353721511936;9465537420257 -51 27025353717317696;-284537641839 -5\
    0 27025353717317640;-5117589601954652411571 -77 27025353717317632;2078307155943 -52 270253\
    53713123840;-6884803793786462394535 -76 27025353713123328"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "4357581745247 -51 27023795262853\
    120;162376962707769 -52 27023795262849024;4709103356825 -51 27023794860228608;414375518803\
    1 -51 27023794860199936;-40263957343779 -49 27023794860195840;-3347451469225 -47 270237948\
    58098688;11902470490467 -51 27023794856005632;-2313059580969 -46 27023794856001536;1398266\
    81185481 -52 27023794849710080;122898551946355 -52 27023794847612928;2337772785153 -50 270\
    23794726010880;53299643100013 -51 27023794725978112;-6002449472709 -50 27023794721816576;-\
    416827139859281 -50 27023794721783808;7708556539281 -51 27023794719690752;-35024180428052\
    3 -51 27023794719686656;740439278673 -50 27023794717593600;-116904936347459 -51 2702379471\
    7589504;808821463850471 -51 27023794713395200;147979143779947 -50 27023794711298048;360890\
    942667357 -51 27023794709200896;-2682064892017 -49 27023794658869248;-137014151909337 -51 \
    27023794646286336;18792475743805 -50 27023794642092032;220442276955911 -52 270237946399948\
    80;4357581745247 -51 27023793115369472;21114293033275 -52 27023793115365376;4709103356825 \
    -51 27023792712744960;4143755188031 -51 27023792712716288;232477669177582020079 -77 270237\
    92712712192;-818185976942208049224697678271 -103 27023792710615040;11902470490467 -51 2702\
    3792708521984;3478905428085471517582252785 -101 27023792708517888;579798637160178289747276\
    46671 -103 27023792702226432;4118999601348305327484018373539 -104 27023792700129280;233777\
    2785153 -50 27023792578527232;1883304979162352934275 -77 27023792578494464;-6002449472709 \
    -50 27023792574332928;-298708717359627162420557673241 -99 27023792574300160;7708556539281 \
    -51 27023792572207104;396549673495547102801618372173 -102 27023792572203008;740439278673 -\
    50 27023792570109952;-19160536461064640375827 -77 27023792570105856;1248057721870615883598\
    821275911 -103 27023792565911552;1390242908385970229405443810309 -103 27023792563814400;11\
    98874576370958589639 -76 27023792561717248;-191875558169887024431 -76 27023657823928320;-3\
    004045155919 -50 27023657823899648;-7434090518982976789957 -76 27023657823895552;296728833\
    247839038333 -76 27023657689710592;340572302150028932195 -77 27023657689681920;10182572977\
    237542747227 -78 27023657689677824;542130671191534556815 -77 27023657687584768;10097599813\
    333991486703 -77 27023657687580672;-328423838278803697159 -76 27023657685487616;2332606722\
    9275580525135 -77 27023657685483520;-42968373658803077775 -75 27023657555492864;6552382117\
    511 -51 27023657555464192;-14690553392584654162957 -77 27023657555460096;98948127510173881\
    753 -74 27023657551269888;-4687663567809998154807 -75 27023657551265792;776175824851967761\
    3219 -75 27023657547071488;38924340008556412525 -73 27023657421275136;-8173069467315227031\
    9 -76 27023657421246464;-22120830201063396450989 -76 27023657421242368;-172216258318608279\
    285 -75 27023657419177984;172632338296909562793 -77 27023657419149312;20161649895921480396\
    905 -78 27023657419145216;-168581343073558596423 -77 27023657417080832;1641265053209020479\
    07 -75 27023657417052160;-14343071897393078876557 -78 27023657417048064;213271556803305037\
    579 -77 27023657412886528;-23171239683267595555 -74 27023657412857856;-3327602700018670152\
    447 -74 27023657412853760;-44438748065651 -50 27023657410756608;686553763267601 -51 270236\
    57408659456;98931834992591883679 -76 27023657354166272;86447069763055367499 -76 2702365735\
    4137600;-12132437957430553002203 -77 27023657354133504;-446825864574325282993 -77 27023657\
    349971968;-493047499369645590079 -76 27023657349943296;-160251705996868773380369 -78 27023\
    657349939200;218622817198669229643 -77 27023657345777664;306386107299972562835 -77 2702365\
    7345748992;-49717166643605823883463 -77 27023657345744896;904784612776819 -51 270236573415\
    50592;58065288830885 -50 27023657339453440;1936782483590935804843 -77 27023657287024640;41\
    17659083585173450635 -77 27023657282830336"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 9183).take 393) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows).drop 479).take 393 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 479 393
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 1030).take 275) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047Slice002.rows).drop 6).take 275 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 6 275 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 668
    (certificateNumeral% "116223625040239333422799224929906025341147694811267090540496761198688\
    8598738562732423757714238511841718761101237138139271203384125221328331597002709091158717\
    2969267542092773579677532625676984733576190278361296605596114378341623921310492419552198\
    9826073798312085527472744230312740544860710215987402195199328800")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 9183).take 393)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 1030).take 275) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "48760653852999722359 -76 270236572786\
    36032;108273383660699 -51 27023657274441728;227205651761613 -50 27023657272344576;44120660\
    377447 -48 27023657270247424;-16139555168188099633 -73 27023657219919872;-1513039795971392\
    822975 -76 27023657219915776;696807457591864881023 -77 27023657215725568;54279095030604923\
    76027 -76 27023657215721472;-113949694092252111009 -76 27023657211531264;10509170583857924\
    89721 -75 27023657211527168;18351604327665 -50 27023657207332864;22824761261479 -50 270236\
    57205235712;-110840565129783 -50 27023657203138560;216496936835037 -52 27023657201041408;-\
    191875558169887024431 -76 27023655676444672;-3004045155919 -50 27023655676416000;-32767484\
    290468718916171 -77 27023655676411904;30774319571539098805 -74 27023655542226944;101334664\
    7719 -50 27023655542198272;5760629197173706212621809956931 -103 27023655542194176;-1444955\
    287142266392052058624019 -102 27023655540097024;964079667523484672637899294091 -103 270236\
    55537999872;-42968373658803077775 -75 27023655408009216;6552382117511 -51 2702365540798054\
    4;22320235952497023702914706485 -97 27023655407976448;-360301248237102607475 -77 270236554\
    03814912;227643383867902716173315900005 -102 27023655403782144;185754560636156475625486674\
    103 -100 27023655399587840;945181000392518771221 -77 27023655273791488;95935638215 -47 270\
    23655273762816;-1369090837393399345527782506699 -103 27023655273758720;-172216258318608279\
    285 -75 27023655271694336;5904714872825297281443395034895 -103 27023655271661568;-16858134\
    3073558596423 -77 27023655269597184;1209100506829 -49 27023655269568512;825738453983838620\
    127567274163 -103 27023655269564416;14454354327865891995 -75 27023655265402880;-2117259700\
    229 -51 27023655265374208;-3085034671227004968917355128007 -103 27023655265370112;74726020\
    6232580649782703456723 -103 27023655263272960;1780276360076378757760558689749 -102 2702365\
    5261175808;44838936071620060849 -74 27023655206682624;-1375588770219664794289640394859 -10\
    4 27023655206649856;323244117971402238503 -77 27023655202488320;95899486939235220310371615\
    43365 -104 27023655202455552;297371911612207554735 -77 27023655198294016;-2174514166818976\
    375082567681989 -104 27023655198261248;7212434331726595565 -76 27023655194099712;223720826\
    5979619790763914153579 -102 27023655194066944;63102414755949739513 -77 27023655192002560;1\
    0949975153790464283027 -75 27023655191969792;-178651737557931775011236655809 -101 27023655\
    139540992;461164544351415968831 -77 27023655135379456;1044102522413009322578161058953 -10\
    2 27023655135346688;-131162741455300016635167795141 -100 27023655131152384;-40826659417270\
    645713 -74 27023655126990848;-266572058692458915400468934505 -100 27023655126958080;101924\
    16655302816857 -76 27023655124893696;380581096633506498711713757983 -101 27023655124860928\
    \x3b-364927405632164012407 -76 27023655122763776;-943385178049772367512713478603 -102 2702\
    3653528928256;204563217416768369763 -77 27023653126307840;-133235748254941372399 -76 27023\
    653126279168;216947275622197490011511306713 -99 27023653126275072;172632338296909562793 -7\
    7 27023653124182016;31497939445124161159261165775621 70988433612780846483815379501056 2702\
    3653124177920;82985143845783615651 -75 27023653122084864;187943999458889123114192615407 70\
    988433612780846483815379501056 27023653122080768;542130671191534556815 -77 270236531158220\
    80;41233480107360777585469 -77 27023653115789312;-328423838278803697159 -76 27023653113724\
    928;12294174376289102574843 -76 27023653113692160;86447069763055367499 -76 270236530591703\
    04;-3502087204611277898479149204171 -103 27023653059166208;-5410378023849004323 -74 270236\
    53055004672;-493047499369645590079 -76 27023653054976000;-2484890255667501548572188158873 \
    -104 27023653054971904;306386107299972562835 -77 27023653050781696;-2164900668871976535345\
    700078827 -103 27023653050777600;98948127510173881753 -74 27023653046616064;63788382286769\
    41820181 -76 27023653046583296;15564549804552001269547 -76 27023653044486144;-161395551681\
    88099633 -73 27023652924952576;-10927215967930270979629 -77 27023652924948480;696807457591\
    864881023 -77 27023652912398336;18778075705052474880107 -77 27023652912365568;-11394969409\
    2252111009 -76 27023652910301184;-5811733309730862677993 -75 27023652910268416;38467552654\
    211 -50 27023652906074112;1903162075034549502538053032281 -103 27023651381444608;-14684920\
    00191496475100998378861 -103 27023650978791424;122072682702413237249 -76 27023650976694336\
    \x3b-60948255395112911230306809355669 141976867225561692967630759002112 27023650976694272;\
    -5425532278531087746923883347267 35494216806390423241907689750528 27023650974597120;-17847\
    785628310320267 -77 27023650968306176;3307758022303367096598572406531 -102 270236509683056\
    64;158968117576753702688855724177 -101 27023650966208512;-5692410349642239423459043674623 \
    -104 27023650911682560;-375175685378116900249 -77 27023650907488768;-114645176821566304680\
    5 -78 27023650907488320;10612693467614506106705062012857 -104 27023650907488256;1250270788\
    895556929973 -77 27023650903294016;2815386434327462316056065345597 -104 27023650903293952;\
    373310992269558702723 -75 27023650899100160;-32969155903563547334012071998085 -105 2702365\
    0899099648;1343992391739844128141409311937 -103 27023650897002496;-170500699653190258189 -\
    77 27023649233965056;-1539532658119227599399427237311 -103 27023649233960960;1272310631975\
    124343041 -77 27023648831340544;1329575614582019488089 -77 27023648831311872;7216832069593\
    64999812113916623 -104 27023648831307776;-148191026705646157029 -73 27023648829214720;-843\
    5962208306579444972506353013 -104 27023648829210624;-23296926953261347165 -77 270236488271\
    17568;-1572357542054431502750876218097 -103 27023648827113472;2395253878519146701151 -73 2\
    7023648820822016;877951359413834442423 -72 27023648818724864;563675695516742276979 -76 270\
    23648697122816;-975862883928943259423 -77 27023648697094144;-20547909845498243916970103685\
    9 -100 27023648697090048;-1859785260704822380985 -76 27023648692928512;1030361774272063485\
    505 -77 27023648692899840;1496423882155291742272645971887 -103 27023648692895744;217193648\
    0336879861673 -77 27023648688705536;-807461792948635571271903174581 -103 27023648688701440\
    \x3b9157941459774169899945 -76 27023648684507136;15799508653354125436093 -76 2702364868031\
    2832;3250490113878780148393 -77 27023648629981184;486364338433136162509 -77 27023648617398\
    272;11839318725195860746553 -77 27023648613203968;16876188082383 -52 27023648611106816;-17\
    0500699653190258189 -77 27023647086481408;-993736009203142538330360837857 -103 27023647086\
    477312;1272310631975124343041 -77 27023646683856896;1329575614582019488089 -77 27023646683\
    828224;-4215466866391754742959919644783 -104 27023646683824128;-148191026705646157029 -73 \
    27023646681731072;-5576541165134184853533833095085 -104 27023646681726976;-232969269532613\
    47165 -77 27023646679633920;-312990000573745844803514373633 -102 27023646679629824;5793063\
    42459813356612761748943 -103 27023646673338368;-322142291679438158406912240571 -103 270236\
    46671241216;563675695516742276979 -76 27023646549639168;-975862883928943259423 -77 2702364\
    6549610496;1099795647910469588523906019657 -102 27023646549606400;-1859785260704822380985 \
    -76 27023646545444864;1030361774272063485505 -77 27023646545416192;22220141617409322931148\
    26264177 -103 27023646545412096;2171936480336879861673 -77 27023646541221888;5503803659759\
    54789379253438087 -103 27023646541217792;-418516900894052352535992091491 -103 270236465370\
    23488;738941091564337406274255128723 -102 27023646532829184;37927574748937 -51 27023589104\
    418816;-57521301629481 -51 27023588970201088;-130651138362529 -52 27023588968103936;150657\
    997030553 -51 27023588966006784;85016149179249 -51 27023588701765632;-64861341248371 -50 2\
    7023588699668480;22432259106725 -49 27023588697571328;-343337540271411 -52 270235886912798\
    72;135889795635925 -49 27023588689182720;1940556449945 -49 27023588567547904;4341160576531\
    81 -51 27023588563353600;282124898362953 -50 27023588554964992;1129060923599781 -52 270235\
    88552867840;-55507374479823 -51 27023588550770688;-9787538957687 -49 27023588500439040;691\
    61071329339 -51 27023588496244736;6931957735759 -50 27023588487856128;18664634426313 -49 2\
    7023588483661824;34369782462031 -52 27023588481564672;42276287743747 -51 27023586956935168\
    \x3b-9567870888813 -51 27023586822750208;-1039257391923699449341 -75 27023586822717440;-17\
    57639155803 -49 27023586820653056;-59207858752266589512806872857 -101 27023586820620288;23\
    93587883926328660279219799321 -103 27023586818523136;3975152751237 -51 27023586554314752;3\
    902542598740398433033 -76 27023586554281984;671574718201 -47 27023586552217600;-1461595746\
    73772265292147432073 -99 27023586552184832;-5617272783254209397283719384467 -103 270235865\
    50087680;-83559687235 -48 27023586543828992;-124332923966323046854295024817 -103 270235865\
    43796224;908726614310664756909010768499 -101 27023586541699072;3753846986969 -49 270235864\
    20097024;-1039335842140384033683 -75 27023586420064256;-20003174819977 -51 270235864159027\
    20;-6471210957442832703891893361309 -103 27023586415869952;1434936538757 -50 2702358640751\
    4112;6393827740275702594377672121979 -103 27023586407481344;-298941187959 -51 270235864054\
    16960;2980154220922504080155040356829 -104 27023586405384192;2695482281733 -51 27023586403\
    319808;936426361668654320119 -74 27023586403287040;53503681800640709706325 -77 27023580514\
    484224;-10836965402854458709079 -76 27023580380266496;5860126851373 -47 27023580378169344;\
    4755647981843 -50 27023580376072192;59606007106817670208293 -77 27023580111831040;15049490\
    41264401808249 -76 27023580109733888;-6653362329572369898155 -76 27023580107636736;4805627\
    342075460823469 -75 27023580101345280;-2647189286847343459087 -77 27023580099248128;-21673\
    415947209452120271 -76 27023579977613312;1694065797786173401513 -75 27023579973419008;2041\
    6293086274144444295 -77 27023579965030400;6821052356314763731839 -76 27023579960836096;191\
    3001944652601225859 -75 27023579910504448;-223990917250075 -51 27023579906310144;983310252\
    008767772781 -77 27023579897921536;26701354237906928375209 -77 27023579893727232;244387977\
    60239 -50 27023579891630080;26109595925475682866257 -77 27023578367000576;-45159079541215 \
    -50 27023578232783360;660673216592647819773370190445 -100 27023578232782848;3324265090521\
    1 -50 27023578230686208;1483685321503370067997 -73 27023578230685696;-11499520394998487087\
    265 -77 27023578228588544;145863031053813 -52 27023577964347904;-4698884070129304105120943\
    207189 -103 27023577964347392;-31253650738145 -51 27023577962250752;-272811072018660250921\
    0505068747 -103 27023577962250240;-109273672085391184651698338079 -103 27023577960153088;-\
    10924341265369 -51 27023577953862144;210730752438876585041976099123 -101 27023577953861632\
    \x3b111814877421673928887508857571 -102 27023577951764480;-74265881527221 -51 270235778301\
    30176;-3742405293070193369110822629153 -103 27023577830129664;73769844693849 -51 270235778\
    25935872;-1800234420388117431798745137549 -102 27023577825935360;28168025685231 -52 270235\
    77817547264;2256666646523761483688085400463 -103 27023577817546752;6970139364901 -50 27023\
    577813352960;1337530450998176303444305067579 -103 27023577813352448;4357581745247 -51 2702\
    3245507039232;-74108241936821 -51 27023245507035136;4709103356825 -51 27023245372821504;-2\
    19131543306617 -51 27023245372817408;-2658057480317 -48 27023245368623104;2337772785153 -5\
    0 27023245238603776;-29584087627225 -51 27023245238599680;-10729729507059 -50 270232452344\
    05376;28061273004233 -51 27023245232308224;36787865655399 -50 27023245230211072;-281227004\
    727597 -50 27023245171490816;145005623168765 -51 27023245167296512;-13078851331451 -51 270\
    23245163106304;-699141254599569 -50 27023245163102208;-221677380662853 -51 270232451610050\
    56;4143755188031 -51 27023245104386048;-38408357130967 -50 27023245104381952;1190247049046\
    7 -51 27023245100191744;-19551267611477 -49 27023245100187648;1073952386033 -51 2702324509\
    5997440;54920673590997 -49 27023245095993344;32273970597501 -51 27023245093896192;-3700398\
    93932227 -52 27023245091799040;25572827541035 -49 27023244970164224;7455295653525 -51 2702\
    3244965969920;7708556539281 -51 27023244963876864;308698777466741 -51 27023244963872768;74\
    0439278673 -50 27023244961779712;-30123453061937 -49 27023244961775616;77441827442971 -48 \
    27023244959678464;273986081896379 -51 27023244957581312;37963358992261 -47 270232449554841\
    60;-46500870610525 -50 27023244953387008;-21759416996389 -50 27023244903055360;-3648484610\
    5951 -51 27023244898861056;-18805878148735 -51 27023244894666752;-44317928050353 -49 27023\
    244892569600;524317449407 -45 27023244890472448;-1067402927063 -45 27023244886278144;19314\
    0881034675 -52 27023244884180992;4357581745247 -51 27023243359555584;3125707943817 -50 270\
    23243359551488;4709103356825 -51 27023243225337856;-35375759108609183707497 -77 2702324322\
    5333760;-423036341592970369368746807839 -104 27023243221139456;2337772785153 -50 270232430\
    91120128;-7877873116629792963947 -77 27023243091116032;850996885015844016775 -77 270232430\
    86954496;50087302996853524864198336841 -98 27023243086921728;850996885015844016775 -77 270\
    23243084857344;3336532878998566625946250436077 -103 27023243084824576;-1607095720140855652\
    85 -74 27023243082727424;5957662012746076810961 -77 27023243024007168;11248657740532890063\
    73 -77 27023243019845632;2051756515183825633147824449215 -103 27023243019812864;7816988120\
    86522829309 -77 27023243015651328;-13078851331451 -51 27023243015622656;-74518585454742878\
    0927377482713 -100 27023243015618560;9585300552535036347 -74 27023243013554176;19897693345\
    23757695739363601179 -103 27023243013521408;4143755188031 -51 27023242956902400;1613063501\
    4167776152407 -77 27023242956898304;11902470490467 -51 27023242952708096;-8047921656326133\
    4773805735659 -100 27023242952704000;-299752747875829328867 -76 27023242948542464;10739523\
    86033 -51 27023242948513792;-4728942287452032275091941236755 -103 27023242948509696;216543\
    863018527605197 -76 27023242946445312;-968399413404219372441219187801 -103 270232429464125\
    44;394658552022575576870779762321 -103 27023242944315392;11569692547398312315821 -76 27023\
    242822680576;-77419238022999940257 -77 27023242818519040;239911261406651229154243631541 -1\
    01 27023242818486272;-676924733774658597991 -77 27023242816421888;7708556539281 -51 270232\
    42816393216;-2845309989475184084009523498925 -103 27023242816389120;740439278673 -50 27023\
    242814296064;-552542895248212199083 -77 27023242814291968;238670598332162123125 -76 270232\
    42812227584;-1410606508327102802031337999727 -102 27023242812194816;319760111393611789997 \
    -77 27023242810130432;1964544619129983116320600246291 -102 27023242810097664;3197601113936\
    11789997 -77 27023242808033280;296813571427352270971201453543 -101 27023242808000512;-2361\
    580244038974851985 -76 27023242805903360;-191875558169887024431 -76 27023236917104640;1543\
    643543989423514679 -77 27023236917100544;-519062325504755818479 -76 27023236782915584;3892\
    4340008556412525 -73 27023236782886912;-51502727681916114215873 -78 27023236782882816;1999\
    1659767745 -51 27023236778688512;-1111457583837177878609 -77 27023236715806720;98931834992\
    591883679 -76 27023236715778048;2011208499477 -48 27023236715774464;-115775189705408871919\
    604083127 -102 27023236715773952;11647725223795 -48 27023236711579648;7399191463579 -50 27\
    023236709482496;-1272846536752738415867 -76 27023236648665088;-10738291833217 -48 27023236\
    644470784;52156648868413 -51 27023236642373632;129917236389215 -51 27023236640276480;15733\
    623534353862335 -76 27023236581588992;95233868121526163477 -77 27023236581560320;114128699\
    14061 -51 27023236581556736;1106763545227980448054540817421 -102 27023236581556224;1726323\
    38296909562793 -77 27023236577394688;-172216258318608279285 -75 27023236577366016;-1312892\
    8134566074600215 -76 27023236577361920;65787326289239701887 -77 27023236575297536;-4178002\
    38110359081571 -77 27023236575268864;-3506574465537 -49 27023236575265280;-408669677696352\
    9180418271436445 -102 27023236575264768;-10409381849266613212865 -77 27023236573167616;134\
    066448428754467331 -77 27023236571103232;-9415498004417 -51 27023236571070976;537060556679\
    552027144681258829 -102 27023236571070464;916886452779087475811 -77 27023236514480128;4982\
    23798374151913189 -77 27023236514451456;18072574049684321360453 -77 27023236514447360;2215\
    18339468521650339 -75 27023236510285824;-168581343073558596423 -77 27023236510257152;-2019\
    732358852150120229 -76 27023236510253056;-8792352214817495867 -72 27023236508188672;-14512\
    813231983100711 -76 27023236508160000;-828443105063021126002002900903 -103 270232365081559\
    04;-11463884098721915867337 -77 27023236506058752;258778459033904829237 -77 27023236503994\
    368;15079109443607345693286383853 -98 27023236503961600;-677569715671067962887 -76 2702323\
    6501897216;3402075247429075634867 -74 27023236501864448;-42968373658803077775 -75 27023236\
    380233728;-2018489994463162777531 -77 27023236380229632;16962051585220178653 -74 270232363\
    76068096;213271556803305037579 -77 27023236376039424;8764749205538959609293 -77 2702323637\
    6035328;163273096898797907657 -74 27023236373970944;218622817198669229643 -77 270232363739\
    42272;17489534863157 -51 27023236373938688;-5174064330517402750782171001367 -103 270232363\
    73938176;15174360695445857257711 -76 27023236371841024;1430583088250739762975 -77 27023236\
    369776640;28971056724895 -51 27023236369744384"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-1021848079803114140366057995405 -103 27023\
    236369743872;51517305837728601497 -74 27023236367679488;-6009248821358543945033 -75 270232\
    36367646720;17843812964875876315223 -76 27023236363452416;283008234328562516991 -76 270232\
    36313153536;-572620347744054145273261347643 -102 27023236313120768;322068275055613 -51 270\
    23236308926464;12572209670855 -51 27023236306829312;13052047472291 -49 27023236304732160;-\
    171037165367578185271 -77 27023236302667776;-618821399880444431387751799709 -102 270232363\
    02635008;1777540373444222771887 -77 27023236300570624;565405786590393089859179945907 -101 \
    27023236300537856;-1151115875063805070509 -77 27023236296376320;-1196555032799225728880330\
    44775 -101 27023236296343552;150844855645349 -51 27023236294246400;-191875558169887024431 \
    -76 27023234769620992;-43449501630910592805189 -77 27023234769616896;38924340008556412525 \
    -73 27023234635403264;-4742944416649 -49 27023234635399680;27505067437 -44 270232346353992\
    32;-112696457601751 -52 27023234635399176;-1037187387953822379879544262655 -100 2702323463\
    5399168;-46467346101197454608913 -77 27023234631204864;98931834992591883679 -76 2702323456\
    8294400;-3005648814137 -48 27023234568290816;-595566097247 -50 27023234568290368;-30696109\
    961049 -52 27023234568290312;-1958449494645109995252139723599 -104 27023234568290304;26802\
    18250825 -51 27023234564096064;-3872497359623 -50 27023234564096008;3218341554279009413440\
    5 -77 27023234564096000;1111142357623 -52 27023234561998912;-579208828128723 -51 270232345\
    61998848;-2602555594580292018963789918889 -103 27023234501181440;-690825279181 -50 2702323\
    4496987200;-153789275427 -48 27023234496987144;-17010409177808500938147 -75 27023234496987\
    136;-8201082517817 -52 27023234494890048;26673040530962202172229 -76 27023234494889984;-23\
    87715961181287357453 -76 27023234492792832;95233868121526163477 -77 27023234434076672;-193\
    2206550873 -51 27023234434073088;93447794863847 -52 27023234434072584;71762202979377918288\
    1219987259 -101 27023234434072576;-172216258318608279285 -75 27023234429882368;28251814271\
    99 -49 27023234429878784;-27548836279123 -52 27023234429878336;15482224948195 -51 27023234\
    429878280;-99440784899744537156848564261 -103 27023234429878272;-417800238110359081571 -7\
    7 27023234427785216;-4848686957897 -51 27023234427781632;1825258452153 -51 270232344277811\
    84;-2383567615583 -50 27023234427781128;7559567582964888215867601393771 -103 2702323442778\
    1120;1016506874943 -50 27023234425683976;1656329681844252476000823592129 -102 270232344256\
    83968;772869059243 -50 27023234423587328;-1515223754829 -48 27023234423586824;-51709480751\
    4081963593025378275 -103 27023234423586816;498223798374151913189 -77 27023234366967808;127\
    626143285 -43 27023234366964224;-1359780266259 -49 27023234366963776;-14292969848499 -49 2\
    7023234366963720;2330601697110535071501952576335 -101 27023234366963712;-16858134307355859\
    6423 -77 27023234362773504;-62895839968677 -52 27023234362769416;9733492949703001222627473\
    17151 -101 27023234362769408;-14512813231983100711 -76 27023234360676352;-912099026627 -4\
    8 27023234360672320;-6799566380199 -50 27023234360672264;1133584717001947584630094717369 -\
    104 27023234360672256;-501112804375 -49 27023234358575168;-1191106046035 -51 2702323435857\
    5112;-1771071529197302354618413611685 -103 27023234358575104;-3512165126291 -50 2702323435\
    6478464;3184104138513 -51 27023234356478016;92907776397315 -52 27023234356477960;374616319\
    4475744947414708455619 -103 27023234356477952;-8010946520941 -51 27023234354380808;3094110\
    32927297585291109487841 -101 27023234354380800;-42968373658803077775 -75 27023234232750080\
    \x3b564239221265583140718828691435 -100 27023234232745984;213271556803305037579 -77 270232\
    34228555776;-34377157350793 -51 27023234228552192;-26710744161467 -52 27023234228551744;16\
    583494343681 -50 27023234228551688;175907934012283593513317796263 -101 27023234228551680;2\
    18622817198669229643 -77 27023234226458624;5611198259039 -49 27023234226455040;98490872051\
    93 -51 27023234226454592;-651823951533 -48 27023234226454536;-7352098015963691782250892008\
    7 -104 27023234226454528;1250471516755809720302972076663 -102 27023234224357376;-569396165\
    297 -49 27023234222260736;-7082642580031 -51 27023234222260232;-15804821673397622979940668\
    95351 -102 27023234222260224;9465537420257 -51 27023234220163584;2176191499497 -49 2702323\
    4220163136;1422996489779 -47 27023234220163080;-1623992278629287273563052208925 -103 27023\
    234220163072;368723134387773358717116469455 -103 27023234215968768;22908636823461 -51 2702\
    3232622133248;33004808635599 -49 27023232487915520;13043835236845 -48 27023232483721216;16\
    8852148625055 -51 27023232353697792;236680071834169 -51 27023232349503488;135830593464645\
    3 -52 27023232347406336;32236364765417 -50 27023232345309184;-125620447873411 -51 27023232\
    286588928;-282656013135363 -51 27023232282394624;22995739531937 -50 27023232278200320;2470\
    45130855715 -52 27023232276103168;-19422086571767 -47 27023232219480064;-221538465551 -46 \
    27023232215285760;164518828325809 -51 27023232211091456;37547542899931 -49 270232322089943\
    04;82163898019619 -51 27023232206897152;-6602189400981 -48 27023232018153472;-305604502947\
    59 -51 27023232013959168;502064555725059 -51 27023232009764864;202181631191437 -51 2702323\
    2007667712;-18397287007413 -50 27023232005570560;71658074222331 -50 27023231999279104;-180\
    58054173297 -49 27023230340431872;199148756649329 -51 27023230336237568;8132231817691 -49 \
    27023230206214144;-102938681065465 -51 27023230202019840;1658356209444761 -52 270232301999\
    22688;-102680050477087 -51 27023230197825536;113358363717465 -50 27023230139105280;-153984\
    210364077 -51 27023230134910976;-1348098525551109 -51 27023230130716672;179281914310579 -5\
    1 27023230128619520;-94618985880125 -51 27023230071996416"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 9576).take 372) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows).drop 360).take 372 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 360 372 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h

private theorem rightWindowLength3 :
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice003.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 1305).take 303) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0047Slice003.rows).drop 281).take 303 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 281 303 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength2
      EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020.rightWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 675
    (certificateNumeral% "305753915564968644889367915393353598285318137532875160481629499740837\
    0634388051144433525771338723546999835856155451521550977164584919231153328522771702603339\
    1461884712426825162933816174319112461272331947578370681897842119390871803047449067293490\
    8440484859214470793354605505117602113423446")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 9576).take 372)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 1305).take 303) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice021



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "286594042674885 -51 27023230067802112\
    \x3b-150920170663973 -51 27023230063607808;-700325432350085 -51 27023230061510656;38038206\
    8950593 -51 27023230059413504;3723996977565 -50 27023228327165952;100464302481385 -49 2702\
    3227991621632;629675307172205 -51 27023227987427328;-9468944137799 -49 27023227981135872;5\
    1661051866113 -50 27023227790295040;24109287381013 -48 27023227786100736;-62022134141657 -\
    51 27023227784003584;8453394214147 -48 27023227781906432;-637437833223 -51 270232277798092\
    80;69496778261871 -50 27023227775614976;-18976872304459 -50 27023227773517824;716029085102\
    79 -51 27023227723186176;-5747007021961 -49 27023227712700416;3428141120059 -47 2702322770\
    6408960;-9359659582565 -50 27023227704311808;-2050371278475 -48 27023226179682304;-3365713\
    21628663 -51 27023225844137984;244217820281481 -50 27023225839943680;-176056773560895 -51 \
    27023225833652224;162342711956751 -50 27023225642811392;152316131327563 -51 27023225638617\
    088;-11101176443365 -47 27023225636519936;137041595774367 -51 27023225634422784;3250525505\
    87123 -51 27023225632325632;-618538426434353 -51 27023225628131328;421634778239711 -51 270\
    23225626034176;1013346647719 -50 27023107933864448;-14807073149638471792217 -78 2702310793\
    3863936;-3004045155919 -50 27023107929670144;6071654168771773484847 -77 27023107929669632;\
    6552382117511 -51 27023107795452416;-5862522621158626282475 -75 27023107795451904;33043291\
    855641 -51 27023107791257600;-9387328277790385337761 -78 27023107728343040;-22910713953950\
    947999819 -76 27023107724148736;325592954367997 -50 27023107722051584;1209100506829 -49 27\
    023107598320128;-36115249366551371403171 -78 27023107598319616;95935638215 -47 27023107594\
    125824;-65648101258523424838033 -78 27023107594125312;-2117259700229 -51 27023107589931520\
    \x3b1464713274553314631531 -74 27023107589931008;112320453537535 -51 27023107587833856;-18\
    1146409944643 -50 27023107585736704;30813551691059 -48 27023107583639552;-6732075701181985\
    783601 -76 27023107464101888;114138132997654956077 -77 27023107459907584;-6667117945192871\
    053523 -77 27023107455713280;-120081925589569 -49 27023107453616128;103095889367229 -51 27\
    023107451518976;9116742230823 -49 27023107449421824;-16023707231943 -46 27023107447324672;\
    421098464235211 -51 27023107445227520;-11712843953902254779023087606951 -103 2702310377311\
    4368;-519062325504755818479 -76 27023103638929408;1013346647719 -50 27023103638897152;4721\
    60671547930485116894554919 -102 27023103638896640;-3004045155919 -50 27023103634702848;-98\
    25926893773230289105 -77 27023103634702336;-1111457583837177878609 -77 27023103504711680;2\
    011208499477 -48 27023103504678976;301935625195743407778744752619 -99 27023103504678912;65\
    52382117511 -51 27023103500485120;-3937944063010682020471 -77 27023103500484608;-749511590\
    1594635452301 -75 27023103496290304;15733623534353862335 -76 27023103437602816;11412869914\
    061 -51 27023103437570112;4822933037280508208080052595317 -102 27023103437570048;172632338\
    296909562793 -77 27023103433408512;16105690671271478140876751694597 7098843361278084648381\
    5379501056 27023103433375744;65787326289239701887 -77 27023103429214208;-3506574465537 -4\
    9 27023103429181504;-6365239297605300184721841907151 -103 27023103429181440;13406644842875\
    4467331 -77 27023103427117056;-9415498004417 -51 27023103427084352;-2568304734636026374697\
    60308187 -101 27023103427084288;916886452779087475811 -77 27023103370493952;40957966168708\
    6863387593323787 -102 27023103370461184;221518339468521650339 -75 27023103366299648;-58964\
    83107346411340516465428497 70988433612780846483815379501056 27023103366266880;-87923522148\
    17495867 -72 27023103362105344;94639850708493460767896970221 -99 27023103362072576;2587784\
    59033904829237 -77 27023103360008192;709844069240628536053974988737 -102 27023103359975424\
    \x3b-677569715671067962887 -76 27023103357911040;-16856090278033175188247 -77 270231033578\
    78272;1209100506829 -49 27023103303352832;6216242109467485581275094810725 -103 27023103303\
    352320;16962051585220178653 -74 27023103299190784;95935638215 -47 27023103299158528;350476\
    5568217907958679309546969 -104 27023103299158016;163273096898797907657 -74 270231032949964\
    80;-2117259700229 -51 27023103294964224;17489534863157 -51 27023103294963776;-382095154924\
    5350772796226266195 -102 27023103294963712;1430583088250739762975 -77 27023103292899328;28\
    971056724895 -51 27023103292866624;-1091416984952454920613778332241 -103 27023103292866560\
    \x3b51517305837728601497 -74 27023103290802176;3637263097962355342525433601389 -103 270231\
    03290769408;2393639633217040453093303784645 -103 27023103288672256;283008234328562516991 -\
    76 27023103169167360;-1110165481406414384456115266447 -103 27023103169134592;-219741276237\
    1010141847 -74 27023103164940288;9935550258496981724691 -77 27023103160745984;-17103716536\
    7578185271 -77 27023103158681600;-1354053279296928986653294750221 -103 27023103158648832;1\
    777540373444222771887 -77 27023103156584448;243797626104764600702476251113 -101 2702310315\
    6551680;-1151115875063805070509 -77 27023103154487296;48297054326979295226079977029 -102 2\
    7023103154454528;1482001502483543119787 -74 27023103150260224;-83969558983247 -52 27023101\
    491413000;-480695131550304099299063911619 -103 27023101491412992;2050780363734756268201731\
    871671 -103 27023101487218688;-30696109961049 -52 27023101353001024;-3005648814137 -48 270\
    23101353000968;-4446594057454263027299534904549 -104 27023101353000960;3195823766643854278\
    53 -71 27023101348806656;62662927444685 -52 27023101285892160;-1932206550873 -51 270231012\
    85892104;-2510645450939568075751973310799 17747108403195211620953844875264 270231012858920\
    96;-4848686957897 -51 27023101281697800;4758933099341573896076715788141 -103 2702310128169\
    7792;772869059243 -50 27023101279600648;-39009517504025667789655931665 -99 270231012796006\
    40;-62895839968677 -52 27023101155868736;-13470883177942963131020840304211 354942168063904\
    23241907689750528 27023101155868672;-32893745129281 -51 27023101151674432;45576055876103 -\
    51 27023101151674376;7329857338533681142696075539263 -104 27023101151674368;-138314973683 \
    -51 27023101147480128;-651823951533 -48 27023101147480072;-233201764565743876201626285677 \
    -99 27023101147480064;72147889893709 -52 27023101145382976;-619526849057 -50 2702310114538\
    2920;61823564642885112461261776593 -98 27023101145382912;4900782500405 -50 270231011432857\
    68;-962954791863960170951839815121 -102 27023101143285760;-8010946520941 -51 2702310114118\
    8672;1096873090354212824179409524173 -103 27023101141188608;41262534693917 -51 27023090888\
    212480;1272310631975124343041 -77 27023090753995264;-786940464780763710128031834339 -104 2\
    7023090753994752;-170500699653190258189 -77 27023090749800960;-214742726033342182707265273\
    1839 -103 27023090749800448;-187898219927689 -51 27023090619777024;563675695516742276979 -\
    76 27023090615583232;116785261503730766317232354587 -99 27023090615582720;18220518256469 -\
    50 27023090611388416;-148191026705646157029 -73 27023090552668672;-18765452717710555328779\
    056090485 -104 27023090552668160;193811176715368439215 -74 27023090548474368;-156530850607\
    5261144200151415 -101 27023090548473856;-428261672788064839977 -74 27023090544280064;78341\
    8841387856262266727145985 -101 27023090544279552;6899141772634663386599 -75 27023090542182\
    400;-23296926953261347165 -77 27023090418450944;-1554952965217559347288070730481 -103 2702\
    3090418450432;-220913799140928025631 -77 27023090414256640;374221467555653731789620507640\
    5 -103 27023090414256128;-146738569552563021077 -76 27023090410062336;97423684190958030066\
    353700771 -100 27023090410061824;96387657404283251006633 -77 27023090407964672;50902251720\
    96133313987 -74 27023090403770368;-20449823793809 -48 27023090351341568;-48071152945590019\
    71943 -77 27023090347147264;-15472671243139 -51 27023090342952960;-2432296875129755971257 \
    -75 27023090340855808;10931598463777328577783 -77 27023090336661504;-6522041286851 -49 270\
    23090334564352;1030361774272063485505 -77 27023090284233216;27504962587818647253106797633\
    9 -103 27023090284232704;-975862883928943259423 -77 27023090280038912;-1643831216197648712\
    57148796273 -100 27023090280038400;2171936480336879861673 -77 27023090275844608;-199453838\
    5408323661399111458741 -103 27023090275844096;2710146499295602647361 -73 27023090273746944\
    \x3b177635929954885970895 -70 27023090269552640;392582481814521581073 -71 2702309026745548\
    8;21249035162253209062681 -76 27023090265358336;886825674235 -49 27023088740728832;-125846\
    041337937 -51 27023088606511104;41244128668119 -51 27023088602316800;20884730526347 -47 27\
    023088472293376;176999716624639 -50 27023088468099072;-85869423310173 -51 2702308846390476\
    8;-884750917780801 -51 27023088405184512;877720833674585 -51 27023088400990208;-1696670114\
    95521 -51 27023088396795904;-20951630712889 -51 27023088394698752;44767129344335 -50 27023\
    088270966784;-931634027768293 -51 27023088266772480;-529945537617 -47 27023088262578176;27\
    6903961691011 -51 27023088260481024;144036267349755 -51 27023088256286720;105621045215055 \
    -49 27023088203857920;271882127101457 -51 27023088199663616;-687807116655 -51 270230881954\
    69312;-389020116255853 -50 27023088193372160;-17204359047143 -51 27023088189177856;1745653\
    58969837 -51 27023088187080704;614098558732130974523378601153 -103 27023086593245184;-1481\
    91026705646157029 -73 27023086257701376;1272310631975124343041 -77 27023086257700928;-6534\
    536884829121499124338454263 -103 27023086257700864;193811176715368439215 -74 2702308625350\
    6624;-75759202341437514674318221381 -103 27023086253506560;-170500699653190258189 -77 2702\
    3086247215168;-1534945925479140111690739816745 -103 27023086247215104;-2329692695326134716\
    5 -77 27023086123483648;-673525943622195048813946670773 -102 27023086123483136;-2209137991\
    40928025631 -77 27023086119289344;-428261672788064839977 -74 27023086119288896;19370075513\
    51321013163013662917 -102 27023086119288832;-146738569552563021077 -76 27023086115094592;1\
    119938772028112759853778284149 -103 27023086115094528;563675695516742276979 -76 2702308611\
    2997440;123802221917046377689986646809 -103 27023086112997376;8035518149600618259996771624\
    5 -103 27023086108803072;1030361774272063485505 -77 27023085989265472;94755315426958323526\
    476323437 -100 27023085989265408;-975862883928943259423 -77 27023085978779712;564803507063\
    584569800732262453 -102 27023085978779648;2171936480336879861673 -77 27023085974585408;-22\
    1793761686454302494046348935 -103 27023085974585344;717973276523697539504607935001 -103 27\
    023085970391040;20413593370527 -51 27023084445761536;-378153103103955 -51 2702308411021721\
    6;751539202101021 -51 27023084106022912;83929894070205 -50 27023083975999488;-162161177200\
    07 -46 27023083971805184;23769937850391 -51 27023083967610880;22733475786591 -49 270230839\
    65513728;-23379923164493 -51 27023083961319424;-864725045719455 -51 27023081958539264;-569\
    51775074957 -51 27023081952247808;-68797586446253 -50 27023081694298112;-41595751103151 -4\
    8 27023081683812352;-14822663263353 -48 27023081677520896;21065590008775 -50 2702308167542\
    3744;23886055615425 -51 27023039214387200;17494760119871 -50 27023039210192896;45521911073\
    75 -49 27023039008866304;160928986061185 -50 27023039002574848;-2497632068901 -47 27023038\
    744625152;2873333094409 -48 27023038740430848;72981921059915 -51 27023038734139392;-142091\
    707878225 -52 27023038732042240;-155047122355007 -51 27023038727847936;58692067504853 -50 \
    27023038725750784;42276287743747 -51 27023022168735744;-39410008364159168840697 -77 270230\
    22034518016;8274536772576139673291835171603 -104 27023022030323712;3536775940417049197191 \
    -76 27023021833191424;-535060442745069179051287138569 -103 27023021828997120;2507338435249\
    40423165523499565 -104 27023021822705664;4484547046765414252345 -77 27023021631864832;-533\
    28627334853864648601731339 -99 27023021627670528;-150840789808879443181980286471 -102 2702\
    3021621379072;-118484315306842756630388426189 -103 27023021617184768;-54669847652372473758\
    1 -77 27023021615087616;4332563000532531107813 -75 27023021564755968;-10042086863644457455\
    79647529959 -101 27023021560561664;-104787177189946149263930110571 -102 27023021554270208;\
    789083397747070355547959832275 -101 27023021547978752;861574002156881952957884604525 -102 \
    27023021545881600;-592739273796808310310701919505 -101 27023013444583424;26109595925475682\
    866257 -77 27023013440389120;72822971717596542073917058767 -103 27023013239062528;-2785407\
    4255678448381424597777 -99 27023013232771072;-365556353791217509294814728665 -102 27023012\
    974821376;-719982715126343897459845952607 -102 27023012970627072;1279296124766688950462128\
    2415 -97 27023012964335616;-644181032656706891457807178691 -103 27023012958044160;58932313\
    4914185501299489573737 -102 27023012955947008;-28819006222677 -51 27022970354401280;443372\
    400755289 -52 27022970352304128;-2547741926737 -48 27022970218086400;76994320017067 -52 27\
    022970215989248;-37431089437853 -49 27022970213892096;36909347571459 -50 27022970025148416\
    \x3b-86517183204933 -50 27022970016759808;23536424914761 -48 27022970012565504;21702517271\
    6039 -51 27022970008371200;52178274992991 -50 27022970006274048;-577841501401077121767 -7\
    7 27022961837899776;-318271654355030844483842746807 -102 27022961837867008;185308762694396\
    0126191 -73 27022961831575552;628203638192505875261 -75 27022961764466688;95650449386243 -\
    52 27022961762369536;402117628290020424731 -77 27022961630281728;1261850820670430146351789\
    159225 -103 27022961630248960;2244761778596129687689 -77 27022961628151808;152179427939829\
    284435 -76 27022961626087424;66699679434793802481251827949 -98 27022961626054656;134066448\
    428754467331 -77 27022961623990272;1030231175894932973291910299469 -102 27022961623957504;\
    1109556564732181283267 -77 27022961435246592;-4691491961497418602059852732557 -103 2702296\
    1435213824;24857721040681867569333 -77 27022961428922368;521163686019202266197 -76 2702296\
    1426825216;130734484569650248067 -74 27022961422663680;-2427184437396347348756260369659 -1\
    03 27022961422630912;-361410491116338187115 -77 27022961418469376;-25373256036476000910193\
    3127975 -101 27022961418436608;11457681099900415861271 -76 27022961416339456;8427092138923\
    5 -51 27022957744226304;5953351520693399634689 -75 27022957475790848;304075579281412566332\
    2160261783 -104 27022957469499392;1207934019645544470581 -77 27022957467402240;-1863780085\
    4660481482383 -77 27022957341573120;-1557950422521485824046351065753 -102 2702295733318451\
    2;1671438250842634521730042810755 -102 27022957331087360;623626416607274403376636821133 -1\
    04 27022957328990208;-9489112116795968924297 -77 27022957140246528;17188639528499223009626\
    41980305 -103 27022957131857920;-603474593041278048872133721923 -102 27022957127663616;951\
    64603765135487894759309877 -99 27022957121372160;-11972927641292140214515 -77 270226952080\
    58880;-9186865178905709619551 -77 27022695205961728;3924087394946436427283 -75 27022695199\
    670272;18223851235274612770547 -77 27022695197573120;220656063750912078529 -75 27022695130\
    464256;45248542990777 -52 27022695128367104;-221517547312298487322967285949 -103 270226930\
    60575232;9335602399191730885896144555 -100 27022693058478080;67385997187973202549491218355\
    1 -103 27022693052186624;1402938934494398844757824951435 -104 27022693050089472;-185542173\
    81475 -51 27022145720680448;87653162134731 -51 27022145718583296;-2274646717314175868411 -\
    72 27022145651474432;2040767740947155177745 -74 27022145649377280;1991828971290138820877 -\
    73 27022145452244992;-8946919001809546760753 -76 27022145450147840;5129576095195654696027\
    7 -77 27022145448050688;10973554539204022212563 -76 27022145443856384;32392815379476010102\
    781 -77 27022145441759232;-4941393417513 -47 27022145383038976;516765007342516070969 -76 2\
    7022145380941824;7052398515860940162709 -76 27022145374650368;133690836177557 -52 27022145\
    372553216;850996885015844016775 -77 27022143573229568;1642111606969603541412242909137 -10\
    2 27022143573196800;462403565231172551230031452355 -104 27022143571099648;9532822930699059\
    17841 -77 27022143504023552;-161584838407760146481145050143 -100 27022143503990784;9585300\
    552535036347 -75 27022143501926400;19080570044461384630528537457 -99 27022143501893632;-67\
    6924733774658597991 -77 27022143304794112;-1878518778308708997027843140755 -102 2702214330\
    4761344;-114015818486411317860115515951 -103 27022143302664192;227607230675344864161 -76 2\
    7022143300599808;928289519309316101950002853897 -102 27022143300567040;3197601113936117899\
    97 -77 27022143296405504;2653507240852672525633280576149 -103 27022143296372736;2106468988\
    80323283585928479715 -101 27022143294275584;-1005200511509911 -51 27022128475799552;-27161\
    952825361 -50 27022128469508096;-652337663780259 -51 27022128274472960;-34880446549985 -5\
    1 27022128272375808;-235812521555549 -51 27022128270278656;-353619773571103 -51 2702212826\
    8181504;473426067813 -50 27022128263987200;176163611233073 -51 27022128261890048;-99456510\
    407335 -51 27022128201072640;-92925078284143 -50 27022128194781184;3640808258431 -48 27022\
    128192684032;-352204933505987608443136773005 -101 27022126328315904;-168358995205550675162\
    9 -76 27022126322024448;-5213873291506964423102369559147 -103 27022126126989312;-135084633\
    3923382676573920720903 -103 27022126124892160;-1501760368121483124138733166761 -103 270221\
    26122795008;8532151830673189552428552176563 -103 27022126120697856;85089994056440736306013\
    815649 -103 27022126116503552;1168222571424166771977249512317 -103 27022126114406400"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-6582\
    6658296817 -51 27021870842773504;41039320129719 -49 27021870840676352;81014355744780820395\
    61 -77 27021870706458624;38986556739633824971493 -77 27021870704361472;2219738573663732329\
    6201 -76 27021870702264320;10371348566164531061271 -77 27021870574338048;-1695992660735087\
    778261 -76 27021870572240896;3761667621819119970595 -77 27021870568046592;1356001794403128\
    3282203 -77 27021870565949440;2531631492741338605647 -73 27021870563852288;-13392066731251\
    1 -51 27021870505132032;14697492782075294008309 -77 27021870500937728;-1669631378933973120\
    3915 -76 27021870496743424;65288799808615 -50 27021870494646272;-577841501401077121767 -7\
    7 27021868695322624;1456311038593079119028586705585 -102 27021868695289856;246968611482006\
    770266753787265 -100 27021868693192704;402117628290020424731 -77 27021868559007744;1058358\
    801986042708490165971561 -102 27021868558974976;152179427939829284435 -76 2702186855691059\
    2;2550363710689301814846214862619 -104 27021868556877824;134066448428754467331 -77 2702186\
    8554813440;-547292652667629826271445051461 -103 27021868554780672;1109556564732181283267 -\
    77 27021868426887168;-1173312673581430497328753478417 -101 27021868426854400;-866542861202\
    457056740622167375 -102 27021868424757248;130734484569650248067 -74 27021868420595712;-114\
    668491114772674039224226057 -100 27021868420562944;-361410491116338187115 -77 270218684184\
    98560;145673854079154260494884885881 -102 27021868418465792;210785012686632996854285371170\
    3 -102 27021868416368640;8819109489247782489603 -77 27021862319947776;11918853593350599923\
    997 -77 27021862252838912;20562746845557 -49 27021862250741760;-17313778898171075754391 -7\
    7 27021862118621184;2400170904207030112637 -73 27021862116524032;52180299796322579149877 -\
    77 27021862114426880;3966271648121006007671 -75 27021862112329728;-1572099383777812201126\
    5 -75 27021861984403456;53939934868763 -51 27021861982306304;-8386161440771274609697 -76 2\
    7021861978112000;-13474535377397 -50 27021861973917696;29602382247976690705823 -77 2702186\
    1917294592;2145461649770342848113 -76 27021861915197440;3442668844260496645993 -76 2702186\
    1911003136;-2780920030898082577213 -77 27021861906808832;6404279103351203119537 -75 270218\
    61904711680;179281914310579 -51 27021860172464128;-20907107827211809593147 -77 27021860105\
    355264;4303193975770788765977 -75 27021860103258112;2471706583672258572105 -76 27021859971\
    137536;-19671003328246965966247 -76 27021859969040384;24966721444589202802073 -76 27021859\
    966943232;-807313476600392131387 -75 27021859964846080;-27496398327932961851063 -77 270218\
    59836919808;28387825667911149980951 -77 27021859834822656;-5997895016597863001635 -75 2702\
    1859830628352;199191748246563418439 -71 27021859826434048;-269351448727723594303652124903 \
    -101 27021857821556736;-632331407749904742129414174581 -104 27021857819459584;567920898011\
    1651983955676557 -104 27021857817362432;149968938436896920491015463137 -102 27021857616035\
    840;442001823109422167972343671441 -102 27021857609744384;25337825452351 -51 2702173340172\
    2880;11229802923690682070717 -77 27021733200396288;1210964610636047917212420368429 -103 27\
    021733196201984;2041720630485696523902115995171 -103 27021733194104832;-194145773198189246\
    6855 -77 27021733066178560;36090927452754786145605693613 -101 27021733059887104;-324601671\
    7011341897455345717727 -104 27021733057789952;9077605812211834949107 -76 27021733055692800\
    \x3b3912875754570343524026595533587 -104 27021729106755584;-52658275380475710042649698319 \
    -102 27021728905428992;352740318585186367809177244687 -102 27021728901234688;1036215842055\
    270209158947273223 -104 27021728899137536;-893627950289636687271021568467 -103 27021728771\
    211264;-1100286342704600259643637142277 -102 27021728764919808;813255599683824447841707745\
    805 -102 27021728760725504;-993135724897314726856711306269 -104 27021664338313216;51602149\
    4420298259454218296867 -103 27021664336216064;216318970936487 -51 22520195027304456;-77181\
    641487355 -51 22520195027304449;-5095184005921 -51 22520195027304448;96322310528219 -51 22\
    520195014725632;-4889993837473 -49 22520195014721600;334161841913189 -52 22520195014721537\
    \x3b28700081081819 -51 22520195014721536;-2840301771283 -52 22520195012624896;-84277678079\
    63 -49 22520195012624385;-8237876976159 -48 22520195012624384;180861353982735 -51 22519095\
    647797760;-579122590645507 -51 22519095647797312;109648029038509 -51 22519095647797249;-48\
    0788379815965 -51 22519095647797248;14156863014781 -47 22519095645700608;191398006631247 -\
    52 22519095645700160;258239270482895 -51 22519095645700104;16140218380523 -49 225190956457\
    00097;16857733504525 -47 22519095645700096;14201028764203 -50 22519095641509888;1448773980\
    59913 -52 22519095641505856;-61982715007239 -51 22519095641505793;-17054470902003 -50 2251\
    9095641505792;29993150905307 -52 22519095639412736;-60967098573 -42 22519095639408704;1327\
    4869110131 -51 22519095639408648;-45630554921877 -50 22519095639408641;-163670814451231 -5\
    1 22519095639408640;18141120157799 -48 22519095515677184;-208806036775631 -51 225190955156\
    76736;-666783194671 -48 22519095515676680;-468701974081451 -51 22519095515676673;-16335043\
    0024887 -51 22519095515676672;304799443906945 -51 22519095505195008;92534101558801 -51 225\
    19095505191424;64446259518891 -49 22519095505190976;-5368728140905 -49 22519095505190920;1\
    78796809880837 -50 22519095505190913;326306363877243 -51 22519095505190912;43835638717827 \
    -52 22519095503097856;75966457663727 -51 22519095503093824;417528284743 -49 22519095503093\
    761;-21614695705355 -50 22519095503093760;137649163046543 -52 22519095500997120;6682729343\
    4419 -51 22519095500996672;91109498633925 -51 22519095500996609;79240910958773 -50 2251909\
    5500996608;-329561227330901 -51 22519061493583872;-14262745931269 -48 22519061493579777;-3\
    3582210427698534733491 -77 22519061493579776;170094967183649 -52 22519061489389568;4630381\
    072809 -50 22519061489385984"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 9948).take 187) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows).drop 220).take 187 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 220 187 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 1608).take 415) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047Slice003.rows).drop 72).take 415 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 72 415 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020.rightWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 602
    (certificateNumeral% "372492710369678705506674774107358412172415924592016749053243396273281\
    1885747771006599403522249815292768262123853649466806206058642768416672328599498304213429\
    3031218179056194065884994472088086673531455276959906691091882276752590655100490017284642\
    13")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 9948).take 187)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 1608).take 415) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice022



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "6068015230009 -51 22519061489385536;7\
    4339747402439 -50 22519061489385473;18249262844841819615469 -76 22519061489385472;79368024\
    941207 -50 22519061487292416;74547584652599 -50 22519061487288328;-37840464959807 -50 2251\
    9061487288321;23556142364253023691923 -77 22519061487288320;-51719326440759 -50 2251906115\
    5942400;327603875387 -51 22519061155938816;15011203247811 -50 22519061155938368;2822737461\
    5167 -49 22519061155938312;-224892769743353 -49 22519061155938305;-2987510734649366829103 \
    -75 22519061155938304;179979178739761 -51 22519061151748096;54042097855579 -48 22519061151\
    744512;-4126190377321 -51 22519061151744064;333426642201139 -51 22519061151744008;51902759\
    947317 -49 22519061151744001;2001491287035490850037 -73 22519061151744000;228402357246645 \
    -51 22519061145456640;12313716605609 -49 22519061145452552;126026229403837 -50 22519061145\
    452545;24398393805027 -49 22519061145452544;-8372131335445 -52 22519061143359488;-38807853\
    333797 -49 22519061143355456;-60505514845963 -51 22519061143355393;-66793063382679 -50 225\
    19061143355392;31996819556381 -52 22519061141262336;89749614937863 -51 22519061141258752;-\
    3415673399051 -46 22519061141258304;-17086354935877 -51 22519061141258241;-59233422451927 \
    -51 22519061141258240;3101146792531 -48 22518546229629440;53367253690443 -51 2251854622962\
    5344;72511164985913 -52 22518546229624848;-15506593316817 -51 22518546229624840;-967276597\
    6839 -50 22518546229624833;163874860980369 -52 22518546229624832;-10781724785495 -51 22518\
    545961193984;3647595838489 -45 22518545961193472;-215827901667253 -50 22518545961189888;-2\
    4442971446569 -51 22518545961189392;267933127435753 -51 22518545961189384;68732279083869 -\
    51 22518545961189377;54908243625071 -50 22518545961189376;22885221083167 -52 2251854595909\
    6832;24075537389735 -51 22518545959092736;68299967374111 -52 22518545959092240;71950259246\
    03 -50 22518545959092232;-9246463038337 -50 22518545959092225;244542282128871 -52 22518545\
    959092224;-30088894194993 -52 22518545952804864;-82086080822887 -52 22518545952801280;-429\
    93748283107 -50 22518545952800776;28763952073979 -52 22518545952800769;-129712889775423 -4\
    9 22518545952800768;2713147451659 -50 22518545826976256;4825172290617 -51 2251854582697574\
    4;229412001343915 -51 22518545826972160;9856110863791 -51 22518545826971776;3108741220635\
    1 -51 22518545826971712;4282775512785 -51 22518545826971664;13678259086553 -51 22518545826\
    971656;6031601445261 -50 22518545826971649;550089887781923 -51 22518545826971648;109543895\
    057 -49 22518545824879104;42956828058379 -50 22518545824878592;-4922709757435 -45 22518545\
    824875008;-16156045840551 -51 22518545824874624;11804310539197 -48 22518545824874560;-2082\
    7608744343 -51 22518545824874512;-37908121152405 -47 22518545824874504;-94596993301043 -5\
    0 22518545824874497;-21414822249271 -48 22518545824874496;-435580816028295 -51 22518545822\
    777856;186191281027 -50 22518545822777360;-12681667054133 -48 22518545822777352;-214104420\
    280815 -50 22518545822777345;-265008382068235 -50 22518545822777344;180992169679 -44 22518\
    545820684800;4873437259581 -46 22518545820680704;60080518511365 -52 22518545820680320;2135\
    7495222703 -50 22518545820680256;28516199711227 -51 22518545820680208;-16870267837691 -51 \
    22518545820680200;-104899071578689 -51 22518545820680193;-189484389039005 -51 225185458206\
    80192;479144011608301 -51 22518545818587136;287084382688297 -51 22518545818583552;42755908\
    897751 -49 22518545818583104;207761155762419 -50 22518545818583048;31748612630411 -50 2251\
    8545818583041;829276257115473 -51 22518545818583040;194839983750037 -52 22518545816489984;\
    135765976776815 -51 22518545816486400;-57243741612767 -51 22518545816485896;18540545704271\
    9 -50 22518545816485889;61874650260569 -50 22518545816485888;74438096121687 -51 2251854581\
    4392832;63405899174533 -50 22518545814389248;175490433028013 -51 22518545814388800;3890955\
    4698717 -49 22518545814388744;39512418809889 -49 22518545814388737;501546814268243 -51 225\
    18545814388736;-51740730544919 -50 22518545759863296;-11095197299851 -48 22518545759862792\
    \x3b-45679555045515 -51 22518545759862785;-30524679004779 -51 22518545759862784;7703909056\
    4463 -51 22518545751478272;-41972339133341 -50 22518545751474688;168469929115901 -51 22518\
    545751474184;-39958926623075 -51 22518545751474177;-72739243309777 -49 22518545751474176;6\
    013465329275 -49 22518545747283968;198725742875935 -51 22518545747280384;-8043923618055 -5\
    1 22518545747279936;-66680785899939 -50 22518545747279880;-10824501520755 -51 225185457472\
    79873;325080558060967 -51 22518545747279872;222460099199665 -52 22518545745183232;74348881\
    691799 -51 22518545745182728;3375508475859 -48 22518545745182721;67144772767381 -50 225185\
    45745182720;3101146792531 -48 22518544082145792;-28095219896181 -51 22518544082141696;7251\
    1164985913 -52 22518544082141200;-39127716215823 -51 22518544082141192;4630488834323 -51 2\
    2518544082141185;54845998225773 -52 22518544082141184;-10781724785495 -51 2251854381371033\
    6;-23507652824785 -49 22518543813709824;-155334527803479 -50 22518543813706240;-2444297144\
    6569 -51 22518543813705744;114673736316361 -50 22518543813705736;28624467685565 -48 225185\
    43813705729;-10533065282208518821133 -75 22518543813705728;22885221083167 -52 225185438116\
    13184;10154775685363 -51 22518543811609088;68299967374111 -52 22518543811608592;3820477409\
    1095 -50 22518543811608584;67491036544571 -51 22518543811608577;-6180586831360865164583 -7\
    7 22518543811608576;70081194064759 -51 22518543805321216;-83692210840051 -52 2251854380531\
    7632;369394063813015 -51 22518543805317128;54492266635559 -49 22518543805317121;2199589556\
    2483225081345 -76 22518543805317120;2713147451659 -50 22518543679492608;-7532843135347 -4\
    9 22518543679492096;43621808095161 -48 22518543679488512;9856110863791 -51 225185436794881\
    28;-47533030937011 -50 22518543679488064;4282775512785 -51 22518543679488016;-630664958137\
    77 -51 22518543679488008;29398695963953 -50 22518543679488001;-4865639389530040805193 -75 \
    22518543679488000;109543895057 -49 22518543677395456;66832988926481 -51 22518543677394944;\
    -63830466216881 -49 22518543677391360;-16156045840551 -51 22518543677390976;-1442480748054\
    07 -51 22518543677390912;-20827608744343 -51 22518543677390864;-87548437003305 -48 2251854\
    3677390856;-340277560653245 -51 22518543677390849;-4851040188909874452093 -74 225185436773\
    90848;122746507127257 -51 22518543675294208;186191281027 -50 22518543675293712;-2893729066\
    04505 -51 22518543675293704;-224484525275719 -50 22518543675293697;9903121694819669445135 \
    -77 22518543675293696;180992169679 -44 22518543673201152;-19322893924523 -51 2251854367319\
    7056;60080518511365 -52 22518543673196672;-111062401131673 -51 22518543673196608;285161997\
    11227 -51 22518543673196560;-21185037575653 -50 22518543673196552;37404685290823 -51 22518\
    543673196545;6936157742977652666693 -77 22518543673196544;492991157846331 -51 225185436711\
    03488;-184349915683341 -51 22518543671099904;23117550432937 -50 22518543671099456;12670197\
    8789523 -49 22518543671099400;184694088099159 -51 22518543671099393;4116059764392093173843\
    3 -76 22518543671099392;66281500856717 -49 22518543669006336;8242429731037 -52 22518543669\
    002752;33687791083843 -51 22518543669002248;130436076816265 -51 22518543669002241;22179731\
    40935258186279 -76 22518543669002240;76018732099721 -51 22518543666909184;-1774679818963 -\
    50 22518543666905600;-11548832179527 -51 22518543666905152;97498422583273 -50 225185436669\
    05096;136525684047801 -51 22518543666905089;47454070421997556401005 -77 22518543666905088;\
    -2707675131211 -50 22518477443043392;-36801127309707864559961 -77 22518477443043328;-27170\
    543881699 -51 22518477443039360;-91654464686361444212617 -78 22518477443039296;45546770505\
    41 -51 22518477443039241;-42711192478588582777511 -78 22518477443039233;-46934294333656680\
    247049 -77 22518477443039232;7062205043963 -51 22518477440946240;25881647826414736943963 -\
    77 22518477440946176;7637832714875 -49 22518477440943104;5471211478673198935185 -74 225184\
    77440942592;195818546616061 -51 22518477440942144;2749781270283 -52 22518477440942089;1666\
    63682177021 -51 22518477440942088;21738481747252459439765 -76 22518477440942081;1328216466\
    76521094237237 -77 22518477440942080;-1634589195173 -50 22518477306728512;-275994248913845\
    8127769 -76 22518477306728448;1533124420475 -51 22518477306725376;4686137287041979000923 -\
    75 22518477306724864;28552495324259 -48 22518477306724416;-7288175495779 -51 2251847730672\
    4361;-50457407123281 -51 22518477306724360;-790100854048678361223 -73 22518477306724353;-1\
    77056884685735095734983 -78 22518477306724352;184367509092935 -51 22518477302534144;669076\
    22703273 -50 22518477302530112;175267663896549 -51 22518477302530049;757173896472354145659\
    85 -78 22518477302530048;1211991465697 -51 22518477174608384;3567970150925 -50 22518477174\
    607936;10709040111533505106353 -77 22518477174607872;12946677931775 -51 22518477174604800;\
    -45848660655827888243497 -78 22518477174604288;19105207827543 -51 22518477174603904;223041\
    9998245975829633 -75 22518477174603840;4546392732423 -52 22518477174603785;964953345405737\
    9678155 -76 22518477174603784;-9815801809859610508939 -78 22518477174603777;13634860656481\
    676035377 -78 22518477174603776;78797299199 -51 22518477172511232;-5971305898595 -51 22518\
    477172510784;-5504116961161527950713 -78 22518477172510720;-15204944328967 -51 22518477172\
    507648;-5335443468493195869215 -76 22518477172507136;-12496063140313 -51 22518477172506752\
    \x3b-26684074744266665641095 -76 22518477172506688;-2245857196323 -50 22518477172506633;32\
    58041500723888558019 -75 22518477172506632;-1545036550340627369039 -75 22518477172506625;-\
    51694179435711618253985 -77 22518477172506624;383131039145 -51 22518477168316928;886778346\
    37 -49 22518477168316480;-21688232182405212482769 -77 22518477168316416;-4155129916857 -5\
    1 22518477168313344;-2133768117788921328291 -74 22518477168312832;-8609580921403 -51 22518\
    477168312448;178376722463879144869 -75 22518477168312384;2542260532029 -50 225184771683123\
    29;-6498198765831564063939 -76 22518477168312328;-25156185234429568040611 -76 225184771683\
    12321;-2971258136400313066739 -74 22518477168312320;16342872442745 -48 22518477166219264;3\
    15932052409663 -51 22518477166215232;-7964808108335 -49 22518477166215169;40042604474905 -\
    51 22518477166215168;28484640383705 -50 22518477164122112;42304960115407 -50 2251847716411\
    8528;837427815175 -45 22518477164118080;110966800921079 -51 22518477164118024;980259585277\
    7 -50 22518477164118017;13751039006121 -48 22518477164118016;-12423972339473402840355 -76 \
    22518477040390144;-1327925535857 -51 22518477040387072;-18324573868382985948933 -77 225184\
    77040386560;-409237200054873 -50 22518477040386112;3656643271643 -51 22518477040386057;-34\
    1054075658607 -51 22518477040386056;-22253461633258755943311 -77 22518477040386049;-317946\
    61833929683674973 -77 22518477040386048;80270262062206221933 -77 22518477038292992;2031745\
    105345 -51 22518477038289920;6764216462046435635367 -75 22518477038289408;105179297971891 \
    -50 22518477038288960;-388892739363 -52 22518477038288905;52597898392319 -49 2251847703828\
    8904;18262283941884087645163 -77 22518477038288897;3320588318483443848469 -74 225184770382\
    88896;3503825756319064030739 -75 22518477034098688;2415075019645 -51 22518477034095616;129\
    56121743996868029997 -76 22518477034095104;36521802211531 -49 22518477034094656;-230585400\
    1073 -52 22518477034094601;-436298474430857 -51 22518477034094600;-2013999886362049958351 \
    -76 22518477034094593;956322031126356805433 -73 22518477034094592;138039662810243 -50 2251\
    8477032001536;12256445538849 -49 22518477031997952;16228163657765 -49 22518477031997504;49\
    1382923336437 -51 22518477031997448;80580697282475 -51 22518477031997441;146095142321703 -\
    50 22518477031997440;177391722594397 -50 22518477029904384;19018611550597 -47 225184770299\
    00800;-49211288616463 -50 22518477029900352;-16202632395221 -51 22518477029900296;43733131\
    810183 -51 22518477029900289;63121449122341 -49 22518477029900288;-7599608306259 -49 22518\
    477027807232;-197463858238269 -51 22518477027803200;-284861861226261 -51 22518477027803137\
    \x3b-30818857652115 -47 22518477027803136;150463705851267 -51 22518477025710080;2318627769\
    43295 -51 22518477025706496;94373963641883 -50 22518477025706048;126757872524935 -50 22518\
    477025705992;29075395890987 -50 22518477025705985;728849722698521 -51 22518477025705984;37\
    844433270248368255893 -77 22518473215181312;878624962209 -52 22518473215180872;29031472684\
    3773129470363 -78 22518473215180808;107548514415911 -50 22518473215180801;4476983785861940\
    638315119546417 -102 22518473215180800;-27170543881699 -51 22518472946753536;78797299199 -\
    51 22518472946749504;-46373673670912760596899 -77 22518472946749440;-12496063140313 -51 22\
    518472946746368;-2707675131211 -50 22518472946745864;-38020913590058139618675 -78 22518472\
    946745856;-12484059046735 -51 22518472946745416;4554677050541 -51 22518472946745409;-10661\
    389386942950160223 -77 22518472946745408;-6230441795963 -51 22518472946745353;-63428143650\
    371130166613 -78 22518472946745352;-28713241604790363870351 -78 22518472946745345;-2646253\
    2285783609346294863422119 -104 22518472946745344;19105207827543 -51 22518472944649216;1211\
    991465697 -51 22518472944648712;9982748730366824220703 -78 22518472944648704;297678866938\
    5 -52 22518472944648264;6245818901633 -52 22518472944648201;-18471700210299450904413 -77 2\
    2518472944648200;6468187174528020858827 -76 22518472944648193;-102018577117153914742058224\
    227 -102 22518472944648192;7637832714875 -49 22518472938364928;6352542552015750032529 -74 \
    22518472938360832;7062205043963 -51 22518472938357256;13852584518107668065115 -77 22518472\
    938357248;2749781270283 -52 22518472938356801;326828379406719 -51 22518472938356800;350323\
    4859729 -47 22518472938356744;19317202158386019665557 -76 22518472938356737;15543685904415\
    233560019 -74 22518472938356736;3567970150925 -50 22518472879640640;-812829355193864434308\
    3 -77 22518472879640576;12946677931775 -51 22518472879637504;-171809416221902223482141 -7\
    8 22518472879636992;-13073167346465 -52 22518472879636552;-8272423997297503944525 -75 2251\
    8472879636544;-849713084605 -51 22518472879636489;28260932625751347356599 -77 225184728796\
    36488;51911425311822901051765 -78 22518472879636481;-53053486481347807621411791115 -95 225\
    18472879636480;-8609580921403 -51 22518472877547520;-5971305898595 -51 22518472877543488;-\
    155042769170823707592163 -78 22518472877543424;-15204944328967 -51 22518472877540352;38313\
    1039145 -51 22518472877539848;5404030278744027438565 -74 22518472877539840;-2470101772393 \
    -52 22518472877539400;8406649221317 -52 22518472877539393;-93075679741137569092529 -78 225\
    18472877539392;1738727403317 -51 22518472877539337;-4113509016942832496657 -75 22518472877\
    539336;-1134419464422671224161 -76 22518472877539329;-32658540195921661322071128006037 -10\
    4 22518472877539328;-4155129916857 -51 22518472873346048;88677834637 -49 22518472873345544\
    \x3b18342944463467772268201 -77 22518472873345536;9335015676551 -51 22518472873345096;1762\
    392906799 -52 22518472873345033;5250067602745898660437 -77 22518472873345032;-801166386759\
    5553193635 -76 22518472873345025;-995198200087972992274401567477 -103 22518472873345024;15\
    33124420475 -51 22518472871256064;8620252386706562754651 -75 22518472871251968;-1634589195\
    173 -50 22518472871248392;13765519701522550493799 -76 22518472871248384;-7288175495779 -5\
    1 22518472871247937;29088983001739 -50 22518472871247936;-4522829713809 -50 22518472871247\
    880;-1131625810724084398215 -73 22518472871247873;-195298999608748564511259 -78 2251847287\
    1247872;567607505221851 -51 22518472869154816;255555703481941 -50 22518472869151232;328994\
    36497425 -51 22518472869150784;409058025331135 -51 22518472869150728;218221710851701 -51 2\
    2518472869150721;314214753411172700194107 -78 22518472869150720;-1327925535857 -51 2251847\
    2745419776;45042957326633368479413 -77 22518472745419264;3656643271643 -51 225184727454187\
    61;139676301590733 -49 22518472745418760;-2890114543219761703823 -77 22518472745418753;-11\
    183886769351724481805 -75 22518472745418752;2031745105345 -51 22518472737038336;1094203080\
    2053095649447 -75 22518472737034240;-7123740322982102237587 -77 22518472737030656;-3888927\
    39363 -52 22518472737030209;307934890289009 -51 22518472737030208;5222398802877 -46 225184\
    72737030152;2360418628680393044971 -77 22518472737030145;57406516381749366808025 -77 22518\
    472737030144;2415075019645 -51 22518472734941184;5963193676008321117741 -76 22518472734937\
    088;5695864123856751197715 -75 22518472734933504;-2305854001073 -52 22518472734933057;-225\
    261884492341 -50 22518472734933056;35196373157881 -51 22518472734933000;-59818337590744723\
    99 -76 22518472734932993;-18733072240836932832363 -77 22518472734932992;-346490494447 -43 \
    22518472730739200;-33491071240137 -51 22518472730738696;-13720467909941 -51 22518472730738\
    689;7416494890884656787843 -77 22518472730738688;-12484059046735 -51 22518470725861952;-24\
    70101772393 -52 22518470725861889;21030717435104495018839 -75 22518470725861888;9335015676\
    551 -51 22518470725861448;-4439231025804647054237 -74 22518470725861384;297830917436466686\
    52281 -77 22518470725861377;-457312963260957621531542125489 -101 22518470725861376;-130731\
    67346465 -52 22518470723768321;-15737662601084756856561 -77 22518470723768320;297678866938\
    5 -52 22518470723764800;-449647411402408840295 -77 22518470723764288"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "805453320093450485332\
    07 -78 22518470723764225;1511665840234071010623229474439 -101 22518470723764224;8786249622\
    09 -52 22518470721671176;318138904083246750831 -77 22518470721667584;149332507643371684566\
    7 -78 22518470721667080;-25812159814577674909741 -76 22518470721667073;-133427640394492983\
    1781674058543 -101 22518470721667072;-72447830416731 -50 22518443083304960;11676847510354\
    7 -51 22518443083300865;5785362540099 -46 22518443083300864;10415604316159 -51 22518443081\
    207808;-332469317571 -49 22518443081203720;18501272729007 -51 22518443081203713;-802685358\
    7907 -49 22518443081203712;-32651183643943 -51 22518442680651776;31764020062501 -49 225184\
    42680648192;195798068615 -51 22518442680647688;-2903406240287 -51 22518442680647681;398309\
    565731683 -51 22518442680647680;16894307766263 -50 22518442678554624;503298953075 -44 2251\
    8442678551040;5087777493819 -50 22518442678550536;6838516803055 -48 22518442678550529;9015\
    8978810293 -50 22518442678550528;-16430561502135 -48 22518442672263168;455216435013389 -5\
    2 22518442672259080;-27961924870813 -49 22518442672259073;-192005123954613 -51 22518442672\
    259072;-32950566755173 -49 22518442668068864;-1679145171881 -45 22518442668064832;51713766\
    499731 -51 22518442668064769;-50093652156135 -50 22518442668064768;-156044676120479 -52 22\
    518442665971712;6696854669755 -50 22518442665968128;-7573309842887 -49 22518442665967624;2\
    16468060885739 -52 22518442665967617;-143620243065489 -50 22518442665967616;17955726498307\
    5 -51 22518408585154560;-14547741008025 -50 22518408585150976;-263727334044525 -51 2251840\
    8585150472;5780075899355 -47 22518408585150465;-276064590247509 -50 22518408585150464;5695\
    3338264323 -51 22518408583057408;31529431214571 -51 22518408583053376;-3992465451507 -48 2\
    2518408583053320;52120898217 -49 22518408583053313;202362381230989 -50 22518408583053312;-\
    14307134441789 -51 22518408515948544;220515474681509 -51 22518408515944512;-13369087595130\
    5 -51 22518408515944456;-64962457340117 -51 22518408515944449;-354856867742611 -51 2251840\
    8515944448;-6464334228499 -52 22518408513851392;-305445554458463 -52 22518408513847304;754\
    60623650965 -52 22518408513847297;-379462352073623 -51 22518408513847296;-11545524730697 -\
    51 22518408320913408;131285323591319 -51 22518408320909824;21096901653969 -49 225184083209\
    09320;-108556863565361 -51 22518408320909313;-2152744045339 -48 22518408320909312;47734064\
    119299 -51 22518408314621952;6945035790607 -47 22518408314618368;135906697266269 -51 22518\
    408314617920;92932139530865 -51 22518408314617864;-1886822674335 -46 22518408314617857;720\
    607471383 -43 22518408314617856;110870934681579 -51 22518408312524800;-27178770521291 -50 \
    22518408312521216;16961095410483 -48 22518408312520712;-42033715236621 -51 225184083125207\
    05;52848434311987 -51 22518408312520704;318225999727 -46 22518408308330496;-4221149623331\
    1 -51 22518408308326464;-188899511866959 -52 22518408308326408;159329268406169 -52 2251840\
    8308326401;-415334942239281 -51 22518408308326400;-639887325439 -48 22518408306233344;-264\
    15050198733 -52 22518408306229760;-44495474248681 -51 22518408306229256;25189524969343 -5\
    0 22518408306229249"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 10135).take 272) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows).drop 407).take 272 := by
  have h := PrefixCheckMain.two 407 272 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

private theorem rightWindowLength4 :
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 2023).take 405) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.rows).drop 487).take 405 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 487 405
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020.rightWindowLength3
      EN.Certificate.ReplayResidualRows.Merge05Part0023Slice022.rightWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 677
    (certificateNumeral% "332924456387277461619119975096734127210320885026076910426258192390331\
    0400076101671272608414619453139729797938776586601910169407640616291519053809189214222381\
    0234827945414518024470911071480520230191756281235968476702224717403226477642060631190822\
    2112462154306508117")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 10135).take 272)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 2023).take 405) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice023



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-164975333415107 -51 2251840830622924\
    8;46111760264013 -52 22518400066527232;-44793679016996560749967 -77 22518400066523136;2003\
    4589068951 -51 22518400066519616;-22480096732681692122059 -77 22518400066519104;-436084755\
    53567 -50 22518400066519048;34725018553215 -52 22518400066519042;383519682025748247941 -7\
    7 22518400066519041;-53645484768376991922959662412345 141976867225561692967630759002112 22\
    518400066519040;428467329970659 -51 22518400062328832;109506817561873 -50 2251840006232524\
    8;229179390784425 -51 22518400062324800;-251255609763 -48 22518400062324744;1103326867268\
    1 -51 22518400062324737;32088326077948570541817 -76 22518400062324736;477789069685157 -51 \
    22518399995219968;114023075926903 -51 22518399995216384;-4977810364459 -50 225183999952159\
    36;-369774595939983 -51 22518399995215880;18467962705375 -47 22518399995215873;85545974041\
    57045901057 -77 22518399995215872;2345029152229 -51 22518399993122816;85061355556769 -51 2\
    2518399993118784;-43027979538111 -51 22518399993118728;-1657246075797 -47 2251839999311872\
    1;179129182167297 -51 22518399993118720;-20263969210693 -51 22518399928115200;-24296442974\
    527812916667 -77 22518399928111104;-7406650960661 -50 22518399928107584;-11580669578133624\
    33721 -77 22518399928107520;-24234110458141839522475 -76 22518399928107072;16880706430105\
    7 -51 22518399928107016;9616673975355 -51 22518399928107010;49040731467220311356381 -79 22\
    518399928107009;-7234209147706285282806062296109 -103 22518399928107008;-282506068166515 -\
    51 22518399926013952;216081533032981 -51 22518399926009920;-165921376038695 -51 2251839992\
    6009864;-176403733818505 -50 22518399926009857;8373666485548962516561 -77 2251839992600985\
    6;5597283170969 -49 22518399923920896;17310377770367804397279 -77 22518399923916800;242632\
    23613813 -52 22518399923913280;10147353384058426221753 -77 22518399923912768;5782891137822\
    5 -50 22518399923912712;38290236653867 -52 22518399923912706;35168885930321134417929 -78 2\
    2518399923912705;6953435166599909266501265239069 -104 22518399923912704;-20312072097761 -5\
    1 22518399730982912;-2792799135994405007811 -77 22518399730978816;-16387192784969 -51 2251\
    8399730975296;7914414403815035602317 -77 22518399730975232;-6826639902166117979051 -76 225\
    18399730974784;-254150213609521 -50 22518399730974728;-36252893846709 -52 2251839973097472\
    2;-89272241154238499076049 -79 22518399730974721;170184327696265963584004824487 -98 225183\
    99730974720;94519697693851 -51 22518399726784512;4120555921213 -46 22518399726780928;-9631\
    054412719 -48 22518399726780480;422799357055539 -51 22518399726780424;-6312563398957 -50 2\
    2518399726780417;-159804955704501408651505 -78 22518399726780416;-137496605593323 -51 2251\
    8399724687360;14648326431143 -51 22518399724683776;120845021301681 -50 22518399724683328;1\
    50200406404645 -51 22518399724683272;1091098786563 -46 22518399724683265;77085091412773818\
    565085 -78 22518399724683264;-7613038055443 -51 22518399722594304;2224600503614568156667 -\
    74 22518399722590208;-12493517461555 -51 22518399722586688;7743204653356001327245 -76 2251\
    8399722586624;3116676806837711997983 -76 22518399722586176;-64778911948093 -50 22518399722\
    586120;-51553602135395 -52 22518399722586114;-10781441399012215216601 -77 2251839972258611\
    3;-2524654679972282014646903613529 -103 22518399722586112;35388505172487 -52 2251839971840\
    0000;-6352993614547609073007 -76 22518399718395904;37943622847197 -52 22518399718392384;-5\
    821158327402054672979 -76 22518399718391872;-220466473037229 -50 22518399718391816;8751074\
    934295 -50 22518399718391810;7072068013508120458343 -77 22518399718391809;-104053663926063\
    577570099188325 -98 22518399718391808;-109741810415583 -50 22518399716298752;-286633063920\
    621 -51 22518399716295168;104053665753345 -51 22518399716294720;277860719311435 -51 225183\
    99716294664;-87983834283235 -51 22518399716294657;9444595007658485710967 -76 2251839971629\
    4656;-71933633092925 -51 22518395905773568;-10151381360033 -48 22518395905769984;-40438384\
    001401 -51 22518395905769480;-122194282548565 -50 22518395905769472;-4971614544877 -46 225\
    18395704446976;-245200634822047 -51 22518395704443392;-161737353564237 -51 225183957044429\
    44;6389219579583 -49 22518395704442888;-90836860395813 -50 22518395704442881;-638250682884\
    38385268377 -77 22518395704442880;1293076587644485 -52 22518395700252672;184560009604247 -\
    52 22518395700249088;-320847555978315 -50 22518395700248584;977753509674617 -52 2251839570\
    0248577;-5893393533363714785723 -76 22518395700248576;305977017784993 -51 2251839569815552\
    0;82659557314325 -51 22518395698151936;-166307185527049 -51 22518395698151488;316991342785\
    3 -48 22518395698151432;18281369081505 -51 22518395698151425;8313815721852131752009 -76 22\
    518395698151424;863526570754717 -51 22518395637338112;-90292052378473 -51 2251839563733452\
    8;208487772505681 -49 22518395637334024;156332658458679 -49 22518395637334017;413590799607\
    54145375185 -76 22518395637334016;-7626318603263 -50 22518395631046656;30510588400107 -46 \
    22518395631043072;74299179369727 -51 22518395631042624;-36169661639533 -48 225183956310425\
    68;-907561737647361 -51 22518395631042561;55676222032652764404121 -76 22518395631042560;-4\
    99118303908253 -51 22518395628949504;464192463020813 -52 22518395628945920;-19942739250870\
    9 -51 22518395628945416;-1305866382144637 -52 22518395628945409;-4937138886183540666903 -7\
    6 22518395628945408;126022605743717 -51 22518395436011520;210860473221247 -51 225183954360\
    07936;57506993902079 -51 22518395436007432;-161596568218029 -50 22518395436007425;54485929\
    830044412120441 -78 22518395436007424;-81944080669925 -49 22518395429720064;-5523908330141\
    07 -51 22518395429716480;86222358360859 -51 22518395429716032;550869446982201 -51 22518395\
    429715976;-7932401879025 -51 22518395429715969;-54769994970262462525531 -78 22518395429715\
    968;-347144755492361 -51 22518395427622912;-161053327416153 -50 22518395427619328;-2707640\
    19808493 -50 22518395427618824;233286719784475 -51 22518395427618817;-23723479193702898415\
    7819 -78 22518395427618816;-155269255749155 -52 22518395421331456;-73823064969811 -51 2251\
    8395421327872;32411906469275 -51 22518395421327368;45230771145525 -49 22518395421327361;-9\
    709320394483923970091 -77 22518395421327360;-514112384653579 -51 22518270944870912;-525889\
    31611533 -49 22518270944870408;-457814135715843 -51 22518270944870401;-2155028940910909926\
    6987 -77 22518270944870400;60769209081595 -50 22518270942773760;55477133859949 -50 2251827\
    0942773312;-149753292539861 -50 22518270942773249;-17344244656663705230083 -77 22518270942\
    773248;402080816325441 -52 22518270938583040;175588161099765 -51 22518270938579456;-195863\
    72309323 -48 22518270938578952;43553425776121 -48 22518270938578945;-481490930149310798448\
    1 -75 22518270938578944;294281927926137 -52 22518270936485888;453137405926361 -52 22518270\
    936482304;347486046487609 -52 22518270936481856;282133295350561 -51 22518270936481793;4749\
    0635014914303347405 -77 22518270936481792;-48189515411141 -51 22518270869377024;5456167780\
    4631 -51 22518270869373440;-32271387744353 -51 22518270869372992;9057550780549 -49 2251827\
    0869372929;-77562957784362739775 -73 22518270869372928;31091411216489 -52 2251827086727628\
    8;-677309876853 -48 22518270867275777;-24837480675851 -50 22518270867275776;14556781091868\
    388189513 -77 22518268797387264;-6698939377801193375125 -77 22518268797386760;-10106701088\
    196418982935 -77 22518268797386753;-1745361263666415884842276874169 -103 22518268797386752\
    \x3b11379011534753348414697 -76 22518268795290112;21064965227964383479655 -77 225182687952\
    89664;3244765120751167900931 -76 22518268795289601;-220236214611482639492496106261 -102 22\
    518268795289600;5170530040144724616127 -75 22518268791099392;-6334073900795755152117 -77 2\
    2518268791095808;883399200534191712923 -75 22518268791095304;10229190831395083300133 -77 2\
    2518268791095297;-157817153670746373752880040469 -102 22518268791095296;153796762091644732\
    7175 -75 22518268789002240;-1982405943117806841095 -77 22518268788998656;57086195138993955\
    57779 -76 22518268788998208;1684593247087431246307 -76 22518268788998145;-4174430717707701\
    64660184818541 -101 22518268788998144;125148300618179 -50 22518133707247616;-536143222243\
    7 -49 22518133707244032;-249071383201 -43 22518133707243528;98326169474983 -51 22518133707\
    243521;-168548052838879 -50 22518133707243520;38283758821465 -50 22518133705150464;1611131\
    6117923 -49 22518133705146880;40808051333097 -50 22518133705146432;-54831925461893 -51 225\
    18133705146376;-10737401006573 -50 22518133705146369;406983166765003 -51 22518133705146368\
    \x3b-201073339537623 -51 22518133638041600;-281823076117619 -50 22518133638038016;-5333637\
    133463 -45 22518133638037568;-1068416763020501 -51 22518133638037512;115200103276931 -51 2\
    2518133638037505;-56926412428907220595113 -76 22518133638037504;416865330907463 -52 225181\
    33635944448;392088664516773 -52 22518133635940864;219392475737813 -51 22518133635940360;-1\
    2650265194817 -52 22518133635940353;66297928570386806918787 -77 22518133635940352;-2948667\
    9553375 -49 22518133505921024;-98852518216601 -49 22518133505917440;180091226664607 -51 22\
    518133505916992;-1027332656271 -43 22518133505916936;-176249677176835 -51 2251813350591692\
    9;-3049864620889010409941 -77 22518133505916928;111661168142655 -50 22518133503823872;5882\
    2364060347 -49 22518133503820288;261528321638611 -51 22518133503819840;-135351351628771 -5\
    0 22518133503819784;138989044105361 -51 22518133503819777;-7757831186856203853113 -77 2251\
    8133503819776;72792440975729 -50 22518133501726720;28925281058261 -49 22518133501723136;-4\
    9718524003755 -51 22518133501722688;40894291176957 -47 22518133501722632;-159606361754399 \
    -51 22518133501722625;-21737818675772614829957 -76 22518133501722624;-6066007699243 -47 22\
    518133499629568;-459363522801273 -52 22518133499625984;-140574080865987 -51 22518133499625\
    480;78728483507297 -52 22518133499625473;-25542578799646435359999 -75 22518133499625472;65\
    02830074509 -48 22518133497532416;94904221690907 -49 22518133497528832;149177812656907 -5\
    1 22518133497528384;66003195475541 -49 22518133497528328;-10235337595661 -48 2251813349752\
    8321;55054224223559907624337 -76 22518133497528320;11111711900863 -48 22518133436715008;33\
    798914308719 -51 22518133436711424;403059548047 -50 22518133436710976;-245207560015115 -5\
    1 22518133436710920;3318232121973 -49 22518133436710913;-82425246157147 -50 22518133436710\
    912;16474296965049 -49 22518133434617856;16142073498143 -51 22518133434614272;139449131093\
    517 -51 22518133434613768;19471603693015 -50 22518133434613761;-1437227877970555860681 -7\
    5 22518133434613760;68268354059881 -50 22518133430423552;-21873402151275 -50 2251813343041\
    9968;130899152640627 -51 22518133430419520;-101565384305069 -51 22518133430419464;30108871\
    342845 -51 22518133430419457;10277203582390471096455 -75 22518133430419456;17526370406553 \
    -49 22518133428326400;30518443020597 -52 22518133428322816;-52817804061003 -51 22518133428\
    322312;726825610177 -49 22518133428322305;-2075763209405 -51 22518133428322304;46111760264\
    013 -52 22518131559768064;-6184951413781095695905 -77 22518131559763968;-33391898404991344\
    12969 -76 22518131559760384;20034589068951 -51 22518131559759944;-22798830429070652797135 \
    -77 22518131559759880;34725018553215 -52 22518131559759874;-3299451458831623555033 -75 225\
    18131559759873;-71317060401868117376335324338507 141976867225561692967630759002112 2251813\
    1559759872;-17794408176392000595711 -77 22518131557666816;938139085042486871757 -72 225181\
    31557663232;675373219576463148391 -73 22518131557662784;-34136934198155029865715 -77 22518\
    131557662728;-761192729406936196917 -76 22518131557662721;-270015287595327173799183303719\
    7 -103 22518131557662720;-20263969210693 -51 22518131490562048;48918715355129489581531 -7\
    6 22518131490557952;-13355941101864752178229 -77 22518131490554368;-7406650960661 -50 2251\
    8131490553928;-18604085952453638564563 -76 22518131490553920;-18395189717256790512299 -76 \
    22518131490553864;9616673975355 -51 22518131490553858;547867092396811123523997 -79 2251813\
    1490553857;-1624243757324302485151236766401 -103 22518131490553856;5597283170969 -49 22518\
    131488464896;115549058559714284949 -71 22518131488460800;6663884207667713312663 -77 225181\
    31488457216;24263223613813 -52 22518131488456776;24526019605174771232025 -77 2251813148845\
    6712;38290236653867 -52 22518131488456706;-33232826826008120757707 -78 22518131488456705;4\
    012435782187947067876593626865 -104 22518131488456704;-20312072097761 -51 2251813135844147\
    2;36335755788408097174133 -76 22518131358437376;-36353889106590414639287 -76 2251813135843\
    3792;-16387192784969 -51 22518131358433352;60131271772551813740037 -77 22518131358433344;2\
    387727067680877261567 -75 22518131358433288;-36252893846709 -52 22518131358433282;-2542503\
    09249212602281557 -79 22518131358433281;4192775547446977192634648153251 -103 2251813135843\
    3280;20367462943240997451173 -77 22518131356340224;174552870748448704627 -74 2251813135633\
    6640;24771326845039757453169 -77 22518131356336192;20340038743240916834283 -77 22518131356\
    336136;2687849633450682284031 -76 22518131356336129;15430685549143542348867721348443 -104 \
    22518131356336128;-7613038055443 -51 22518131354247168;1072109627417142018023 -77 22518131\
    354243072;7854994054788284131599 -75 22518131354239488;-12493517461555 -51 225181313542390\
    48;2713372702482731144661 -77 22518131354239040;6291087773116226656721 -74 225181313542389\
    84;-51553602135395 -52 22518131354238978;-31912042848554490408705 -76 22518131354238977;-2\
    257582857344922712067829176491 -104 22518131354238976;35388505172487 -52 22518131352150016\
    \x3b-17987384343293549215875 -77 22518131352145920;596026539332940524901 -77 2251813135214\
    2336;37943622847197 -52 22518131352141896;5273008586808839707513 -75 22518131352141832;875\
    1074934295 -50 22518131352141826;8202035337716017446725 -76 22518131352141825;-11112205950\
    518699020048121818727 -104 22518131352141824;676402239817243440655 -76 22518131350048768;9\
    017713921929576081047 -76 22518131350045184;-15178898047715818069247 -76 22518131350044736\
    \x3b-13726353481127790700499 -77 22518131350044680;90695042642203401571 -72 22518131350044\
    673;-3327620970777754664651618658405 -103 22518131350044672;-773297162645937 -51 225181250\
    50200576;-31019419571027 -48 22518125050200128;-13135333715219 -49 22518125050200065;-1157\
    55884435135744435827 -77 22518125050200064;87613446102069 -51 22518125046009856;-999752521\
    8225 -48 22518125046006272;17012868546255 -51 22518125046005824;56992944287945 -50 2251812\
    5046005768;69488950792613 -50 22518125046005761;11769201194627613606205 -77 22518125046005\
    760;362920696985637 -51 22518124915986432;433449862020533 -51 22518124915982848;5863044750\
    50371 -51 22518124915982400;290770788310765 -51 22518124915982344;-47891518052007 -49 2251\
    8124915982337;66590751632321222668755 -76 22518124915982336;66913716051551 -50 22518124913\
    885696;25868115757937 -51 22518124913885248;30451393715025 -51 22518124913885185;-57063569\
    539167 -50 22518124913885184;89811263114735 -51 22518124911792128;534416056807107 -51 2251\
    8124911788544;456174551913785 -51 22518124911788096;227252596382573 -51 22518124911788040;\
    -96587003204795 -51 22518124911788033;6570673341551313656469 -75 22518124911788032;-154966\
    14171959 -49 22518124907597824;-8129222299003 -49 22518124907594240;-9711750886715 -49 225\
    18124907593792;-27675798865193 -50 22518124907593736;336151332031 -44 22518124907593729;-3\
    93821119986409 -51 22518124907593728;-61809988660379 -49 22518124844683264;45179135941977 \
    -51 22518124844679680;-203670915022723 -50 22518124844679232;-2166731539387 -45 2251812484\
    4679176;-13488751998219 -46 22518124844679169;-21361779964050049850813 -76 225181248446791\
    68;-90294047198289 -50 22518124840488960;-54364252514259 -50 22518124840485376;93693838192\
    627 -50 22518124840484928;-161085105873029 -51 22518124840484872;281395202501163 -51 22518\
    124840484865;-8293552584180455117815 -77 22518124840484864;-366042373915261 -51 2251812483\
    8388224;-75013783536993 -51 22518124838387776;7619223283693 -50 22518124838387713;-2192245\
    1537529936379291 -78 22518124838387712;834398470877675 -50 22518122902716928;-365496162392\
    615 -50 22518122902716480;333657119932357 -49 22518122902716417;-20371049526983903261787 -\
    77 22518122902716416;-295820785216059 -51 22518122898526208;31394531252077 -50 22518122898\
    522624;-52441567573611 -51 22518122898522176;-314630140312287 -51 22518122898522113;-15482\
    618615003441393037 -76 22518122898522112;-56035877917511 -51 22518122768502784;-6641756114\
    2933 -48 22518122768499200;279981353970661 -50 22518122768498752;-79453853902993 -50 22518\
    122768498696;-160368444615365 -49 22518122768498689;175686497359401128381191 -78 225181227\
    68498688;-1719986699385 -51 22518122766402048;-60692894500797 -50 22518122766401600;165027\
    53691219 -51 22518122766401537;-35040231556369054284121 -78 22518122766401536;551396739284\
    619 -51 22518122764308480;-648945301195449 -51 22518122764304896;60140702453279 -48 225181\
    22764304448;-51531409104463 -50 22518122764304392;126532760251301 -51 22518122764304385;-1\
    0665900415725747149681 -77 22518122764304384;-235135055048003 -51 22518122760114176;342917\
    072354825 -51 22518122760110592;-172589269627645 -50 22518122760110144;-46184330437997 -5\
    1 22518122760110088;11203005732677 -51 22518122760110081;-12849301955904457485515 -76 2251\
    8122760110080;-23443714538457 -51 22518064985673728;2713033145043 -48 22518064985669696"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-3\
    5471775876723 -51 22518064985669633;-86792883650607 -51 22518064985669632;4186580177229 -5\
    1 22518064851456000;-19897892672827 -49 22518064851451968;86741446826339 -51 2251806485145\
    1912;-84916993683299 -51 22518064851451905;-47885603138683161373867 -77 22518064851451904;\
    11232564102363 -51 22518064849358848;380992956756351 -52 22518064849354816;10356590321287 \
    -51 22518064849354753;-7511835233234051620861 -76 22518064849354752;497005456511947 -52 22\
    518064847261696;46466957867357 -48 22518064847257664;98969290345223 -51 22518064847257608;\
    3994862428741 -49 22518064847257601;31277402843366160001341 -76 22518064847257600;51486975\
    231475 -51 22518064717238272;89002961147155 -50 22518064717234688;1469634490703 -51 225180\
    64717234240;141908294145699 -51 22518064717234177;-15090179029320102536375 -77 22518064717\
    234176;216778339392089 -50 22518064713043968;182792640658195 -51 22518064713040384;1375223\
    13858143 -51 22518064713039936;71946424256997 -51 22518064713039880;8927928567881 -47 2251\
    8064713039873;-26408395819526132584235 -77 22518064713039872;361800635319991 -52 225180647\
    10946816;365106621574543 -51 22518064710942784;268723988190483 -52 22518064710942721;35261\
    178574521147652761 -77 22518064710942720;20321350516531 -52 22518064708849664;-20832344399\
    453 -50 22518064708846080;-21630632849399 -52 22518064708845632;-88117670202821 -51 225180\
    64708845569;-19506987434783320729413 -77 22518064708845568;1547009776907454925413 -76 2251\
    8060690706432;-48188452628750581736187 -77 22518060690702848;-3056230301661256031847 -73 2\
    2518060690702400;-9187111331273465719883 -77 22518060690702337;-32977185423796538047161947\
    67513 -103 22518060690702336;15007007026684464261843 -75 22518060556488704;177639637692325\
    6656635 -73 22518060556485120;-3802754288370948629551 -76 22518060556484672;31180915840980\
    76785401 -73 22518060556484616;-13761459312151651681895 -77 22518060556484609;162929749420\
    9837508882125268787 -102 22518060556484608;34309307599351982684929 -77 22518060554391552;1\
    2066984800964933558295 -76 22518060554387968;40873749651877405400699 -77 22518060554387520\
    \x3b4749929830721215209483 -76 22518060554387457;-947832749112068652614654043171 -103 2251\
    8060554387456;-1218828610375227420341 -77 22518060552294400;92261567538530416403 -72 22518\
    060552290816;126403084175485629763 -76 22518060552290368;-7967906234901075212311 -77 22518\
    060552290312;-3095641485569835976907 -77 22518060552290305;-34165392769952795312093533564\
    1 -103 22518060552290304;16395297696269090489803 -77 22518060422270976;1889036801768980944\
    4127 -77 22518060422267392;2333941570516430409323 -73 22518060422266944;-99137920288559490\
    59267 -77 22518060422266881;1063017781184636345786970206835 -102 22518060422266880;-117916\
    31204629957984615 -76 22518060418076672;-9645275194019170826253 -77 22518060418073088;-280\
    74457251421058062217 -77 22518060418072640;-17707605859529042504033 -76 22518060418072584;\
    760014170655749982683 -77 22518060418072577;6459882055170602185910335186093 -104 225180604\
    18072576;-12280007969541374224605 -77 22518060413882368;187071266235910933833 -76 22518060\
    413878784;6243706868149715296991 -77 22518060413878336;7450224429813587759705 -77 22518060\
    413878273;-8933262531322284129018290373627 -104 22518060413878272;2406258434241179276179 -\
    75 22518030351208448;564914405451528786229 -75 22518030351204416;1300544171148090760841 -7\
    6 22518030351204353;1442603393461862287992940084845 -103 22518030351204352;-90874188108614\
    5106721 -76 22518030349111296;1232114788491552335637 -75 22518030349107712;239794273260409\
    9494287 -77 22518030349107201;-723572623362594745902941254749 -102 22518030349107200;-1351\
    44810643269 -51 18014533811437633;-869340333791745 -51 18014533811437577;-744469078000853 \
    -51 18014533811437570;-560989762138765 -51 18014533811437569;-15451373124507 -49 180145338\
    11437568;214646995715605 -52 18014533803049984;390103012286871 -51 18014533803049480;82587\
    24591459 -52 18014533803049473;208965305179245 -52 18014533803049472;120924058106667 -51 1\
    8014533803049032;210121662721753 -51 18014533803048976;-39117964060343 -50 180145338030489\
    69;464743359179137 -51 18014533803048968"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 10407).take 92) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows).drop 167).take 92 := by
  have h := PrefixCheckMain.one 167 92 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

private theorem rightWindowLength5 :
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 2428).take 476) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.rows).drop 380).take 476 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 380 476 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice022.rightWindowLength4
      EN.Certificate.ReplayResidualRows.Merge05Part0023Slice023.rightWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 568
    (certificateNumeral% "655683261621992359127138647621057961261724493204512554579552770986989\
    8570766435784020245823562542932166810795667506492497817609915291354934299875673517676047\
    2869044123685066946589803383005930030194620155768103279561973877448638781333469369664193\
    32624154607765062939910474005500055808892803835391250544363041")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 10407).take 92)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 2428).take 476) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-241223627865335 -52 1801453380304896\
    2;-674465337500461 -52 18014533803048961;-41353299900057 -51 18014533803048960;45910865720\
    6345 -52 18014533800952384;793524565699457 -52 18014533800951936;110626481503661 -51 18014\
    533800951873;357085528368479 -52 18014533800951872;2733509963349 -46 18014533800951817;594\
    980201158153 -52 18014533800951810;84471439768603 -50 18014533800951809;137525554313819 -5\
    0 18014533800951808;-155266518656201 -51 18014465156973120;-515022353321773 -50 1801446515\
    6972672;-38496442308317 -50 18014465156972616;-1879468359022543 -51 18014465156972609;-104\
    7204587617351 -51 18014465156972608;-67560767649975 -50 18014465156972553;-54146965451835\
    7 -51 18014465156972546;-243282441251985 -50 18014465156972545;-33908298463111 -50 1801446\
    5156972544;-27288391006383 -50 18014465154875968;16162238921519 -48 18014465154875520;2213\
    46878690937 -50 18014465154875464;-338256921040887 -51 18014465154875457;293695628524823 -\
    51 18014465154875456;92914813404421 -50 18014465154875408;-56688785567111 -51 180144651548\
    75401;499402349200895 -51 18014465154875400;-41889598734825 -49 18014465154875394;-1741354\
    27549879 -49 18014465154875393;-76110946711075 -51 18014465154875392;286666111960679 -52 1\
    8014465152779264;128983554937329 -52 18014465152778816;178900065777155 -49 180144651527787\
    53;495273881210487 -52 18014465152778752;-143030483071113 -52 18014465152778368;-170019751\
    87201 -51 18014465152778305;-836674466902345 -52 18014465152778304;89335422787687 -51 1801\
    4465152778249;251091184815061 -51 18014465152778242;423684281318405 -51 18014465152778241;\
    -675609824811043 -51 18014465152778240;485829452009493 -52 18014465150682112;6012047032815\
    7 -51 18014465150681664;151027468503171 -50 18014465150681608;31716577132541 -50 180144651\
    50681601;65602425295265 -49 18014465150681600;533583417493753 -52 18014465150681216;808906\
    63374055 -50 18014465150681160;75522928016221 -50 18014465150681153;536989111696151 -51 18\
    014465150681152;438858632556059 -52 18014465150681104;-43538882937217 -51 1801446515068109\
    7;407289496643205 -51 18014465150681096;749026658727027 -52 18014465150681090;430805209389\
    993 -51 18014465150681089;527383484998593 -50 18014465150681088;26411173781509 -50 1801446\
    5083573248;98515421690759 -50 18014465083572800;11569758866565 -47 18014465083572744;-7440\
    5389892067 -51 18014465083572737;8207163562883 -48 18014465083572736;2766072512847 -51 180\
    14465083572352;2293689335969 -45 18014465083572296;-188154634190347 -51 18014465083572289;\
    55474353044779 -49 18014465083572288;158542829630661 -51 18014465083572240;-8982373892466\
    3 -50 18014465083572233;183990380856297 -51 18014465083572232;30792585457803 -51 180144650\
    83572226;-1367595121547 -43 18014465083572225;-32821828085839 -49 18014465083572224;878877\
    96434733 -52 18014465081475648;124843090982819 -52 18014465081475200;10966049972849 -49 18\
    014465081475137;198730319719727 -52 18014465081475136;-22663321611199 -51 1801446508147508\
    1;162674090130089 -52 18014465081475074;4845149731075 -49 18014465081475073;3421574593760\
    7 -50 18014465081475072;2315731067821 -44 18014463009488968;-127689737183449 -49 180144630\
    09488961;79586800059349 -51 18014463009488905;-370996079212723 -50 18014463009488898;93033\
    02687029133222837 -76 18014463009488897;182918821261841692539416638461 -102 18014463009488\
    896;114622695808707 -51 18014463005295616;461725851343119 -51 18014463005295168;2241307800\
    69713 -51 18014463005295105;-14649463818773257045729 -77 18014463005295104;-9638864826473\
    7 -51 18014463005294720;-99955813577723 -50 18014463005294657;-61041797026142220326503 -7\
    7 18014463005294656;-546109552420427 -51 18014463005294601;7164483413311 -51 1801446300529\
    4594;-6383064419511897263751 -75 18014463005294593;-474492174127152813365272714539 -103 18\
    014463005294592;88618772264951 -49 18014463003197960;-43815677691843 -49 18014463003197512\
    \x3b141819688836433 -51 18014463003197505;972297570024233 -52 18014463003197456;-154099480\
    36461 -49 18014463003197449;-21214135458497395987987 -77 18014463003197448;53003975599408\
    7 -51 18014463003197442;4762559789014815737947 -75 18014463003197441;413890218231293362555\
    2339529839 -104 18014463003197440;45782607736583 -50 18014430929355776;18408470468439 -51 \
    18014430929355272;128158367953685 -51 18014430929355265;69964676887533 -50 180144309293552\
    64;67692724557219 -51 18014430929354824;27071121102451 -49 18014430929354768;424460317248\
    9 -48 18014430929354761;10001808849801 -46 18014430929354760;156260895142575 -52 180144309\
    29354754;110990922574681 -51 18014430929354753;1024279738081743 -52 18014430929354752;-125\
    314595885355 -49 18014430862246912;-32982824719303 -49 18014430862246408;-106983567030127 \
    -48 18014430862246401;-81371582621175 -48 18014430862246400;-230539339599785 -50 180144308\
    62245960;-536691467456727 -51 18014430862245904;-19768498405073 -51 18014430862245897;-113\
    6880322757095 -51 18014430862245896;-73065633019451 -49 18014430862245890;-49221617935351 \
    -49 18014430862245889;-115168899687045 -48 18014430862245888;351699767872273 -52 180144308\
    60149760;19872040619091 -48 18014430860149256;76603152037929 -49 18014430860149249;8720171\
    08061805 -52 18014430860149248;44475973525255 -50 18014430860148808;17691101429363 -48 180\
    14430860148752;81166257326889 -51 18014430860148745;159165679326777 -49 18014430860148744;\
    226026771124237 -52 18014430860148738;282414408270329 -52 18014430860148737;14819763183294\
    51 -52 18014430860148736;66043183342325 -51 18014430728029184;236420970895857 -51 18014430\
    728028736;-77893613715543 -51 18014430728028680;-105967131494649 -50 18014430728028673;-39\
    4298378819783 -51 18014430728028672;77044426380067 -51 18014430728028288;49626576832335 -4\
    9 18014430728028232;62220010413593 -51 18014430728028225;-57846851155363 -51 1801443072802\
    8224;10394660328173 -51 18014430728028176;3925272010341 -50 18014430728028169;-88769216325\
    725 -50 18014430728028168;-41675506973435 -50 18014430728028162;-374963656299071 -51 18014\
    430728028161;-399471728059 -47 18014430728028160;124209034181529 -50 18014430725932032;246\
    191941219043 -51 18014430725931584;14268676345167 -47 18014430725931528;1230165021835 -43 \
    18014430725931521;206120312460845 -51 18014430725931520;34557721701607 -50 180144307259311\
    36;44851414541019 -50 18014430725931080;152598401571885 -51 18014430725931073;162544831735\
    325 -51 18014430725931072;12066604676385 -51 18014430725931024;-17244134985311 -51 1801443\
    0725931017;-136587044635269 -51 18014430725931016;57655954066901 -50 18014430725931010;124\
    896127290803 -51 18014430725931009;-63935835529213 -49 18014430725931008;-50873815037221 -\
    52 18014430723834880;-38774045932597 -50 18014430723834376;77242097936849 -50 180144307238\
    34369;-225584397071219 -52 18014430723834368;-84605750984679 -50 18014430723833928;-283274\
    33739719 -50 18014430723833872;-82270042180393 -51 18014430723833865;-98601790205407 -48 1\
    8014430723833864;192778995009373 -52 18014430723833858;-51293998986781 -51 180144307238338\
    57;-20161903249327 -51 18014430723833856;65669892649755 -50 18014430721737728;239482401099\
    57 -51 18014430721737280;103931926480907 -51 18014430721737224;74561092676861 -51 18014430\
    721737217;161342227997573 -51 18014430721737216;-51778325329329 -51 18014430721736832;1900\
    0581319007 -49 18014430721736776;12447136612767 -49 18014430721736769;104092595504991 -51 \
    18014430721736768;177634981024081 -52 18014430721736720;30471420857325 -51 180144307217367\
    13;27808904653075 -49 18014430721736712;126352502425841 -52 18014430721736706;-31085162678\
    869 -51 18014430721736705;674407419928441 -52 18014430721736704;-1830706509457 -50 1801442\
    6567279168;-931283616871381 -51 18014426567278720;-509469631209525 -49 18014426567278664;3\
    4964434403973 -49 18014426567278657;-97963945302436422556893 -77 18014426567278656;2543561\
    83537239 -51 18014426567278601;-87770190718211 -48 18014426567278594;-77082873013292860648\
    49 -74 18014426567278593;-781748822014209365319377836371 -102 18014426567278592;8526828139\
    52109 -52 18014426565182464;-13056030331707 -51 18014426565182016;30268220045489 -49 18014\
    426565181960;497860050224661 -50 18014426565181953;21318244540640503263793 -76 18014426565\
    181952;268460884087317 -51 18014426565181568;92158928688983 -50 18014426565181512;-3549629\
    15800059 -51 18014426565181505;13686936510256126434221 -77 18014426565181504;1115920502481\
    41 -51 18014426565181456;52713856448027 -51 18014426565181449;8867716263016810246593 -77 1\
    8014426565181448;1640265055072815 -52 18014426565181442;14651593092601792483053 -77 180144\
    26565181441;5783550653018311552409457370671 -104 18014426565181440;195982771397893 -51 180\
    14426430964736;-24817626992717 -49 18014426430964288;654729926411277 -51 18014426430964232\
    \x3b150438808291557 -50 18014426430964225;1104925400068976188611 -78 18014426430964224;-20\
    5540495017863 -51 18014426430963840;60910775973981 -50 18014426430963784;31819673787749 -5\
    1 18014426430963777;-3682562601413196188473 -74 18014426430963776;-47739995849461 -51 1801\
    4426430963728;-91150108368501 -50 18014426430963721;8118822967635345096217 -78 18014426430\
    963720;-536857945745609 -51 18014426430963714;16130787938517939372831 -78 1801442643096371\
    3;-2676197185742706618655158931071 -103 18014426430963712;77659907603999 -51 1801442642676\
    9984;507401199009703 -52 18014426426769536;-152749809672309 -51 18014426426769480;-4048235\
    0789121 -49 18014426426769473;17676860347674951884079 -77 18014426426769472;-3659189583973\
    1 -51 18014426426769417;275157065199881 -51 18014426426769410;-10033059612202491642649 -7\
    8 18014426426769409;15771021434411175168391871535657 -106 18014426426769408;7688418040972\
    7 -52 18014413543965696;121550163377377 -51 18014413543965192;497987531147 -43 18014413543\
    965185;-20306260975036296626213 -77 18014413543965184;-2445262584569 -48 18014413543964744\
    \x3b-31607919112335 -50 18014413543964688;33964096398589 -50 18014413543964681;-1341366713\
    1645280312845 -76 18014413543964680;94168737004663 -52 18014413543964674;99249027180278618\
    5649 -77 18014413543964673;-1080267007510477793710089194991 -103 18014413543964672;8671089\
    6306289 -52 18014413541868544;-4143934880283 -47 18014413541868096;28231454702507 -51 1801\
    4413541868033;6489189571286011802299 -77 18014413541868032;-43364442697229 -52 18014413541\
    867648;74874582621877 -51 18014413541867585;262418088588676126821 -75 18014413541867584;-8\
    9997668507751 -51 18014413541867529;33234036750321 -51 18014413541867522;-8951553191781668\
    98701 -74 18014413541867521;2414723036492242592227428601823 -104 18014413541867520;-301131\
    26414457 -52 13510813916594368;-296389996253235 -51 13510813916594305;-244571038850321 -5\
    2 13510813916594304;-17622682885403 -47 13510813916594249;16740354444941 -50 1351081391659\
    4242;-306758446029485 -51 13510813916594241;-306824840964561 -52 13510813916594240;-208010\
    72759733 -49 13510813916594186;-111591677855525 -51 13510813916594185;15116757346819 -51 1\
    3510813916594179;-40496276610897 -50 13510813916594178;-2269866178741 -47 1351081391659417\
    7;736185053415415 -52 13510813914497104;5193025765325 -48 13510813914497097;11465947398323\
    1 -50 13510813914497096;37816296090853 -50 13510813914497048;13499335263561 -49 1351081391\
    4497041;68105754288387 -51 13510813914497040;8354550743253 -48 13510813914497034;478961566\
    33107 -50 13510813914497033;277823943965273 -51 13510813914497032;41669404787257 -50 13510\
    813914497027;56037961873007 -51 13510813914497026;199056815627885 -52 13510813914497025;-5\
    7450583913193 -52 13510805326659776;-342691261985411 -51 13510805326659713;66816803284599 \
    -52 13510805326659712;-171020788918205 -50 13510805326659657;59399524827267 -51 1351080532\
    6659650;1535772720417 -51 13510805326659649;-68810475425167 -52 13510805326659648;-9085652\
    0077587 -51 13510805326659594;-26561448003771 -51 13510805326659593;-4874911438657 -50 135\
    10805326659587;10797224618591 -48 13510805326659586;-66496052535739 -51 13510805326659585;\
    82195126129393 -51 13510805324562624;475474464784811 -52 13510805324562568;49298243951907 \
    -51 13510805324562561;-45626853738081 -51 13510805324562560;64107563383135 -49 13510805324\
    562512;-62643900953767 -51 13510805324562505;-83873703901783 -51 13510805324562504;3226079\
    8603687 -51 13510805324562498;57313956942143 -51 13510805324562497;217967885155317 -52 135\
    10805324562496;6561395277623 -47 13510805324562456;11675434544181 -50 13510805324562449;-5\
    7122102861003 -50 13510805324562448;-50338351089527 -52 13510805324562442;-67998421975967 \
    -50 13510805324562441;70225397431697 -52 13510805324562440;116505019369005 -52 13510805324\
    562435;55028488310183 -50 13510805324562434;147906456279185 -50 13510805324562433;20213645\
    4773225 -52 9007201402224658;140460329169463 -52 9007201402224651;-2258630008205 -51 90072\
    01402224650;-23022386035801 -51 9007201402224649;12393137265313 -52 9007201402224644;14781\
    028852095 -51 9007201402224643;-13707841702065 -50 9007201402224642;80511441373761 -52 900\
    7201402224641"
theorem prefixPageLength : rows.length = 328 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 10499).take 71) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.rows).drop 259).take 71 := by
  have h := PrefixCheckMain.one 259 71 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

private theorem rightWindowLength6 :
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.rows.length = 159 :=
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 2904).take 327) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.rows).drop 344).take 327 := by
  have h := PrefixCheckMain.two 344 327 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice022.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice023.rightWindowLength5
      EN.Certificate.ReplayResidualRows.Merge05Part0023Slice024.rightWindowLength6 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 398
    (certificateNumeral% "472045317393374405282942520970158906182459092915061267489277260906089\
    3864910649940382086821017906205765871165593552526319870770145229837441252129375686244487\
    4451300662975327244797136262782122284629")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 10499).take 71)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 2904).take 327) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0023Slice024
end
end
end

/- ENReplay.Coefficients.Merge05Part0028Slice015 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0028Slice015



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-13469973741223 -49 22518270938578960\
    \x3b14899645501843 -51 22518270938578946;-691371654263 -47 22518270936489984;3304963068262\
    7 -51 22518270936485952;22379846289527 -51 22518270936485889;-2360767063619 -51 2251827093\
    6485888;-43684152138169 -51 22518270936481920;-8339724070519 -50 22518270936481794;1262233\
    0626891 -51 22518270869381120;18706782727773 -51 22518270869377088;8432127127037 -51 22518\
    270869377025;28017094452983 -51 22518270869377024;-21287090991573 -51 22518270869373056;-2\
    580612940983 -50 22518270869372930;13826548062025 -51 22518268797387776;30681694135381 -5\
    0 22518268797387328;-18934025409361 -51 22518268797387272;-6633691970267 -51 2251826879738\
    7265;-16042530848559 -49 22518268797387264;37686594472927 -50 22518268797386768;3023667703\
    949 -50 22518268797386754;-97470973205523 -51 22518268795290624;59647864672255 -50 2251826\
    8795290176;13011760488851 -49 22518268795290113;85263090864775 -50 22518268795290112;92053\
    68873199 -50 22518268795289728;10966260534071 -49 22518268795289602;204698762674999 -51 22\
    518268791103488;-77248844399707 -51 22518268791099400;6095255352885 -51 22518268791099393;\
    15904680846749 -51 22518268791099392;61208059936629 -51 22518268791096320;-20596590327905 \
    -51 22518268791095816;26713263881647 -51 22518268791095809;28605159694353 -51 225182687910\
    95312;212975987802697 -51 22518268791095298;37731745904371 -52 22518268789006336;117195243\
    146883 -52 22518268789002304;16529144082683 -50 22518268789002241;18312641296533 -51 22518\
    268789002240;27601465161965 -52 22518268788999168;39833652885775 -52 22518268788998720;813\
    60913721923 -52 22518268788998272;-16138663827373 -51 22518268788998146;308646623636615 -5\
    2 22518133707251712;14891032734085 -51 22518133707248128;52690767691457 -50 22518133707247\
    617;67789175848455 -51 22518133707244544;218574023923673 -51 22518133707243522;27498584464\
    7 -44 22518133638045696;11805184682607 -51 22518133638042112;59323483714381 -51 2251813363\
    8041664;27204269172777 -50 22518133638041608;-197683341852223 -51 22518133638041601;-10159\
    413341031 -51 22518133638041600;-64045305535271 -51 22518133638038528;-60670660076987 -51 \
    22518133638037632;336514167333 -48 22518133638037520;48651737670339 -50 22518133638037506;\
    558750159419 -45 22518133635948544;19004876952371 -51 22518133635944960;2846976178769 -47 \
    22518133635944456;169320311092529 -52 22518133635944449;8457301523425 -51 2251813363594444\
    8;74627135421101 -52 22518133635941376;840280060127 -50 22518133635940368;69117325684027 -\
    52 22518133635940354;24037198249311 -51 22518133505925120;11519831337807 -51 2251813350592\
    1536;-9525295560891 -51 22518133505921088;-8094702355307 -51 22518133505921032;60043126632\
    829 -51 22518133505921025;-5101181591207 -51 22518133505921024;-12001964163091 -50 2251813\
    3505917952;27373669585643 -51 22518133505917056;-5921861710435 -51 22518133505916944;38011\
    086256471 -49 22518133505916930;-19072200551037 -49 22518133503827968;36312777725115 -51 2\
    2518133503823936;70109684213987 -51 22518133503823880;65053537043679 -51 22518133503823873\
    \x3b-7776122012027 -51 22518133503823872;-47555254673819 -51 22518133503819904;18104230697\
    077 -51 22518133503819792;-1678361942619 -47 22518133503819778;-37123825465175 -51 2251813\
    3501730816;881447855673 -50 22518133501727232;-45666186048479 -49 22518133501726784;744267\
    7654919 -50 22518133501726728;-156996603911245 -51 22518133501726721;-5577474245957 -49 22\
    518133501726720;6341661103985 -50 22518133501723648;-758420583245 -50 22518133501722752;71\
    6891746581 -46 22518133501722640;6932870088039 -51 22518133501722626;99962683434503 -52 22\
    518133499633664;22948346595035 -51 22518133499630080;-70264626246387 -50 22518133499629576\
    \x3b23603174928051 -52 22518133499629569;26402729253837 -51 22518133499629568;277958552974\
    41 -52 22518133499626496;-67560901945365 -51 22518133499625488;163747227338837 -52 2251813\
    3499625474;-28443025203171 -51 22518133497536512;90528937428461 -51 22518133497532480;2186\
    138334679 -50 22518133497532424;32211978684811 -51 22518133497532417;214074136701 -48 2251\
    8133497532416;-80764536645119 -51 22518133497528448;-8339724070519 -50 22518133497528336;-\
    16606652366133 -51 22518133497528322;3970123211209 -48 22518133436719104;-889414101697 -4\
    7 22518133436715520;36766162300679 -51 22518133436715009;64669880288317 -51 22518133436711\
    936;112286749749039 -51 22518133436710914;1639879330027 -47 22518133434621952;-41298209849\
    985 -51 22518133434618368;-9100845127923 -51 22518133434617864;-8419609680271 -49 22518133\
    434617857;-10813078493041 -51 22518133434617856;-24839338180937 -51 22518133434614784;-154\
    406464111 -45 22518133434613776;-47455405811251 -51 22518133434613762;-22410115272105 -51 \
    22518133430427648;-24967667779039 -51 22518133430424064;-1544551807373 -49 225181334304236\
    16;19953824427585 -51 22518133430423560;28022757097531 -51 22518133430423553;232864632585\
    9 -51 22518133430423552;-2598731260059 -50 22518133430420480;-573350857197 -45 22518133430\
    419584;2304504654921 -50 22518133430419472;17639641109779 -51 22518133430419458;1703186571\
    4541 -50 22518133428330496;100497202060737 -51 22518133428326912;8312759477549 -50 2251813\
    3428326401;51518559883363 -51 22518133428323328;69271883197831 -52 22518133428322306;94146\
    996386175 -51 22518131559768064;-28558576191785 -51 22518131559764480;20299611896985 -51 2\
    2518131559763976;-4280789247149 -50 22518131559763969;45366351964031 -49 22518131559763968\
    \x3b15274555386195 -50 22518131559760896;76039398728935 -50 22518131559760392;118844303841\
    073 -50 22518131559759888;23200725525867 -51 22518131559759881;145265916658813 -50 2251813\
    1559759880;8165162965967 -52 22518131559759873;-7139366711631 -50 22518131557670912;114334\
    0281607 -47 22518131557667328;6422035049903 -50 22518131557666880;-42776943253601 -51 2251\
    8131557666817;794490208106043 -52 22518131557666816;4210441521731 -49 22518131557663744;22\
    4388833347931 -51 22518131557663296;143198072036931 -50 22518131557662848;18302248983485 -\
    51 22518131557662785;1051684703511533 -52 22518131557662784;-62483567358701 -50 2251813149\
    0562048;-27678846301025 -49 22518131490558464;6886196339783 -48 22518131490558016;-1450903\
    473551 -50 22518131490557960;-146442063454427 -51 22518131490557953;-360459799653721 -52 2\
    2518131490557952;250117991031923 -51 22518131490554880;-72380708063661 -50 225181314905544\
    32;74184359629469 -51 22518131490554376;-125727668223635 -50 22518131490553984;-2891677003\
    7913 -51 22518131490553921;-1244156446845959 -51 22518131490553920;-16259116306907 -50 225\
    18131490553872;-10938927632017 -50 22518131490553865;-110827430697143 -49 2251813149055386\
    4;61845402291817 -50 22518131490553858;-25855082853 -50 22518131490553857;-86771434368359 \
    -51 22518131488464896;-79561374220719 -51 22518131488461312;28872735951641 -51 22518131488\
    460808;-99723890363761 -51 22518131488460801;-82117144935977 -50 22518131488460800;-196739\
    92334567 -50 22518131488457224;134057566897999 -51 22518131488456720;23240261465183 -51 22\
    518131488456713;17118680210477 -46 22518131488456712;-6662289297905 -50 22518131488456706;\
    8533463914127 -52 22518131488456705;209563859101599 -51 22518131358441472;-2040162600331 -\
    48 22518131358437888;-5059321168095 -49 22518131358437440;52934296508613 -51 2251813135843\
    7384;44565669032445 -51 22518131358437377;634276530382331 -52 22518131358437376;-112161782\
    27543 -50 22518131358434304;7943209945047 -48 22518131358433856;53119461052669 -51 2251813\
    1358433800;93721471740285 -50 22518131358433408;2788397807425 -51 22518131358433345;109952\
    16600907 -50 22518131358433344;184848849738213 -51 22518131358433296;-46870483921745 -51 2\
    2518131358433289;105872154482283 -51 22518131358433288;-2341134830083 -47 2251813135843328\
    2;-7600930414905 -51 22518131358433281;3554202240261 -50 22518131356344320;-6307477746261\
    9 -50 22518131356340736;46902533631591 -51 22518131356340288;-7837806818581 -49 2251813135\
    6340232;119746754590587 -51 22518131356340225;-40041521306517 -50 22518131356340224;-12292\
    551491225 -50 22518131356337152;27520397538977 -49 22518131356336704;269480971043385 -51 2\
    2518131356336256;-44731442222197 -50 22518131356336193;12185033602491 -51 2251813135633619\
    2;10966260534071 -49 22518131356336144;101688103412675 -51 22518131356336130;3275852024918\
    5 -49 22518131354247168;-86773852387515 -50 22518131354243584;36656652105117 -51 225181313\
    54243136;46126801533285 -51 22518131354243080;-5919696188687 -47 22518131354243073;-190412\
    669890137 -50 22518131354243072;157584690391467 -51 22518131354240000;10305771690845 -49 2\
    2518131354239552;75444851413209 -51 22518131354239496;-136528217121 -49 22518131354239104;\
    -149911284567153 -51 22518131354239041;-210017607685985 -51 22518131354239040;321805838463\
    925 -51 22518131354238992;-52514324164533 -50 22518131354238985;-83197656423165 -49 225181\
    31354238984;-71008270356049 -51 22518131354238978;-8312392356423 -51 22518131354238977;164\
    1515087177 -51 22518131352150016;-18611777634961 -50 22518131352146432;35530297978425 -51 \
    22518131352145928;41534209111263 -50 22518131352145921;96778322351535 -51 2251813135214592\
    0;-12828912899183 -49 22518131352142848;59271955822451 -51 22518131352142344;750627096373\
    1 -48 22518131352141840;-21264651107835 -50 22518131352141833;89047680572319 -50 225181313\
    52141832;-15000554901549 -51 22518131352141826;8451571511865 -51 22518131352141825;1588626\
    65302439 -51 22518131350052864;-18616737001401 -50 22518131350049280;16504399252441 -49 22\
    518131350048832;4966858171135 -50 22518131350048776;50201116129359 -51 22518131350048769;3\
    05981179395787 -51 22518131350048768;-927105141339 -47 22518131350045696;67309655237431 -5\
    1 22518131350045248;132124431244341 -51 22518131350044800;-3708356087903 -47 2251813135004\
    4737;324450711019611 -51 22518131350044736;-16138663827373 -51 22518131350044688;-95974053\
    89277 -50 22518131350044674;10654338695519 -50 22518125050204672;-125340015683729 -51 2251\
    8125050201088;-104981608960431 -50 22518125050200584;23948487982149 -51 22518125050200577;\
    -24324581748797 -49 22518125050200576;4529612949921 -49 22518125050200066;1941740835777 -4\
    8 22518125046013952;3885626880729 -51 22518125046010368;-349173634689 -51 2251812504600986\
    4;3659397690855 -49 22518125046009857;34932774002317 -50 22518125046009856;16741270427763 \
    -51 22518125046006784;-10170603943423 -51 22518125046006280;3432532036421 -49 225181250460\
    06273;115256114300463 -52 22518125046006272;-1089748724451 -50 22518125046005762;371550222\
    27143 -51 22518124915990528;-299053639995 -49 22518124915986944;8837579924013 -50 22518124\
    915986440;45894946309403 -51 22518124915986433;51608319949215 -51 22518124915986432;-40510\
    567074647 -51 22518124915983360;-4259612468443 -48 22518124915982856;6225996694579 -51 225\
    18124915982849;-113223317259179 -51 22518124915982848;-36389842796727 -51 2251812491598235\
    2;-8875420118303 -48 22518124915982338;31771834372565 -49 22518124911796224;7737539906453 \
    -50 22518124911792640;4227051778625 -50 22518124911792136;-24576625176949 -51 225181249117\
    92129;-48756596837847 -51 22518124911792128;217137348891091 -51 22518124911789056;20212361\
    8838197 -51 22518124911788552;-9341105759141 -50 22518124911788545;70837897344621 -51 2251\
    8124911788544;11506700722559 -47 22518124911788048;-1277541815173 -50 22518124911788034;31\
    901068392625 -50 22518124844687360;-49550102833837 -50 22518124844683776;3821031244757 -4\
    9 22518124844683272;-46245831563917 -51 22518124844683265;-124513882721639 -51 22518124844\
    683264;56965906527745 -51 22518124844680192;40821690760225 -51 22518124844679688;909310984\
    8243 -51 22518124844679681;-21411681008533 -50 22518124844679680;-8160690854017 -50 225181\
    24844679184;-6942091891459 -50 22518124844679170;993495955853 -49 22518124840493056;-55853\
    287731673 -51 22518124840489472;3809145275761 -50 22518124840488968;1481455656481 -49 2251\
    8124840488961;9273885149079 -52 22518124840488960;-53556541083517 -51 22518124840485888;45\
    11254291727 -48 22518124840485384;-2384964348749 -50 22518124840485377;61501888631225 -51 \
    22518124840485376;-116321751932099 -51 22518124840484880;13379056250319 -51 22518124840484\
    866;42470684147213 -50 22518124838392320;3260462375373 -51 22518124838388736;285447766023\
    7 -50 22518124838388232;6664735304127 -50 22518124838388225;80560310231753 -52 22518124838\
    388224;-14702770495013 -51 22518124838387714;2778984548965 -51 22518122902721024;799879687\
    99461 -48 22518122902717440;86864376644901 -51 22518122902716992;333409647167957 -51 22518\
    122902716936;2349746170731505 -52 22518122902716928;88955704217531 -51 22518122902716544;1\
    1168731835607 -50 22518122902716481;538771724361231 -52 22518122902716480;-1070055446135 -\
    44 22518122898530304;-22881377995415 -51 22518122898526720;-1984787560977 -51 225181228985\
    26272;-30192260491041 -50 22518122898526209;263155469230517 -52 22518122898526208;81087454\
    99225 -50 22518122898522688;965056543137 -49 22518122898522240;11407793221665 -49 22518122\
    898522177;4198949973501 -52 22518122898522176;6108449717161 -47 22518122768506880;11562897\
    95927 -44 22518122768503296;-93916498081683 -51 22518122768502848;49997475456123 -50 22518\
    122768502785;-151500942190259 -50 22518122768502784;-159242194429855 -51 22518122768499712\
    \x3b-28992036907153 -50 22518122768499264;-79154072281261 -51 22518122768499208;3255520940\
    3133 -48 22518122768499200;64075206277943 -51 22518122768498816;78631916224689 -51 2251812\
    2768498760;-20552550662459 -51 22518122768498753;1013821623031445 -52 22518122768498752;21\
    9948670721 -50 22518122766406144;-7004164616173 -49 22518122766402560;-172043424914173 -5\
    1 22518122766402112;-5576521038813 -50 22518122766402056;-93071731692005 -49 2251812276640\
    2048;-52864905511973 -51 22518122766401664;38711699200899 -51 22518122766401601;-567071436\
    186115 -52 22518122766401600;62600184233573 -50 22518122764312576;13572514745835 -51 22518\
    122764308992;1430852874969 -49 22518122764308544;4375875419667 -49 22518122764308481;-3167\
    56880094083 -52 22518122764308480;-32750327121055 -49 22518122764305408;-34100278601631 -5\
    0 22518122764304960;12486960357441 -50 22518122764304904;-2033956197476507 -52 22518122764\
    304896;-5278751345285 -48 22518122764304512;32297618822775 -51 22518122764304456;-66545830\
    0009 -47 22518122764304449;-405922047728189 -51 22518122764304448;8710879763163 -50 225181\
    22760118272;43542977255817 -51 22518122760114688;-138095829517675 -51 22518122760114240;46\
    58920152337 -49 22518122760114177;20526528511151 -50 22518122760114176;-15877071548039 -5\
    1 22518122760111104;-5512669319847 -50 22518122760110656;-8200640197489 -50 22518122760110\
    600;11768832885907 -49 22518122760110592;-76747771804043 -50 22518122760110208;10117478929\
    581 -51 22518122760110152;816981262931 -51 22518122760110145;-84538170146705 -51 225181227\
    60110144;1339060823929 -47 22518064851460096;60503164389551 -51 22518064851456064;-4014094\
    269731 -47 22518064851456008;7865061703523 -50 22518064851456001;-22483467999023 -49 22518\
    064851456000;-6055072669779 -51 22518064851452032;126676340251723 -51 22518064851451920;16\
    1125931444779 -51 22518064851451906;-14832507047679 -51 22518064849362944;-15020891909297 \
    -51 22518064849358912;-62292075642013 -51 22518064849358849;-41005935073413 -51 2251806484\
    9358848;8040890388749 -51 22518064849354880;4010990955403 -50 22518064849354754;1192088026\
    58861 -52 22518064847265792;43265214050613 -51 22518064847261760;3159964123491 -47 2251806\
    4847261704;83133526651651 -52 22518064847261697;-27138971624623 -50 22518064847261696;8402\
    80060127 -50 22518064847257728;105663639197731 -52 22518064847257616;8415624594611 -49 225\
    18064847257602;-41510078252427 -51 22518064717242368;-1375188564919 -49 22518064717238784;\
    37335690918407 -50 22518064717238273;76024104244913 -51 22518064717238272;-7036081527051 -\
    51 22518064717235200;-1678361942619 -47 22518064717234178;-31000773926495 -51 225180647130\
    48064;-67278424458019 -50 22518064713044480;13309914555823 -51 22518064713044032;-87550918\
    810145 -51 22518064713043976;48734471499747 -51 22518064713043969;13138486414919 -49 22518\
    064713043968;-15197848146963 -51 22518064713040896;-1746539239 -45 22518064713040000;70603\
    7919879 -47 22518064713039888;27570931004231 -51 22518064713039874;63246498786055 -51 2251\
    8064710950912;15507464580407 -51 22518064710946880;2234545478329 -46 22518064710946817;-17\
    7742127749 -50 22518064710946816;-15407363869035 -51 22518064710942848;20849421082837 -50 \
    22518064710942722;-47788916449519 -51 22518064708853760;14856393514749 -50 225180647088501\
    76;-7638589993905 -51 22518064708849665;34587731127743 -51 22518064708849664;-185401922534\
    75 -50 22518064708846592;-16606652366133 -51 22518064708845570;-176754121333 -45 225180606\
    90710528;75124224663519 -52 22518060690706944;5261953150577 -48 22518060690706496;-7273246\
    09731 -46 22518060690706433;570025153304985 -52 22518060690706432;22777510894089 -50 22518\
    060690703360;53411788596355 -50 22518060690702912;3864304506503 -49 22518060690702849;3278\
    79519922733 -51 22518060690702848;16077648559917 -52 22518060690702464;35345500459133 -51 \
    22518060556492800;38455351847591 -51 22518060556489216;2847726182473 -47 22518060556488768\
    \x3b-98390509634537 -50 22518060556488712;-7646999627753 -49 22518060556488705;-2354137418\
    94635 -52 22518060556488704;-65731052798389 -50 22518060556485632;-165149930861499 -51 225\
    18060556485184;-9612596356271 -50 22518060556485128;-8429220740559 -49 22518060556485121"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-\
    50601405140573 -49 22518060556485120;9299603194375 -51 22518060556484736;61845402291817 -5\
    0 22518060556484624;-2341134830083 -47 22518060556484610;-11294925482161 -51 2251806055439\
    5648;107908034779001 -52 22518060554392064;-24780660736015 -50 22518060554391616;708627516\
    74615 -51 22518060554391553;-71055778490771 -49 22518060554391552;115551978539677 -51 2251\
    8060554388480;22742193869593 -49 22518060554388032;31544356441203 -51 22518060554387969;23\
    4557459223599 -51 22518060554387968;47098767235769 -49 22518060554387584;-25096638525507 -\
    51 22518060554387458;-1130439745319 -50 22518060552298496;-20852491517509 -51 225180605522\
    94912;21097550278189 -51 22518060552294464;142572547664955 -51 22518060552294408;373450979\
    5391 -51 22518060552294401;64981673732433 -49 22518060552294400;992416179589 -46 225180605\
    52291328;-557243293203 -50 22518060552290880;3850925528071 -49 22518060552290824;707692316\
    45605 -51 22518060552290816;-6662289297905 -50 22518060552290320;-589162295791 -45 2251806\
    0422275072;23170424756455 -50 22518060422271488;2809827001233 -47 22518060422271040;647124\
    57896033 -51 22518060422270977;-523478214280373 -52 22518060422270976;157643777107117 -51 \
    22518060422267904;68595215559917 -51 22518060422267456;-2195764575327 -51 2251806042226739\
    3;-176021533271075 -51 22518060422267392;4715912849073 -51 22518060422267008;1016881034126\
    75 -51 22518060422266882;38236522901797 -49 22518060418080768;-168250518933409 -51 2251806\
    0418077184;3972076587231 -47 22518060418076736;148677934286815 -51 22518060418076680;14577\
    906614371 -50 22518060418076673;-124528478526291 -52 22518060418076672;-30418259757387 -5\
    1 22518060418073600;13235112750891 -49 22518060418073152;-124519587014541 -51 225180604180\
    73096;-19159500481361 -51 22518060418073089;-407466071666367 -51 22518060418073088;-121372\
    781421347 -51 22518060418072704;-22955815915271 -50 22518060418072592;-15000554901549 -51 \
    22518060418072578;21018393111077 -51 22518060413886464"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem leftWindowLength2 :
    EN.Certificate.ReplayResidualRows.Merge04Part0056Slice002.rows.length = 212 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0056.rows.drop 982).take 88) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0056Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0056Slice002.rows).drop 470).take 88 := by
  have h := PrefixCheckMain.two 470 88
    EN.Certificate.ReplayResidualRows.Merge04Part0056Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0056Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge05Part0028Slice015.leftWindowLength2 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0057.rows.drop 6897).take 503) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0057Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0057Slice014.rows).drop 241).take 503 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 241 503 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0057Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice015.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 591
    (certificateNumeral% "104866118799941161761170793009668763757909259964931576220762835900227\
    7676561749420858630155887944565542561820736838494230652294501249188018738041770000924543\
    2538345301434678098520365300704772832400909204232727905788330334870617547866683983765574\
    3484360940107213909622108671050056103921386160321715347937187173")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0056.rows.drop 982).take 88)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0057.rows.drop 6897).take 503) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0028Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0028Slice016



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "69867232963085 -51 22518060413882880;\
    14585822965009 -51 22518060413882432;11189630358411 -51 22518060413882369;-43827543110577 \
    -49 22518060413882368;14497600081239 -49 22518060413879296;134920182311513 -52 22518060413\
    878848;-41101147650759 -51 22518060413878785;302933614800533 -52 22518060413878784;5582922\
    9048793 -52 22518060413878400;-9597405389277 -50 22518060413878274;7086927833169 -50 22518\
    030351212544;-16279251855199 -50 22518030351208512;89959040899461 -51 22518030351208449;10\
    70158871445253165325 -77 22518030351208448;-15140171228257 -51 22518030351204928;391270175\
    85793 -51 22518030351204480;-24971772965451 -51 22518030351204417;897868865468208801769 -7\
    7 22518030351204416;4626953656999 -50 22518030351204361;-1773008132045 -48 225180303512043\
    54;-303347843215747468821 -74 22518030351204353;-75245392075732883857597762017 -103 225180\
    30351204352;118076972563821 -52 22518030349115392;67370762696955 -51 22518030349111808;488\
    16195635091 -52 22518030349111297;2424322477659720794189 -77 22518030349111296;12647124012\
    8467 -52 22518030349108224;-3244067658011 -50 22518030349107713;467251260500196632815 -76 \
    22518030349107712;-8813098448935 -50 22518030349107209;164933153251711 -52 225180303491072\
    02;-61588759907915241937 -76 22518030349107201;60381665467344632906697504365 -102 22518030\
    349107200;-3736027073077 -50 18014533811437634;-4516195913961 -51 18014533811437571;-11544\
    8018506547 -51 18014533811437570;-1289838190657 -48 18014533811437569;99965218521 -48 1801\
    4533803050496;879553463193 -51 18014533803049992;11486245766587 -50 18014533803049985;2766\
    2499510099 -50 18014533803049984;-719965281095 -51 18014533803049488;259312091819 -46 1801\
    4533803049474;86465809229749 -52 18014533803049472;1440330554211 -49 18014533803048984;226\
    3433754221 -49 18014533803048976;-4132057768835 -51 18014533803048968;17480845153049 -52 1\
    8014533803048963;61197132104353 -51 18014533803048962;22490970040561 -52 18014533803048961\
    \x3b2379174870433 -50 18014533800952448;10283983742829 -50 18014533800952000;460682188293\
    3 -50 18014533800951936;16445607037657 -51 18014533800951872;-3736027073077 -50 1801446515\
    6973184;-128540561430497 -51 18014465156972736;-9763453410451 -51 18014465156972680;-90604\
    013833283 -50 18014465156972673;-276927714058799 -50 18014465156972672;-30306765710055 -5\
    0 18014465156972624;-79150243613619 -51 18014465156972617;-94169820565799 -51 180144651569\
    72616;-25624807410245 -50 18014465156972610;-264568472954633 -51 18014465156972609;-164542\
    24197047 -51 18014465156972608;-6681694497267 -51 18014465156972554;-16053773015847 -50 18\
    014465156972547;-386280634947791 -51 18014465156972546;-16048642236939 -51 180144651569725\
    45;129174906606135 -51 18014465154875584;43333779270425 -49 18014465154875528;157185785309\
    87 -51 18014465154875521;127200339429399 -50 18014465154875520;3223515030445 -48 180144651\
    54875472;24459167402605 -51 18014465154875465;118282009301653 -51 18014465154875464;880054\
    6499795 -50 18014465154875458;96926577179841 -51 18014465154875457;6662120504725 -51 18014\
    465154875456;-51234173443909 -50 18014465154875416;1598367958511 -47 18014465154875409;398\
    643091965189 -51 18014465154875408;12867717643293 -51 18014465154875402;33971100946063 -5\
    2 18014465154875400;-18142426100367 -51 18014465154875395;23323213825025 -51 1801446515487\
    5394;956102709765 -52 18014465154875393;-15821639161637 -49 18014465152779776;114862457665\
    87 -50 18014465152779328;-101398344145351 -51 18014465152779265;8232497790337 -49 18014465\
    152779264;259312091819 -46 18014465152778880;-66970702299535 -51 18014465152778761;-221128\
    69846305 -50 18014465152778754;-3153824789903 -45 18014465152778753;53688022463565 -52 180\
    14465152778752;17480845153049 -52 18014465152778432;61197132104353 -51 18014465152778368;2\
    2490970040561 -52 18014465152778304;-27468933304183 -51 18014465152778250;1751475351859 -4\
    9 18014465152778243;-60220873266247 -50 18014465152778242;-11145646357861 -51 180144651527\
    78241;4052474544545 -48 18014465150682624;61660445412089 -51 18014465150682120;-3287166667\
    799 -49 18014465150682113;113530315037959 -51 18014465150682112;19246190731373 -49 1801446\
    5150681616;38003309492313 -51 18014465150681609;477746182387545 -51 18014465150681608;-485\
    7297291401 -51 18014465150681602;-1804844421729 -47 18014465150681601;-6985907805863 -51 1\
    8014465150681600;-33615590784235 -51 18014465150681112;5543977483207 -51 18014465150681105\
    \x3b106406774762271 -50 18014465150681104;-10342810361697 -51 18014465150681098;1351295725\
    319 -50 18014465150681096;29216647104805 -51 18014465150681091;24835563953937 -50 18014465\
    150681090;-1170862716507 -50 18014465083573760;879553463193 -51 18014465083573312;-2147660\
    38971 -51 18014465083573256;-21496302682405 -51 18014465083573249;111600355042919 -51 1801\
    4465083573248;-719965281095 -51 18014465083572864;6149735669069 -49 18014465083572752;-211\
    18834991901 -51 18014465083572745;113405366936937 -51 18014465083572744;-7355464637343 -5\
    0 18014465083572738;-39839303826621 -50 18014465083572737;-2234437268465 -51 1801446508357\
    2736;1440330554211 -49 18014465083572416;2263433754221 -49 18014465083572352;-413205776883\
    5 -51 18014465083572288;22391515701521 -51 18014465083572248;-11574219223175 -51 180144650\
    83572241;-14051384391519 -49 18014465083572240;-9987928135823 -51 18014465083572234;-49742\
    97671455 -50 18014465083572232;10849832080987 -50 18014465083572227;158888330124731 -51 18\
    014465083572226;4156031906639 -50 18014465083572225;2379174870433 -50 18014465081475712;10\
    283983742829 -50 18014465081475264;4606821882933 -50 18014465081475200;16445607037657 -51 \
    18014465081475136;-9369060690005 -51 18014463009488976;24465717749561 -51 1801446300948896\
    9;72733753132835 -51 18014463009488968;-110055558878555 -50 18014463009488962;-12081350650\
    377 -48 18014463009488961;8100605482147 -49 18014463009488906;-76632488461017 -50 18014463\
    009488899;-229648625859421 -49 18014463009488898;-9979437554355 -51 18014463009488897;-117\
    250798881441 -51 18014463005296128;45090762116051 -51 18014463005295680;-51128284915239 -5\
    1 18014463005295617;44815108814963 -48 18014463005295616;17772228406153 -50 18014463005295\
    232;5875141722101 -51 18014463005295169;-21041034095265 -50 18014463005295113;804070636716\
    23 -51 18014463005295106;-151274829421437 -50 18014463005295105;35798006686513 -52 1801446\
    3005295104;-43569872903261 -51 18014463005294784;139751792781 -48 18014463005294721;-71318\
    602241001 -51 18014463005294720;-322869877275 -50 18014463005294658;32666630014123 -50 180\
    14463005294657;956102709765 -52 18014463005294656;8587292913005 -50 18014463005294602;3118\
    1728092583 -49 18014463005294595;-294719744740825 -51 18014463005294594;3460435535331 -50 \
    18014463005294593;-1705856122367 -48 18014463003197968;36890021341721 -51 1801446300319796\
    1;116691757121945 -50 18014463003197960;11820134983547 -51 18014463003197576;-74558153440\
    3 -49 18014463003197520;5320461659241 -50 18014463003197512;-27967740499411 -50 1801446300\
    3197464;34840799241265 -51 18014463003197457;-17644559281163 -50 18014463003197456;2558956\
    009109 -51 18014463003197450;-2196447341123 -49 18014463003197448;8213025119807 -51 180144\
    63003197443;14089561622717 -49 18014463003197442;-61502159416013 -50 18014430862247424;230\
    06139680631 -51 18014430862246920;-27397761746963 -48 18014430862246913;-265112263246133 -\
    50 18014430862246912;-13357999980689 -50 18014430862246416;-49587371393841 -51 18014430862\
    246409;20881324127125 -49 18014430862246408;-166057677462007 -51 18014430862246402;-331467\
    464204839 -50 18014430862246401;-6135518671791 -51 18014430862246400;-27375395111263 -50 1\
    8014430862245912;7883764280897 -51 18014430862245905;-307408573305605 -51 1801443086224590\
    4;1825034311663 -51 18014430862245898;-15647950422723 -51 18014430862245896;12206601018437\
    7 -51 18014430862245891;-546793323198039 -51 18014430862245890;8521674307995 -51 180144308\
    60150272;6620737938733 -49 18014430860149768;51426522219499 -51 18014430860149761;28733661\
    987133 -52 18014430860149760;25419873761731 -51 18014430860149264;39420393555187 -50 18014\
    430860149257;94012340386619 -51 18014430860149256;51739802911977 -51 18014430860149250;129\
    313974347891 -49 18014430860149249;10079023989097 -51 18014430860149248;7616982079601 -51 \
    18014430860148760;9952466073539 -51 18014430860148753;3805136926773 -47 18014430860148752;\
    3712068772437 -51 18014430860148746;-26906262528729 -52 18014430860148739;105346417957199 \
    -52 18014430860148738;11436977323831 -51 18014430860148737;143433908698099 -51 18014430728\
    029696;48870437861759 -49 18014430728029248;16876922536177 -49 18014430728029185;278274730\
    451175 -51 18014430728029184;-8313955792993 -50 18014430728028800;22429389539475 -49 18014\
    430728028737;-175140196030381 -51 18014430728028736;110973731483997 -51 18014430728028674;\
    42128479798407 -48 18014430728028673;6662120504725 -51 18014430728028672;-18347104310391 -\
    49 18014430728028352;53929276460601 -51 18014430728028289;246431294150241 -51 180144307280\
    28288;41474767732581 -51 18014430728028226;16513107122177 -51 18014430728028224;-681691557\
    9983 -50 18014430728028163;160248295530581 -51 18014430728028162;-34735356684519 -50 18014\
    430725932544;-46875407507361 -50 18014430725932096;59324617818771 -51 18014430725932040;-4\
    7513754652107 -50 18014430725932033;146998621273723 -51 18014430725932032;-99736104964953 \
    -51 18014430725931648;-1973535267943 -45 18014430725931585;-448913667976783 -51 1801443072\
    5931584;21938547147987 -51 18014430725931536;-6892137297257 -51 18014430725931529;71272179\
    624499 -51 18014430725931528;2089046759145 -49 18014430725931522;-153180363127033 -49 1801\
    4430725931521;-2657592078649 -50 18014430725931520;-38004178725 -47 18014430725931200;-101\
    14288121021 -50 18014430725931137;-30164638769031 -48 18014430725931136;-23850019877665 -5\
    1 18014430725931074;-11145646357861 -51 18014430725931072;1064716878069 -47 18014430725931\
    032;-2445415568259 -51 18014430725931025;22343815631723 -48 18014430725931024;-15199374172\
    21 -49 18014430725931018;4156031906639 -50 18014430725931016;2513012008969 -46 18014430725\
    931011;-179079307033845 -50 18014430725931010;-15927802797143 -51 18014430725931009;508378\
    45897189 -52 18014430723835392;-15400072871397 -51 18014430723834888;80582775068795 -52 18\
    014430723834881;14173726847733 -51 18014430723834880;11237316881635 -51 18014430723834384;\
    14966579276205 -51 18014430723834377;-124152980002909 -51 18014430723834376;13761488088135\
    1 -52 18014430723834370;115454913620687 -51 18014430723834369;-12975962862797 -51 18014430\
    723834368;154407277409 -43 18014430723833880;-18204656934095 -51 18014430723833873;-487536\
    41614989 -50 18014430723833872;-2216601276461 -48 18014430723833866;-4974297671455 -50 180\
    14430723833864;39262314388219 -51 18014430723833859;154894423683849 -51 18014430723833858;\
    19174788986915 -52 18014430723833857;17720605886463 -51 18014430721738240;85011139556613 -\
    51 18014430721737792;16703557024585 -51 18014430721737729;61233175587401 -50 1801443072173\
    7728;85932194486295 -51 18014430721737344;96925080208035 -51 18014430721737281;53335990696\
    4185 -51 18014430721737280;28257700138637 -51 18014430721737218;20172801880291 -49 1801443\
    0721737217;-6985907805863 -51 18014430721737216;-40185652091847 -51 18014430721736896;2166\
    0741959805 -51 18014430721736833;223809221816509 -51 18014430721736832;1027734807637 -48 1\
    8014430721736770;1351295725319 -50 18014430721736768;7861248511297 -50 18014430721736707;1\
    19352314695843 -51 18014430721736706;-7808795777229 -48 18014426567279232;-11603584620616\
    5 -51 18014426567279169;-48151602162659 -51 18014426567279168;-247666071507653 -51 1801442\
    6567278784;-46898614596427 -49 18014426567278728;-17032489333369 -51 18014426567278721;-16\
    06720365841685 -51 18014426567278720;-2880695494997 -45 18014426567278672;-32175678601027 \
    -50 18014426567278665;-2140396533192907 -52 18014426567278664;134072174966463 -51 18014426\
    567278658;-25517743383687 -52 18014426567278657;-1375117166422709 -52 18014426567278656;-8\
    8763607785685 -51 18014426567278595;15281342446731 -51 18014426567278594;252419839424503 -\
    52 18014426565182976;32832029567477 -52 18014426565182528;1016157914089 -49 18014426565182\
    472;105623760549795 -51 18014426565182465;162875048227819 -51 18014426565182464;-534901075\
    47851 -52 18014426565182080;7649139270193 -51 18014426565182024;-17512378585037 -49 180144\
    26565182017;-38860526527787 -52 18014426565182016;124003079789447 -52 18014426565181968;31\
    988335425091 -51 18014426565181961;14769770021519 -51 18014426565181960;137466880845731 -5\
    2 18014426565181954;314827846189453 -51 18014426565181953;895853733117465 -52 180144265651\
    81952;49540814351605 -51 18014426565181632;1539626274457 -50 18014426565181576;23513258877\
    397 -51 18014426565181569;-169639784225609 -52 18014426565181568;38076412095071 -51 180144\
    26565181520;-12742066799267 -50 18014426565181513;-275234525795159 -52 18014426565181512;2\
    08742333101303 -52 18014426565181506;369726485527451 -52 18014426565181505;71114756552347 \
    -48 18014426565181504;-23240762678853 -51 18014426565181443;70721704538489 -51 18014426565\
    181442;10767675468489 -50 18014426430965248;-2366816788075 -45 18014426430964800;164499314\
    38629 -50 18014426430964744;63654436748143 -51 18014426430964737;859751350295339 -52 18014\
    426430964736;-2148567877671 -50 18014426430964352;22216749034073 -50 18014426430964296;-73\
    595550155973 -50 18014426430964289;-117735869726221 -51 18014426430964288;63954443907519 -\
    50 18014426430964240;-9683292724941 -50 18014426430964233;-115673561208063 -52 18014426430\
    964232;7110398803337 -49 18014426430964226;-45206350161825 -49 18014426430964225;-35297462\
    497011 -48 18014426430964224;8959596866505 -51 18014426430963904;12681312720101 -50 180144\
    26430963848;-49527194787335 -50 18014426430963841;-12874663425189 -52 18014426430963840;-1\
    0623553439697 -51 18014426430963792;-61552673957065 -50 18014426430963785;438192148695783 \
    -52 18014426430963784;8846868577149 -49 18014426430963778;-440648691514133 -52 18014426430\
    963777;-493986048092729 -52 18014426430963776;-61657206125905 -50 18014426430963736;-14857\
    8409467419 -50 18014426430963728;-3134365701585 -50 18014426430963715;46880483046557 -51 1\
    8014426430963714;18582113591245 -50 18014426426770048;7200540732039 -51 18014426426769985;\
    795595731044047 -52 18014426426769984;-24852678617457 -52 18014426426769600;4247378723931\
    9 -50 18014426426769544;-17813278878199 -51 18014426426769537;159915366144761 -52 18014426\
    426769536;21652953981135 -50 18014426426769488;-6856560758013 -50 18014426426769481;293635\
    349411515 -52 18014426426769480;14442049504249 -51 18014426426769474;-232828786149699 -52 \
    18014426426769473;148309741188447 -50 18014426426769472;27100422602505 -51 180144264267694\
    11;37518946457755 -51 18014426426769410;57574599225163 -52 18014413543966208;-477074963829\
    41 -51 18014413543965704;121809655550465 -52 18014413543965697;21222513736865 -49 18014413\
    543965696;-214048212561151 -51 18014413543965256;-161763034096197 -51 18014413543965200;-6\
    1492515806903 -50 18014413543965193;-784601482046653 -51 18014413543965192;72825334655631 \
    -52 18014413543965186;-34866351055381 -50 18014413543965185;-78933422088391 -50 1801441354\
    3965184;50604123474795 -51 18014413543964752;11086364900975 -51 18014413543964696;-6714111\
    785351 -51 18014413543964689;-131486279609759 -50 18014413543964688;-4976365691523 -50 180\
    14413543964682;-15927802797143 -51 18014413543964680;23230487168909 -50 18014413543964675;\
    130621446106543 -50 18014413543964674;19174788986915 -52 18014413543964673;15110332272103 \
    -49 18014413541869056;-58493669228321 -51 18014413541868608;11400917705813 -49 18014413541\
    868545;-270662521707119 -52 18014413541868544;16983378958575 -51 18014413541868160;1157472\
    90815721 -51 18014413541868097;285530032907325 -51 18014413541868096;-207433156409 -50 180\
    14413541868041;202976663042661 -52 18014413541868034;94279210382971 -50 18014413541868033;\
    403841505637191 -52 18014413541868032;12241866953739 -52 18014413541867712;277348001159 -5\
    0 18014413541867649;-194593345556043 -52 18014413541867648;6368798149993 -50 1801441354186\
    7586;11436977323831 -51 18014413541867584;-6488204011695 -48 18014413541867523;-1629036021\
    65855 -51 18014413541867522;16834305617129 -52 13510813916594432;-1019752488197 -51 135108\
    13916594369;12916654160529 -50 13510813916594368;2487048388675 -50 13510813916594306;-6552\
    3705399069 -51 13510813916594305;9504390740827 -52 13510813916594304;-5687836461569 -51 13\
    510813916594243;65911830587907 -51 13510813916594242;-1092785778903 -48 13510813916594241;\
    31102828682865 -52 13510813916594240;-4972084579483 -51 13510813916594180;-17967861833977 \
    -50 13510813916594179;-10223532431027 -50 13510813916594178;-322373701679 -51 135108139165\
    94177;-587942068595 -47 13510813914497168;-27815244343211 -51 13510813914497112;-955234391\
    1247 -51 13510813914497104;-1742015900941 -48 13510813914497096;-15408415940199 -51 135108\
    13914497056;1612509923331 -49 13510813914497048;-3096285039531 -50 13510813914497040;14888\
    874635433 -51 13510813914497032;-36835369378613 -52 13510805326659840;-57142883054937 -51 \
    13510805326659777;-27906809186343 -48 13510805326659776;-105235356172049 -51 1351080532665\
    9721;-15421745279007 -51 13510805326659714;-100899341947599 -48 13510805326659713;-6699429\
    308463 -52 13510805326659712;-21334465002975 -50 13510805326659658"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-141727499611569 -49 13\
    510805326659657;69329020624003 -51 13510805326659651;-41276530164153 -48 13510805326659650\
    \x3b-776155887948875 -50 13510805326659649;-33496828235017 -52 13510805326659648;-23757488\
    36241 -51 13510805326659602;-20707371918543 -50 13510805326659595;-17082098605821 -48 1351\
    0805326659594;54215710205145 -51 13510805326659588;11967480268679 -48 13510805326659587;-2\
    94239183136579 -50 13510805326659586;-107005148353 -49 13510805326659585;131322364366871 -\
    52 13510805324562688;197658401224633 -52 13510805324562632;31238814603451 -50 135108053245\
    62625;2939496768891 -46 13510805324562624;148351529866275 -51 13510805324562576;3381969250\
    6329 -50 13510805324562569;92246958312813 -49 13510805324562568;104094487238449 -51 135108\
    05324562562;37196276215405 -48 13510805324562561;865976382876059 -52 13510805324562560;424\
    15048760731 -52 13510805324562520;177126343994363 -52 13510805324562513;199406515462483 -5\
    1 13510805324562512;181450986285695 -52 13510805324562506;302946357321849 -50 135108053245\
    62505;2871887695140995 -52 13510805324562504;25586393898089 -50 13510805324562499;26754937\
    5021055 -51 13510805324562498;542287646731835 -51 13510805324562497;-5536688220397 -51 135\
    10805324562496;6307788026973 -48 13510805324562464;-31418174807011 -51 13510805324562457;-\
    17740509173121 -47 13510805324562456;75884167318653 -52 13510805324562450;8581905839159 -4\
    8 13510805324562449;1022788416909535 -52 13510805324562448;-9657690865745 -50 135108053245\
    62443;-12656029013759 -50 13510805324562442;-6495646100401 -50 13510805324562440;607658237\
    97585 -52 13510805324562436;140751921096169 -51 13510805324562435;274939172342605 -51 1351\
    0805324562434;126592942446871 -52 9007201402224659;39135397292497 -52 9007201402224658;142\
    65267971537 -50 9007201402224652;-40877131123207 -51 9007201402224651;3292827519435 -52 90\
    07201402224650;-4246019475137 -49 9007201402224649;16498755045415 -52 9007201402224645;-38\
    29787458715 -51 9007201402224644;39437109401839 -52 9007201402224643;-11454210873317 -52 9\
    007201402224642;35062616120401 -52 9007201402224641"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 511 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0056.rows.drop 1070).take 166) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0056Slice002.rows).drop 46).take 166 := by
  have h := PrefixCheckMain.one 46 166 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0056Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0056Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge05Part0028Slice015.leftWindowLength2 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0057.rows.drop 7400).take 486) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0057Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0057Slice015.rows).drop 232).take 486 := by
  have h := PrefixCheckMain.two 232 486 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0057Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0057Slice015.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 652
    (certificateNumeral% "177105728818010846375652735406497903130437402160555077314580222355743\
    1719618922565610328303626264841070168644683512883796203261288254505243573354944361437841\
    1279993004811209808950530860787218204370103251169890068470238459691842102652969922505467\
    26349421053710958800420066785836359497587518416384612117075541")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0056.rows.drop 1070).take 166)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0057.rows.drop 7400).take 486) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0028Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0023



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0046.source ++
    EN.Certificate.ReplayResidualRows.Merge04Part0047.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (379, 133, 0), (333, 318,
    (certificateNumeral% "913113973044153860510132502838120079804865349815694104936942684639122\
    5360011421355470358802939889002367305583444247583920645889078887515030404089062340255526\
    6303917215737889404874859896336292434338910054202152523805770450290332341737083709703750\
    143554456658558241706530926159968341448613879533538068579833173")
    ), (319, 345,
    (certificateNumeral% "970183467665770983785049571608283471648304502895425612315199440935274\
    8361416720108865445629153424088840031708793622084826187584202360065496707069030714695752\
    1317846902440251054861204473799579317571407816588086931619760081502906309690129495292188\
    282241808565115356369544974995820656027392338429547261020217877")
    ), (472, 234,
    (certificateNumeral% "902361129278997359563090336255595287584836539639544311414982958180892\
    4414881830642467409636822242437900080840089182602453051607561989089615252759057417066826\
    9709525818059839103001304151757907346884093602804987234411443523818787916481435786289072\
    881618514933449639040743492762080892526297497349621718272018968")
    ), (393, 275,
    (certificateNumeral% "116223625040239333422799224929906025341147694811267090540496761198688\
    8598738562732423757714238511841718761101237138139271203384125221328331597002709091158717\
    2969267542092773579677532625676984733576190278361296605596114378341623921310492419552198\
    9826073798312085527472744230312740544860710215987402195199328800")
    ), (372, 303,
    (certificateNumeral% "305753915564968644889367915393353598285318137532875160481629499740837\
    0634388051144433525771338723546999835856155451521550977164584919231153328522771702603339\
    1461884712426825162933816174319112461272331947578370681897842119390871803047449067293490\
    8440484859214470793354605505117602113423446")
    ), (187, 415,
    (certificateNumeral% "372492710369678705506674774107358412172415924592016749053243396273281\
    1885747771006599403522249815292768262123853649466806206058642768416672328599498304213429\
    3031218179056194065884994472088086673531455276959906691091882276752590655100490017284642\
    13")
    ), (272, 405,
    (certificateNumeral% "332924456387277461619119975096734127210320885026076910426258192390331\
    0400076101671272608414619453139729797938776586601910169407640616291519053809189214222381\
    0234827945414518024470911071480520230191756281235968476702224717403226477642060631190822\
    2112462154306508117")
    ), (92, 476,
    (certificateNumeral% "655683261621992359127138647621057961261724493204512554579552770986989\
    8570766435784020245823562542932166810795667506492497817609915291354934299875673517676047\
    2869044123685066946589803383005930030194620155768103279561973877448638781333469369664193\
    32624154607765062939910474005500055808892803835391250544363041")
    ), (71, 327,
    (certificateNumeral% "472045317393374405282942520970158906182459092915061267489277260906089\
    3864910649940382086821017906205765871165593552526319870770145229837441252129375686244487\
    4451300662975327244797136262782122284629"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice024.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge04Part0046.rows
    EN.Certificate.ReplayResidualRows.Merge04Part0047.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge04Part0046.rows.drop 10570 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0046Slice020.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge04Part0047.rows.drop 3231 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0047Slice006.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge05Part0023Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0023Slice024.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge04Part0046.checked.append
    EN.Certificate.ReplayResidualRows.Merge04Part0047.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge04Part0046.rows
      EN.Certificate.ReplayResidualRows.Merge04Part0047.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge04Part0046.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge04Part0047.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge04Part0046.rows
      EN.Certificate.ReplayResidualRows.Merge04Part0047.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge05Part0023
end
end
