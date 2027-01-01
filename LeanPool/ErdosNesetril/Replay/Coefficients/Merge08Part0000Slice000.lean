/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge07Part0000

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge08Part0000Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0007Slice000.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge05Part0007Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice001.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice001.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.rows.drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice002.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice002.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 1024).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.rows.drop 0).take 512 := by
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
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 1024).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice003.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice003.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 1536).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.rows.drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 1536).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice004.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice004.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 2048).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.rows.drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 2048).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice005.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge06Part0003Slice005.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 2560).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.rows.drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 2560).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 3072).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.rows.drop 0).take 512 := by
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
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 3072).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 3584).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 3584).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 4096).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 4096).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 4608).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 4608).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 5120).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 5120).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 5632).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 5632).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 6144).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 6144).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 6656).take 512) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.rows.drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 6656).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5028463 -26 44940289;-1968373 -26 44\
    940288;-2968401 -26 44938735;-4637933 -26 44938671;-12951475 -26 44938669;30869 -23 449386\
    07;-16573319 -26 44938605;-4694683 -24 44938603;-5520615 -26 44938543;-4153075 -25 4493854\
    1;-12225157 -26 44938539;-4243459 -24 44938537;-445953 -25 44938511;-115933 -21 44938509;-\
    2868563 -25 44938505;-2028051 -25 44938504;-20833515 -26 44938445;-2068907 -24 44938443;-3\
    7020693 -26 44938441;-4335565 -26 44938440;-8902233 -26 44938438;-32234631 -26 44938415;-2\
    1709915 -25 44938413;-1495175 -23 44938411;-2685079 -24 44938409;-16264337 -26 44938408;-1\
    1149427 -26 44938406;-29301613 -26 44938405;-347085 -25 44938351;-8871639 -26 44938349;212\
    249 -26 44938347;-6210729 -26 44938345;-750135 -23 44938344;-3692371 -26 44938342;-1363564\
    3 -26 44938341;-2325811 -24 44938339;-3069733 -25 44938319;-9794891 -25 44938317;-2038541\
    9 -26 44938315;-12607341 -26 44938313;377705 -24 44938312;-2689343 -23 44938310;-8792791 -\
    25 44938309;-2692277 -25 44938307;-9069867 -25 44938306;-4374551 -25 44938255;-24063411 -2\
    6 44938253;-1048057 -22 44938251;-12257239 -26 44938249;-4392647 -25 44938248;-2968829 -2\
    6 44938246;-10143827 -26 44938245;-6264375 -26 44938243;-12907087 -26 44938242;-1184283 -2\
    4 44938240;-2682933 -26 44937711;-2329115 -26 44937519;-235599 -22 44937517;-9001165 -25 4\
    4937513;2055187 -26 44937487;271229 -25 44937485;-1854483 -26 44937481;-3889585 -24 449374\
    80;-9358049 -24 44937417;-2428587 -25 44937416;-2053945 -23 44937414;-1924311 -26 44937391\
    \x3b-736923 -26 44937385;9947423 -26 44937384;4776299 -26 44937382;-5725047 -26 44937381;-\
    27565 -26 44937295;-1275487 -24 44937293;-385679 -22 44937291;2142539 -26 44937289;215960\
    5 -26 44937288;-379515 -25 44937286;-6163683 -26 44937285;-395361 -24 44937283;-2538537 -2\
    5 44937282;-15565917 -25 44932591;-8103593 -24 44932527;-9944717 -26 44932525;-1688705 -2\
    5 44932463;-1139843 -25 44932461;-552891 -26 44932459;-120117 -24 44932399;-4618103 -26 44\
    932397;-431055 -26 44932395;-6917083 -25 44932393;-12695863 -25 44932367;-4717643 -26 4493\
    2365;-8086485 -25 44932361;-16500857 -26 44932360;-3780861 -26 44932301;-618693 -26 449322\
    99;-2011941 -26 44932297;-166681 -25 44932296;-192955 -25 44932294;-64994463 -26 44932271;\
    -40248245 -26 44932269;-32893847 -26 44932267;2059101 -25 44932265;-5155595 -25 44932264;7\
    51503 -25 44932262;-6609881 -24 44932261;-704609 -21 44932175;-26706011 -26 44932173;-3853\
    317 -25 44932171;-18919785 -26 44932169;-461067 -21 44932168;22217 -24 44932166;-3129761 -\
    24 44932165;-13809715 -26 44932162;-11634299 -25 44932143;-143237 -24 44932141;-104831 -2\
    0 44932139;693447 -25 44932137;-4346203 -25 44932136;-759517 -25 44932134;-555925 -24 4493\
    2133;-3155795 -26 44932130;1282595 -26 44932129;-17255383 -25 44932111;-1136309 -24 449321\
    09;-1222955 -26 44932107;-8318721 -25 44932105;-10490961 -25 44932104;1002487 -26 44932102\
    \x3b-11180571 -26 44932101;-22185447 -26 44932098;-5116359 -26 44932097;-12434515 -26 4493\
    2096;-3955481 -25 44931567;-14579201 -25 44931503;-10365695 -26 44931501;-1807219 -26 4493\
    1439;-671597 -25 44931437;530239 -25 44931435;-1206239 -25 44931375;-768451 -24 44931373;-\
    65329 -21 44931371;-3501269 -26 44931369;2958493 -26 44931343;-260831 -21 44931341;-227508\
    7 -24 44931337;-13216645 -26 44931336;-4868919 -26 44931277;-2148179 -26 44931275;-297047\
    7 -26 44931273;-388065 -26 44931272;-1486931 -26 44931270;-30552405 -26 44931247;-4192993 \
    -23 44931245;-1588939 -22 44931243;-22055525 -26 44931241;-2801961 -26 44931240;2629549 -2\
    6 44931238;-2812563 -25 44931237;266153 -23 44931151;-7767077 -24 44931149;-1148601 -23 44\
    931147;3002485 -26 44931145;2814433 -25 44931144;-426335 -25 44931142;-3621519 -26 4493114\
    1;1084153 -24 44931138;-5874675 -24 44931119;-4014081 -26 44931117;-4686103 -25 44931115;-\
    5786267 -26 44931113;-1682509 -25 44931112;-356367 -24 44931110;-3959747 -26 44931109;-279\
    6521 -25 44931106;718437 -25 44931105;331333 -25 44891403;-127373 -25 44891401;-3785745 -2\
    6 44891400;-961755 -22 44891304;-1649303 -26 44891301;-4152801 -25 44891149;-582773 -25 44\
    891147;-1912571 -25 44891144;-4136353 -26 44891141;-939313 -26 44891139;-2817315 -26 44891\
    137;-109429 -23 44891136;493609 -26 44875247;-2813655 -24 44875055;-16022903 -26 44875053;\
    -27575189 -26 44875049;-388971 -25 44875023;-4208113 -26 44875021;16943 -21 44875019;-6599\
    533 -26 44875017;-254785 -22 44875016;-39593135 -26 44874927;-67782865 -26 44874921;-32556\
    697 -26 44874920;-12975207 -26 44874917;-448873 -24 44874831;-7655453 -26 44874829;-39833\
    7 -23 44874827;-308669 -24 44874825;64671 -25 44874824;-605003 -25 44874821;-3081485 -26 4\
    4874819;-2524951 -26 44874818;-17212227 -26 44874767;-2316101 -23 44874765;-8584979 -26 44\
    874763;-19068613 -26 44874761;-1856223 -23 44874760;59869 -24 44874757;-1458679 -24 448747\
    55;-8953591 -26 44874754;-1936515 -26 44874753;-461293 -24 44874752;-2629307 -23 44873133;\
    -9833625 -26 44873005;-7644729 -24 44873003;-23138799 -26 44873001;-761589 -26 44872975;-1\
    394623 -25 44872973;-1750789 -24 44872971;-2806067 -26 44872969;-891773 -26 44872968;-2902\
    4751 -25 44872877;-47797701 -26 44872873;-20712123 -25 44872872;-25422381 -26 44872869;540\
    617 -24 44872813;-79769 -22 44872809;-654989 -26 44872808;-8298917 -26 44872805;-522549 -2\
    6 44872803;-3837941 -25 44872719;-13266199 -25 44872717;-28547997 -26 44872715;-40471593 -\
    26 44872713;-2903641 -24 44872712;-27769925 -26 44872709;-4976545 -26 44872707;-12059079 -\
    25 44872706;-16441937 -26 44872704;-14140951 -26 44866991;-3294987 -24 44866989;-3061681 -\
    25 44866925;968113 -26 44866923;-37111149 -26 44866831;1988037 -26 44866829;-127597 -21 44\
    866827;-15421783 -26 44866825;-1954397 -22 44866824;-43686633 -25 44866733;-2620725 -23 44\
    866731;-21415177 -25 44866728;-18086757 -26 44866725;-16258153 -25 44866607;-5145663 -24 4\
    4866605;-14945025 -26 44866603;-6385103 -25 44866601;-764165 -23 44866600;-1232377 -25 448\
    66597;-6313755 -26 44866594;-7909 -16 44866593;-19844445 -25 44866573;-3487041 -26 4486657\
    1;-32472477 -26 44866568;-923961 -24 44866565;-9625299 -25 44866561;-4033793 -25 44866560;\
    -6256483 -25 44865967;354053 -25 44865965;536797 -26 44865901;-533225 -26 44865899;156667\
    5 -25 44865807;-4965785 -26 44865805;-120107 -24 44865803;-828317 -24 44865801;-16995719 -\
    26 44865800;-25232387 -26 44865709;-97419 -19 44865707;-9490809 -26 44865704;2260119 -25 4\
    4865701;-11109539 -25 44865583;-551945 -26 44865581;-7973431 -26 44865579;6396943 -26 4486\
    5577;5977593 -25 44865576;68111 -23 44865573;-2448979 -26 44865570;523155 -23 44865569;-20\
    83 -17 44039599;-1516457 -26 44039597;-812189 -25 44039341;-70767 -22 44039333;180551 -26 \
    44039215;-399515 -25 44039213;149839 -24 44039205;-2550943 -26 44039204;544967 -26 4403920\
    2;-1470055 -26 44039201;-837983 -26 44038575;-512357 -26 44038573;-504135 -25 44038317;-10\
    191 -24 44038309;28817 -21 44038191;415283 -26 44038189;634941 -26 44038181;682827 -26 440\
    38180;515575 -26 44038178;1604811 -26 44038177;-11793 -18 43515375;-9193031 -26 43515311;-\
    8536865 -26 43515309;-4926005 -26 43515215;-1157733 -23 43515213;-14341137 -26 43515210;-6\
    58591 -25 43515119;-73761 -24 43515117;-18701779 -26 43515114;-17017341 -26 43515112;-4370\
    801 -26 43515111;-1249321 -26 43515087;-7238465 -26 43515085;-4076907 -25 43515082;-349594\
    7 -25 43515079;-1524633 -24 43515078;-2014849 -25 43515055;-177253 -22 43515053;-4273491 -\
    26 43515050;-3752367 -26 43515047;-5703929 -25 43515045;-363865 -25 43515023;-226253 -24 4\
    3515021;-2514903 -26 43515018;2503961 -26 43515015;-2578575 -25 43515013;-3341941 -25 4351\
    5012;-1981431 -26 43514959;202629 -24 43514957;-183081 -26 43514954;-2349231 -26 43514952;\
    -1060373 -25 43514951;-2050571 -26 43514949;-751 -21 43514948;-9075001 -26 43514947;-95599\
    73 -26 43514946;210903 -26 43514927;-10383 -20 43514925;940307 -25 43514917;-1374723 -24 4\
    3514916;440657 -25 43514914;-1226153 -25 43514913;-1771135 -26 43514895;-1748091 -26 43514\
    890;-988717 -26 43514887;-3076177 -26 43514885;-191677 -26 43514884;-1650321 -26 43514882;\
    -3679833 -26 43514880;-942085 -26 43514351;-7983755 -26 43514287;-1514849 -24 43514285;-70\
    04001 -26 43514191;-6791655 -26 43514189;-3994197 -23 43514186;-1310069 -26 43514095;17618\
    41 -26 43514093;-28593047 -26 43514090;-3032495 -23 43514088;-5002157 -26 43514087;-195130\
    1 -26 43514063;-861333 -23 43514061;-3290361 -25 43514058;-2666087 -25 43514055;-1590297 -\
    25 43514054;-2168737 -25 43514031;-200479 -23 43514029;-7033623 -26 43514026;-2427377 -26 \
    43514023;-4532593 -25 43514021;-439675 -26 43513999;309301 -26 43513997;-3894085 -26 43513\
    994;230989 -23 43513991;-156627 -24 43513989;-1412055 -24 43513988;-2461219 -26 43513935;1\
    146851 -25 43513933;-7287653 -26 43513930;-5368407 -26 43513928;-3890673 -26 43513927;-104\
    20615 -26 43513925;1395685 -25 43513924;-2955179 -24 43513923;174215 -25 43513922;59531 -2\
    2 43513903;549801 -26 43513901;1916199 -26 43513893;121081 -23 43513892;411265 -25 4351389\
    0;19455 -21 43513889;-381727 -26 43513327;-2931791 -25 43513263;-7442989 -26 43513261;-528\
    7185 -26 43513007;-12639107 -26 43513005;-1496967 -25 43513002;-14258599 -26 43512997;-107\
    6673 -26 43512975;-5910717 -26 43512973;-1446057 -26 43512970;-2476051 -24 43512965;-27630\
    13 -24 43512964;278577 -25 43512911;-628447 -25 43512909;-2191651 -26 43512906;-810561 -2\
    5 43512904;-1896419 -26 43512903;513303 -24 43512902;-15290667 -26 43512901;-6301777 -26 4\
    3512900;-1843087 -23 43512899;-6497957 -26 43512898;-1012229 -25 43512847;-1731775 -26 435\
    12837;-719713 -26 43512836;-2598115 -26 43512834;-2554681 -26 43512832;-167001 -26 4351230\
    3;-2784179 -25 43512239;-871715 -23 43512237;-937135 -23 43511983;-5084449 -25 43511981;-3\
    051261 -26 43511978;-15560275 -25 43511973;-1339383 -26 43511951;-1390729 -24 43511949;-44\
    08945 -26 43511946;-3228309 -25 43511941;-3195773 -24 43511940;-690733 -26 43511887;79999\
    1 -26 43511885;-9282901 -26 43511882;-4025261 -26 43511880;-5047911 -26 43511879;611493 -2\
    4 43511878;-26707785 -26 43511877;-3085259 -26 43511876;-24733283 -26 43511875;-4338351 -2\
    6 43511874;-5397365 -25 43507119;-13926161 -26 43507117;-3112875 -23 43506863;-3686335 -2\
    4 43506861;-559455 -23 43506858;-18107201 -25 43506853;-8364203 -26 43506831;-614889 -23 4\
    3506829;-4105933 -25 43506826;-28747 -20 43506824;-24659117 -26 43506821;-3868521 -25 4350\
    6820;-16577555 -26 43506767;-568655 -25 43506765;-7708469 -26 43506762;-6422445 -26 435067\
    60;-5941271 -24 43506757;-5360117 -25 43506756;-19740809 -26 43506754;3446501 -26 43506735\
    \x3b-2606691 -25 43506733;-1000123 -25 43506730;504861 -26 43506728;-585189 -26 43506726;-\
    4723401 -24 43506725;-12100669 -25 43506724;-27159 -18 43506722;-4260957 -26 43506721;-102\
    7351 -24 43506701;-5577681 -26 43506693;62727 -25 43506692;-4063689 -26 43506690;-2830797 \
    -26 43506689;-643097 -26 43506688;-5102141 -25 43506095;-10604649 -26 43506093;-10755119 -\
    25 43505839;-38981025 -26 43505837;-8269161 -26 43505834;-10433651 -24 43505829;-9269393 -\
    26 43505807;-482177 -26 43505805;-22470573 -26 43505802;-23752793 -26 43505800;-4025801 -2\
    3 43505797;-9754091 -26 43505796;-291773 -20 43505743;-1270635 -25 43505741;-3464587 -23 4\
    3505738;-10226351 -26 43505736;-11226863 -25 43505733;-11569517 -25 43505732;-9860953 -25 \
    43505730;2751693 -25 43505711;-5639067 -25 43505709;-4154741 -24 43505706;-1293631 -24 435\
    05704;-3024971 -25 43505702"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 7168).take 505) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows.drop 0).take 505 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 505 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 524
    (certificateNumeral% "116122959456133067383798476886034592035012718755916918886256007485506\
    5444222920352568247496395243368161700295260039721667324844179228593365835224864430917223\
    9291082545704978097391678926582035499308814348101293458024635532899204325945757876798047\
    1408074193702503950895652152409783570309520685617798328964437")
    (EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.take 19)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 7168).take 505) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-15406933 -26 43505701;-10371197 -24 \
    43505700;-661623 -23 43505698;-9593117 -26 43505697;-22447 -22 43498991;-2797125 -25 43498\
    927;-3610119 -26 43498925;-2125099 -26 43498671;-5348599 -26 43498669;-8807099 -26 4349866\
    1;-554559 -24 43498575;-1703693 -25 43498573;-12174395 -26 43498565;-5613353 -25 43498563;\
    -3163883 -26 43498562;-754725 -26 43498543;-4615011 -26 43498541;-965447 -24 43498533;-493\
    7963 -26 43498530;-3107203 -26 43498529;144203 -26 43497967;-2649513 -25 43497903;-157042\
    5 -25 43497901;-1154815 -26 43497647;-1439195 -25 43497645;-7521421 -26 43497637;-1756915 \
    -26 43497551;-1350501 -26 43497549;-1284473 -23 43497541;-10876833 -26 43497539;-2379323 -\
    26 43497538;-1456705 -26 43497519;-2133605 -25 43497517;-286087 -23 43497509;-3278243 -26 \
    43497506;-189265 -26 43497505;-1138641 -26 43449839;-277199 -24 43449775;-2522477 -26 4344\
    9773;-1051657 -26 43449578;-1875189 -26 43449576;-1840579 -26 43449575;-220497 -23 4344951\
    9;-605835 -25 43449517;-1147035 -25 43449514;-1292403 -25 43449511;-3926713 -25 43449509;-\
    1049403 -26 43449423;629965 -26 43449421;38915 -26 43449418;-786839 -25 43449416;-628535 -\
    26 43449415;-230873 -23 43449413;-370455 -22 43449411;-6359115 -26 43449410;385679 -26 434\
    49391;-385247 -25 43449389;-1228917 -26 43449386;2180507 -26 43449383;-1284715 -25 4344938\
    1;-2947949 -26 43449380;-471159 -26 43449378;-6012959 -26 43449377;-353033 -24 43449359;-2\
    36429 -23 43449354;-24039 -21 43449351;-355747 -23 43449349;-30651 -21 43449346;54027 -26 \
    43449345;-2589725 -26 43449344;283693 -25 43448815;-325885 -25 43448751;-1518377 -26 43448\
    749;-1095173 -25 43448655;-13801409 -26 43448650;-195221 -25 43448559;-4090521 -25 4344855\
    4;-2835127 -25 43448552;-1804669 -26 43448551;-2019887 -25 43448495;-297781 -25 43448493;-\
    5404301 -26 43448490;5299 -26 43448487;-4593607 -26 43448485;-2613045 -26 43448399;685779 \
    -25 43448397;-2559627 -26 43448394;-431577 -23 43448392;-82043 -23 43448391;-1736803 -24 4\
    3448389;-7192707 -26 43448387;-115921 -24 43448386;-644379 -26 43448367;443819 -26 4344836\
    5;-1882867 -26 43448362;2676817 -26 43448359;489751 -26 43448357;285821 -26 43448356;10972\
    59 -25 43448354;-791119 -24 43448353;-1579821 -24 43441647;-4843487 -26 43441583;-1534861 \
    -25 43441581;-3668555 -26 43441487;-5508087 -26 43441485;-5250205 -26 43441482;-2631787 -2\
    6 43441423;-4075905 -26 43441421;-261589 -23 43441418;-1044681 -25 43441416;-415311 -23 43\
    441391;-1680881 -26 43441386;-413131 -26 43441384;-1954473 -26 43441383;-6908713 -25 43441\
    327;-6305753 -26 43441325;-4043763 -25 43441322;-4405691 -25 43441320;-374767 -24 43441319\
    \x3b-5574987 -24 43441317;-8321723 -26 43441231;112011 -26 43441229;-1344351 -24 43441226;\
    -1502421 -25 43441224;-4429 -25 43441223;-6658811 -25 43441221;-12014315 -26 43441218;-727\
    857 -26 43441199;-3301369 -26 43441197;-5153911 -25 43441194;-1342301 -26 43441192;138107\
    5 -26 43441191;-11805203 -25 43441189;-2014519 -23 43441188;-4594011 -25 43441186;-571679\
    9 -26 43441185;-1904419 -25 43441167;-1545487 -25 43441165;-2758191 -25 43441162;-3635897 \
    -26 43441160;-751543 -25 43441159;-665537 -23 43441157;-374317 -23 43441154;-47585 -23 434\
    41153;-2310231 -26 43441152;-2339151 -25 43440623;-4548263 -26 43440559;-1591561 -26 43440\
    557;-25397939 -26 43440463;788469 -26 43440461;-9301439 -25 43440458;394231 -25 43440399;-\
    885437 -25 43440397;-11731693 -26 43440394;-1834067 -23 43440392;-7450375 -26 43440367;141\
    621 -26 43440362;-5978441 -25 43440360;-165809 -21 43440359;-10472305 -25 43440303;-656080\
    9 -26 43440301;-6646067 -25 43440298;-6214715 -26 43440296;-1000415 -22 43440295;-1484933\
    5 -25 43440293;-6135285 -25 43440207;-589969 -26 43440205;-10357935 -25 43440202;-3695651 \
    -25 43440200;-28955 -19 43440199;-8923217 -25 43440197;-6798333 -25 43440194;-3037333 -26 \
    43440175;-1818737 -26 43440173;-15263575 -26 43440170;3444785 -25 43440168;-4987145 -26 43\
    440167;-32564647 -26 43440165;-25611111 -25 43440164;-16569507 -26 43440162;-4384765 -26 4\
    3440161;-1527059 -26 43437485;-4470027 -26 43437231;-1569107 -26 43437229;-1388507 -25 434\
    37226;-846415 -23 43437221;-2309311 -26 43437103;-1384467 -26 43437101;-2267613 -24 434370\
    98;-128733 -26 43437095;-2054465 -25 43437093;-2446879 -24 43437092;-722751 -26 43437089;-\
    981015 -25 43437069;-5583493 -26 43437061;-2903311 -26 43437057;-1065283 -25 43437056;-338\
    631 -25 43436461;-41343 -25 43436207;-1889071 -26 43436205;-494511 -25 43436202;-2373489 -\
    24 43436197;-79963 -21 43436079;-1272689 -26 43436077;-2714127 -26 43436074;13467039 -26 4\
    3436071;-1638059 -24 43436069;-6880053 -24 43436068;-1919027 -24 43436065;-376969 -26 4343\
    3455;-5506589 -26 43433391;-6555177 -26 43433389;-1147027 -26 43433194;-313733 -24 4343319\
    2;-92485 -23 43433191;-1844935 -26 43433135;-4362921 -25 43433133;-1014513 -26 43433130;-5\
    67537 -25 43433127;-7434673 -26 43433125;-105451 -25 43433039;-1092309 -24 43433037;83245 \
    -24 43433034;-845569 -26 43433032;-25263 -22 43433031;-3932485 -25 43433029;-2244385 -24 4\
    3433027;-4660935 -26 43433026;125245 -24 43433007;-3287263 -26 43433005;-160071 -26 434330\
    02;864879 -25 43432999;-1076429 -24 43432997;-4486353 -26 43432994;-6407549 -26 43432993;-\
    1665455 -26 43432975;-1068057 -26 43432970;-313737 -25 43432967;-288429 -25 43432965;-1081\
    683 -26 43432962;-474009 -26 43432961;-1464573 -26 43432960;243579 -24 43432431;-5211365 -\
    26 43432367;-1521477 -24 43432365;-2201345 -26 43432271;-9932893 -26 43432266;593449 -26 4\
    3432175;-663297 -24 43432170;-965969 -26 43432168;-2591 -25 43432167;-2347465 -26 43432111\
    \x3b-6255633 -26 43432109;-1421939 -26 43432106;12765 -24 43432103;-1541715 -24 43432101;-\
    1858013 -26 43432015;-2312351 -26 43432013;-2173259 -26 43432010;-1054735 -25 43432008;-90\
    6791 -25 43432007;-613127 -22 43432005;-10743605 -26 43432003;-2722307 -26 43432002;-10798\
    43 -26 43431983;-1469731 -25 43431981;-2397727 -26 43431978;3274877 -26 43431975;-2329591 \
    -26 43431973;-177445 -23 43431970;-790721 -23 43431969;-14898319 -26 43253167;-11170799 -2\
    6 43253165;-2385581 -25 43253069;-5753831 -25 43253066;-6824299 -26 43252943;-3551285 -25 \
    43252941;-4932617 -26 43252938;-1109621 -23 43252935;187877 -24 43252934;-1774133 -24 4325\
    2909;2662245 -26 43252906;-4134707 -26 43252902;-38131 -22 43252901;-1450329 -26 43252847;\
    -4773645 -26 43252845;-4453733 -26 43252842;-3068339 -25 43252839;-71571 -22 43252838;-747\
    113 -25 43252837;4441 -19 43252836;-6728019 -26 43252835;217805 -24 43252783;-4529117 -26 \
    43252781;1010027 -26 43252778;2562825 -26 43252774;313853 -24 43252773;-6658179 -25 432527\
    72;-216945 -26 43252771;336347 -26 43252770;-797791 -23 43252769;290715 -25 43252749;-1211\
    865 -25 43252746;450391 -25 43252742;740749 -26 43252741;-555257 -24 43252739;850433 -25 4\
    3252737;-14809 -22 43252736;-5982595 -26 43252143;-218513 -22 43252141;6187651 -26 4325204\
    5;-17591399 -26 43252042;2119677 -26 43251919;2734139 -26 43251917;813201 -25 43251914;-37\
    57223 -25 43251911;-1058883 -25 43251910;-13518857 -26 43251885;143485 -26 43251882;-52957\
    07 -26 43251878;169805 -26 43251877;-828565 -26 43251823;-1046281 -24 43251821;-12669751 -\
    26 43251818;1477337 -25 43251815;-5681439 -25 43251814;-1905993 -24 43251813;-2062243 -25 \
    43251812;-3233791 -26 43251811;1177203 -25 43251759;-18305 -20 43251757;923529 -25 4325175\
    4;733487 -26 43251750;2089079 -25 43251749;-193457 -25 43251748;-452713 -23 43251747;30695\
    5 -26 43251746;613007 -26 43251745;-26212365 -26 43249135;-11550659 -25 43249071;-7717805 \
    -26 43249069;-912927 -25 43248975;-9615453 -26 43248973;-10230633 -25 43248970;-87125 -25 \
    43248879;-1540393 -24 43248877;-49987 -21 43248874;-373049 -24 43248871;-1130663 -24 43248\
    847;-870207 -25 43248845;-4500089 -25 43248842;-16443637 -26 43248839;231089 -22 43248838;\
    -28080609 -26 43248815;-3466549 -24 43248813;-569067 -25 43248810;-1714957 -26 43248807;-9\
    89877 -23 43248806;-24681173 -26 43248805;2661063 -26 43248783;-1802827 -26 43248781;-3962\
    195 -26 43248778;-4491303 -25 43248775;-8639031 -26 43248774;-6793517 -25 43248773;149181\
    9 -25 43248772;-13317355 -26 43248751;-320561 -23 43248749;-13670529 -26 43248746;-110901 \
    -21 43248743;-388521 -25 43248742;-24040555 -26 43248741;-11095359 -26 43248740;-4984625 -\
    24 43248739;2484651 -26 43248687;-4396555 -26 43248685;-463725 -24 43248682;279465 -26 432\
    48679;473267 -24 43248678;-6553839 -25 43248677;-16225015 -26 43248676;-6803739 -26 432486\
    75;-2987989 -26 43248673;4360543 -26 43248655;-488963 -24 43248653;-3430345 -26 43248650;3\
    554457 -26 43248647;-1010537 -26 43248646;240557 -24 43248645;-42843 -20 43248644;-446683 \
    -26 43248643;488881 -26 43248641;1443729 -26 43248640;-736947 -22 43248111;-3253763 -25 43\
    248047;-411455 -25 43248045;-22829719 -26 43247951;-632903 -26 43247949;-12112221 -25 4324\
    7946;6373473 -25 43247855;-1467357 -26 43247853;4797631 -25 43247850;-9421823 -25 43247847\
    \x3b1105331 -24 43247823;3822411 -25 43247821;-1148359 -25 43247818;-29711679 -26 43247815\
    \x3b-1411675 -24 43247814;-30427139 -26 43247791;-40997889 -26 43247789;628305 -25 4324778\
    6;-630727 -22 43247783;-24323165 -26 43247782;-15340301 -25 43247781;-5145687 -25 43247759\
    \x3b224471 -26 43247757;-17198731 -26 43247754;-1553749 -22 43247751;-1664613 -24 43247750\
    \x3b-26928417 -26 43247749;-1687257 -22 43247748;-2516419 -24 43247727;-4425545 -26 432477\
    25;-3311245 -24 43247722;10973951 -26 43247719;-4826667 -25 43247718;-37156423 -26 4324771\
    7;-786223 -22 43247716;-4073221 -24 43247715;141923 -21 43247663;-1083949 -24 43247661;-85\
    0791 -25 43247658;162437 -26 43247655;-5249403 -26 43247654;-4127903 -25 43247653;-1368335\
    1 -25 43247652;-10191273 -26 43247651;-1842425 -24 43247649;198817 -26 43247023;-2374601 -\
    24 43247021;-697961 -23 43246765;-456555 -25 43246762;-267357 -21 43246757;541991 -22 4324\
    6703;6650039 -26 43246701;-8921179 -26 43246698;708685 -26 43246695;-6482913 -26 43246694;\
    -870355 -24 43246693;-1517991 -23 43246692;11077399 -26 43246691;2152293 -25 43246605;2315\
    461 -26 43246597;-1368909 -26 43246595;212879 -26 43246592;8200489 -26 43245999;4931043 -2\
    6 43245997;-41205935 -26 43245741;1521057 -25 43245738;-6536589 -26 43245733;7818741 -25 4\
    3245679;7994267 -26 43245677;-6074103 -26 43245674;9402953 -26 43245671;4142147 -24 432456\
    70;2102955 -26 43245669;-23577 -23 43245668;-8191303 -26 43245667;-8344065 -26 43236847;-1\
    1217187 -24 43236783;-29876135 -26 43236781;-2967031 -26 43236687;-17010517 -26 43236685;-\
    22024143 -26 43236682;-840755 -23 43236591;-6228403 -26 43236589;97045 -23 43236586;-50312\
    11 -26 43236583;-10510389 -26 43236559;-4154633 -24 43236557;-1404851 -23 43236554;-831479\
    1 -25 43236551;-4273347 -26 43236550;-1931737 -25 43236527;-5932281 -25 43236525;-73615 -2\
    2 43236522;113107 -26 43236518;-4753127 -24 43236517;-1343375 -25 43236463;-4550605 -25 43\
    236461;-10396765 -26 43236458;-3355875 -24 43236454;-16665103 -26 43236453;-2259993 -26 43\
    236451;-490591 -24 43236431;334159 -26 43236429;-10641041 -26 43236421;-8897759 -25 432364\
    19;-3487567 -26 43236418;-74059 -25 43236399;-7206971 -25 43236397;-1230033 -24 43236394;-\
    3070531 -26 43236390;-1522631 -23 43236389;-9544531 -26 43236387;-4898773 -26 43236386;-49\
    34413 -25 43236385;41517 -25 43236365;-1084297 -26 43236362;-651775 -26 43236358;-720233 -\
    25 43236357;1418627 -26 43236355"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 7673).take 489) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows).drop 505).take 489 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 505
    489 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 601
    (certificateNumeral% "948642286895576617961135119884056714560982717860081032985930065863544\
    9500350720698983211889230409258771033748855108404623406620889306574507472293762742789808\
    8342540867764754785476816599611577288304722709887001464005694024866004559055246615974389\
    621253009387807242821029460133628687274143285762827752920389")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 19).take 112)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 7673).take 489) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2267 -24 43236353;-180861 -26 4323635\
    2;-2405803 -26 43235823;-49910955 -26 43235759;-44609 -17 43235757;477879 -23 43235663;-27\
    858011 -26 43235661;-4193041 -23 43235658;-6530523 -25 43235567;-1491703 -26 43235565;6626\
    327 -26 43235562;-14623701 -26 43235559;-8296465 -26 43235535;-13057211 -25 43235533;-1192\
    1097 -25 43235530;-8236649 -25 43235527;-4418333 -24 43235526;-961453 -25 43235503;-141635\
    9 -23 43235501;-9716767 -25 43235498;-101803 -20 43235494;-13456707 -25 43235493;-5903243 \
    -26 43235439;-926021 -23 43235437;-2712907 -25 43235434;-541589 -22 43235431;-6546315 -24 \
    43235430;-11537907 -25 43235429;-774159 -22 43235427;-2821845 -24 43235407;-4719371 -26 43\
    235405;-1075139 -23 43235399;-8388463 -26 43235398;-4371215 -25 43235397;-22149529 -26 432\
    35395;-6353477 -26 43235394;-16260773 -26 43235375;-20171961 -26 43235373;-3952057 -23 432\
    35370;-12337191 -26 43235367;-28256271 -26 43235366;-20248237 -26 43235365;-16803203 -26 4\
    3235363;-1955751 -26 43235362;-1594495 -24 43235361;-3914011 -25 43234799;-5477115 -24 432\
    34735;-6410433 -25 43234733;-718329 -23 43234639;-10499223 -26 43234637;-18498517 -26 4323\
    4634;-224653 -24 43234543;-981689 -24 43234541;-96853 -22 43234538;-847925 -26 43234535;-5\
    952861 -26 43234511;-6617129 -26 43234509;-3923771 -24 43234506;-13826261 -26 43234503;294\
    0601 -26 43234502;-2167179 -26 43234479;467411 -25 43234477;-706097 -25 43234474;-1919537 \
    -25 43234471;-6235567 -26 43234470;-427327 -25 43234469;-370739 -26 43234415;-1860773 -24 \
    43234413;-8511705 -26 43234410;-367645 -24 43234407;-197935 -22 43234406;-1045387 -23 4323\
    4405;-3035237 -26 43234403;-1067333 -25 43234383;-153261 -23 43234378;24743 -23 43234375;1\
    155679 -26 43234374;-925013 -26 43234373;406595 -26 43234371;-1379945 -26 43234370;-109905\
    5 -26 43234319;981189 -26 43234317;-3553627 -26 43234314;-137699 -24 43234311;-411421 -24 \
    43234310;-1458281 -25 43234309;-742187 -25 43234307;-72235 -22 43234306;-64033 -24 4323430\
    4;-5984187 -26 43233775;-802235 -23 43233711;-16037815 -26 43233709;-4674279 -25 43233615;\
    -1594363 -26 43233613;-11666535 -25 43233610;1793799 -26 43233519;2497227 -25 43233517;-27\
    88313 -26 43233514;-14165717 -26 43233511;-4254425 -26 43233487;-2993387 -26 43233485;-195\
    975 -21 43233482;-5407385 -24 43233479;7184753 -26 43233478;-10919103 -25 43233455;226311\
    1 -25 43233453;-214203 -23 43233450;-16284149 -26 43233447;-698287 -23 43233446;-1356399 -\
    23 43233445;-1524059 -26 43233391;-8750451 -25 43233389;-4698033 -26 43233386;-866819 -24 \
    43233383;-5913921 -26 43233382;-1407045 -24 43233381;-1476079 -24 43233379;-9357961 -26 43\
    233359;-3355605 -26 43233357;-2880359 -26 43233354;-2096305 -25 43233351;475397 -26 432333\
    50;-183863 -26 43233349;-681709 -23 43233347;-16621783 -26 43233346;-126593 -20 43232751;-\
    5477115 -24 43232687;-4847301 -24 43232685;-1991159 -26 43232431;-6987963 -25 43232429;-20\
    53123 -26 43232426;-8525733 -25 43232421;2390081 -26 43232367;51245 -23 43232365;-4643485 \
    -26 43232362;325341 -25 43232357;-390511 -26 43232355;-4104371 -25 43232303;-5280825 -25 4\
    3232301;-2457455 -26 43232298;-7407147 -26 43232295;-1455939 -26 43232294;-3409507 -24 432\
    32293;-16059693 -26 43232291;2589165 -26 43232289;27189 -24 43232269;-1243905 -26 43232261\
    \x3b360385 -26 43232259;32373 -23 43232257;337793 -26 43232256;-7045973 -25 43231727;-2492\
    9189 -25 43231663;-5580583 -24 43231661;599863 -23 43231407;-40303405 -26 43231405;-116550\
    9 -22 43231402;-1474389 -22 43231397;-7773871 -26 43231343;-392909 -20 43231341;-2957309 -\
    26 43231338;-4265753 -23 43231335;-2253529 -26 43231333;-14237287 -26 43231331;-6067141 -2\
    4 43231279;-12995461 -25 43231277;-13499393 -25 43231274;-35415297 -26 43231271;-26347043 \
    -26 43231270;-3348341 -23 43231269;-45903999 -26 43231267;-1758807 -24 43231265;-2333569 -\
    25 43122159;-298349 -24 43121999;-268153 -26 43121997;-1006073 -24 43121994;-1536523 -26 4\
    3121866;-84459 -24 43121862;-2864213 -26 43121807;-526461 -26 43121805;-2056927 -25 431218\
    02;-4120629 -26 43121798;-2405949 -26 43121797;-5841405 -26 43121796;-1036485 -25 43121743\
    \x3b-3737299 -26 43121738;-14807 -25 43121734;70047 -21 43121732;-438675 -22 43121731;-862\
    2061 -26 43121730;660317 -26 43121679;302401 -25 43121677;-484935 -23 43121674;1360931 -2\
    6 43121670;-929489 -23 43121669;-844115 -25 43121668;-76099 -23 43121666;-408675 -26 43121\
    665;-2111855 -25 43121664;-2175301 -25 43120111;-2377913 -25 43120047;-10633395 -26 431200\
    45;-2563425 -26 43119951;2023239 -26 43119949;-690619 -24 43119946;-1023615 -26 43119823;-\
    6012865 -26 43119821;2218493 -26 43119818;-555605 -25 43119814;-4724367 -26 43119791;-1368\
    5759 -26 43119789;-592793 -23 43119786;-1999885 -25 43119782;-2157773 -23 43119781;-78530\
    7 -26 43119759;-9087437 -26 43119757;-6383767 -25 43119754;-3342189 -26 43119750;-1613209\
    5 -26 43119749;-12616489 -26 43119748;-272663 -24 43119695;3719 -19 43119693;-3234155 -25 \
    43119690;-3624099 -25 43119686;-4145193 -24 43119685;-930379 -23 43119684;-4902589 -26 431\
    19683;-3262279 -26 43119682;-653189 -26 43119631;-589015 -25 43119629;-35093 -19 43119626;\
    25399 -25 43119622;-1943401 -26 43119621;-1398411 -26 43119620;-845447 -26 43119618;20049\
    5 -24 43119616;-952853 -26 43119087;-4145219 -26 43118927;-6180061 -25 43118925;-16804529 \
    -26 43118922;269561 -25 43118799;1776471 -24 43118794;-20893897 -26 43118790;-23887 -18 43\
    118735;-5577227 -26 43118733;-17374495 -26 43118730;126153 -22 43118726;-1584665 -23 43118\
    725;-26836937 -26 43118724;-324849 -26 43118671;-5639397 -25 43118666;863715 -22 43118662;\
    -30699303 -26 43118660;-34553375 -26 43118659;-9435447 -26 43118658;-6650667 -25 43113967;\
    -4952711 -25 43113807;-388643 -26 43113805;-2017329 -26 43113802;-246107 -24 43113674;-356\
    35 -24 43113670;-21901853 -26 43113615;-1812657 -26 43113613;-1084769 -24 43113610;-173479\
    9 -26 43113606;-9732813 -26 43113605;-13751757 -26 43113604;-3035199 -25 43113551;-299827 \
    -25 43113546;154433 -26 43113542;-13388367 -26 43113540;-1695669 -23 43113538;-627691 -26 \
    43113487;-532859 -26 43113485;-1174117 -25 43113482;1069561 -26 43113478;-10257367 -26 431\
    13477;-6674011 -26 43113476;-4933035 -26 43113474;56767 -24 43113473;-3082815 -26 43113472\
    \x3b-24763125 -26 43111919;-2257229 -24 43111855;-9464375 -26 43111853;-4258799 -25 431117\
    59;268531 -23 43111757;-907895 -26 43111754;-1806143 -26 43111631;-2494775 -26 43111629;-2\
    125669 -26 43111626;-4156449 -26 43111622;-12971091 -26 43111599;-4118259 -26 43111597;-28\
    00203 -26 43111594;-6830499 -26 43111590;-8172633 -25 43111589;-5860939 -25 43111567;30186\
    49 -25 43111565;-2088003 -24 43111562;7151 -19 43111558;-902253 -23 43111557;-1107061 -24 \
    43111556;63875 -26 43111503;-2962627 -26 43111501;-5162071 -26 43111498;-457947 -23 431114\
    94;-17189177 -26 43111493;-4852783 -24 43111492;5572707 -26 43111490;3235933 -25 43111439;\
    -1233987 -26 43111437;-1008913 -25 43111434;3306501 -26 43111430;-6556885 -26 43111429;-49\
    26189 -26 43111428;-2762161 -26 43111426;397167 -25 43111424;-8528509 -26 43110895;381941\
    9 -25 43110735;-7953615 -25 43110733;-7804065 -26 43110730;-2479619 -25 43110607;5317117 -\
    26 43110602;-6823669 -26 43110598;6076639 -26 43110543;13879323 -26 43110541;-1799675 -25 \
    43110538;-82243 -24 43110534;4748897 -25 43110533;-3382049 -26 43110532;1460421 -24 431104\
    79;124141 -20 43110474;8484377 -25 43110470;-1923247 -24 43110468;9989547 -26 43110466;-10\
    575 -24 43056461;-2144661 -26 43056458;-1622191 -26 43056141;-325619 -24 43056138;-407085\
    1 -26 43056133;-158403 -24 43056129;-6113245 -26 43056128;-1252709 -26 42991023;-46987 -2\
    3 42991021;-3100751 -26 42990793;-361953 -25 42990791;-362861 -23 42990790;-701555 -25 429\
    90765;-1507943 -25 42990758;-5142363 -26 42990757;-817859 -26 42990639;-555743 -25 4299063\
    7;-2525915 -26 42990633;-1145709 -24 42990631;-5278479 -26 42990630;-7050407 -26 42990629;\
    -486083 -23 42990628;-414447 -26 42990626;-11444023 -26 42990625;-83267 -26 42990605;-4282\
    73 -24 42990598;290299 -26 42990597;-2003851 -25 42990593;-1534857 -25 42990592;-256049 -2\
    4 42989999;-721619 -25 42989997;-2136247 -26 42989775;-2383151 -26 42989773;-3017527 -23 4\
    2989769;-6071737 -25 42989767;-16141815 -26 42989766;642365 -25 42989741;-4227197 -26 4298\
    9734;-5299779 -26 42989733;-64871 -22 42989615;-785497 -25 42989613;-4584521 -25 42989609;\
    -4467695 -25 42989607;-4442479 -25 42989606;299199 -24 42989605;-15927081 -26 42989604;-49\
    63955 -25 42989602;-1784475 -24 42989601;18973 -24 42974703;-923817 -25 42974639;-1969171 \
    -25 42974637;-1862413 -26 42974511;-93525 -21 42974509;-5157799 -26 42974505;380685 -26 42\
    974447;-534783 -23 42974445;-2674253 -26 42974441;-2102321 -25 42974440;-4405605 -26 42974\
    439;-2970611 -26 42974413;-147615 -22 42974409;-2843451 -26 42974407;-260721 -24 42974406;\
    -8219131 -26 42974383;-1410941 -23 42974381;-3189137 -25 42974377;-6878695 -26 42974375;-8\
    88581 -25 42974374;-4633011 -24 42974373;-200373 -24 42974287;-8232673 -26 42974285;-17792\
    77 -25 42974281;-443201 -24 42974280;-1760319 -25 42974279;-80877 -22 42974278;-17121247 -\
    26 42974277;-13878699 -26 42974275;-4725213 -26 42974274;-541583 -24 42974255;-5281323 -2\
    6 42974253;-588161 -23 42974249;-2935711 -25 42974247;-1756387 -25 42974246;-12862623 -26 \
    42974245;-7047647 -26 42974242;-3196527 -25 42974241;19761 -25 42974223;-1384235 -25 42974\
    221;-1181673 -25 42974217;-3702917 -26 42974215;-205727 -23 42974214;-1194831 -25 42974213\
    \x3b-28161 -21 42974210;-4926353 -26 42974209;-4349159 -26 42974208;-245883 -24 42973679;-\
    776205 -25 42973615;-181467 -22 42973613;-442257 -26 42973487;-496673 -24 42973485;-371818\
    3 -25 42973481;-230443 -23 42973423;-5943719 -25 42973421;-4407863 -25 42973417;-3906531 -\
    23 42973416;-9137127 -25 42973415;-1073623 -25 42973391;-186093 -20 42973389;-11287065 -2\
    5 42973385;-6722599 -25 42973383;-16144839 -26 42973382;-1409073 -25 42973359;-8749365 -2\
    6 42973357;-11370745 -24 42973353;-6139279 -25 42973351;-2702871 -24 42973350;-8927453 -2\
    4 42973349;-3177871 -26 42973263;-1852337 -26 42973261;-14319519 -26 42973257;-16228729 -2\
    5 42973256;-26153275 -26 42973255;-6285437 -24 42973254;-9268635 -25 42973253;-19099751 -2\
    5 42973251;-3360635 -26 42973250;-1205445 -25 42973231;-3936641 -25 42973229;-13936679 -2\
    6 42973225;-10431869 -25 42973223;-6130321 -26 42973222;-13069813 -26 42973221;-7634663 -2\
    5 42973218;-5354077 -25 42973217;-8169 -21 42972655;-2659077 -26 42972589;-154965 -26 4297\
    2399;-783469 -25 42972397;-1292683 -26 42972392;-3130483 -26 42972391;-949649 -25 42972367\
    \x3b-410159 -23 42972365;-8449127 -26 42972361;-1889981 -25 42972359;-5879181 -26 42972358\
    \x3b-2152375 -26 42972335;-4975723 -26 42972333;-4241897 -26 42972327;-11693 -19 42972326;\
    -9553157 -26 42972325;-889705 -26 42972239;-2630545 -25 42972237;-250455 -25 42972232;-272\
    0861 -26 42972231;-3031115 -25 42972230;-575563 -24 42972229;-1049485 -26 42972227;-362110\
    9 -26 42972226;149373 -24 42972175;-3673051 -26 42972173;-925323 -25 42972167;-1058969 -2\
    5 42972166;-5700025 -26 42972165;-2617839 -26 42972162;-4026593 -26 42972160;-153587 -25 4\
    2971631;-1815437 -26 42971565;9235 -22 42971375;-435321 -25 42971373;-2886069 -26 42971368\
    \x3b-7783163 -26 42971367;-1884069 -26 42971343;-1138293 -26 42971341;-28952353 -26 429713\
    37;-794041 -22 42971335;-2075635 -25 42971334;-1026761 -26 42971311;-789743 -25 42971309"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 8162).take 501) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows).drop 482).take 501 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 482 501
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 623
    (certificateNumeral% "384218642937578224640612665336547454909681774692715563226574166033490\
    1236884672087371954689559620694544421646729159130183091442591835841145915022327608123010\
    0549026828881568730287917693042559555280576297470624553915031598580124375879704031816802\
    5267148319111935994321329789499777701")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 131).take 122)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 8162).take 501) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice016
end
end

/- ENReplay.Coefficients.Merge08Part0000Slice017 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1568711 -24 42971303;1616565 -24 4297\
    1302;-16211727 -26 42971301;-1212059 -25 42971215;465111 -26 42971213;-262443 -20 42971208\
    \x3b-5436545 -25 42971207;-3040893 -25 42971206;3220745 -26 42971205;-10268909 -26 4297120\
    3;-9316405 -26 42971202;-5727333 -25 42966447;175207 -26 42966445;-531879 -26 42966287;-21\
    92177 -24 42966285;1184007 -25 42966281;-1440363 -26 42966280;-347111 -23 42966223;-163262\
    5 -25 42966221;-3720953 -26 42966217;601727 -25 42966216;-1268307 -26 42966215;-3185007 -2\
    6 42966214;-1295993 -23 42966189;-1199149 -24 42966184;-3085 -19 42966182;-2994973 -24 429\
    66181;-7648789 -25 42966063;-9138485 -26 42966061;-1200537 -25 42966057;-11206711 -26 4296\
    6056;-2515105 -26 42966055;-1173275 -25 42966054;-3716023 -24 42966053;-1095465 -23 429660\
    50;-7844857 -26 42966049;-2761675 -26 42966029;511507 -25 42966024;-2222245 -25 42966022;-\
    283979 -24 42966021;-5200017 -26 42966017;-691945 -25 42966016;-1726497 -25 42965423;29038\
    91 -25 42965421;-1415701 -26 42965263;-2362793 -24 42965261;-6011821 -25 42965257;-594157\
    9 -26 42965256;-8327705 -26 42965199;-1447121 -24 42965197;-16011717 -26 42965193;-108208\
    9 -23 42965192;-3577531 -25 42965191;-2190853 -23 42965190;-2874283 -25 42965165;-3147009\
    5 -26 42965160;-5843633 -25 42965158;-6370599 -25 42965157;-2824747 -26 42965039;-1174259\
    7 -26 42965037;-13566693 -26 42965033;-6657025 -25 42965032;-19944223 -26 42965031;-453964\
    1 -25 42965030;-11026123 -25 42965029;-5038697 -25 42965026;-3912727 -25 42965025;-695567 \
    -24 42962415;-979827 -26 42962349;-1738375 -26 42962223;-30497 -25 42962221;-9914339 -26 4\
    2962217;-613315 -23 42962159;-4347275 -25 42962157;-2891923 -24 42962153;-3228459 -25 4296\
    2152;-6703433 -26 42962151;-378637 -25 42962127;-102001 -23 42962125;-1157477 -25 42962121\
    \x3b498157 -26 42962119;-602621 -25 42962118;-6409927 -26 42962095;-4530565 -26 42962093;-\
    385429 -22 42962089;-3990219 -26 42962087;-180263 -24 42962086;-13437347 -26 42962085;-509\
    271 -24 42961967;6607 -24 42961965;-294279 -26 42961961;-12203921 -26 42961959;-2298901 -2\
    6 42961958;-3855611 -26 42961957;-1989847 -26 42961953;-2030569 -26 42961935;-2076357 -26 \
    42961933;-6745621 -26 42961929;-6238161 -26 42961927;-2865691 -26 42961926;-4537375 -25 42\
    961925;-1592045 -25 42961921;-7793145 -26 42961920;-80631 -22 42961391;-1246021 -26 429613\
    27;-1596531 -26 42961325;-759443 -26 42961199;-526093 -25 42961197;-1226751 -26 42961193;-\
    1272673 -26 42961135;-7606961 -26 42961133;-1216311 -23 42961129;-16713803 -26 42961128;-2\
    901561 -26 42961127;-1525899 -26 42961103;-3467131 -26 42961101;-1707737 -26 42961097;-678\
    21 -19 42961095;-5128157 -26 42961094;365255 -25 42961071;-1075145 -25 42961069;1131271 -2\
    5 42961065;-225697 -25 42961063;1049369 -26 42961062;-8946603 -26 42961061;183751 -24 4296\
    0943;-1367785 -24 42960941;-2958607 -25 42960937;-5518155 -26 42960935;-1203653 -24 429609\
    34;-566445 -26 42960933;-1762865 -25 42960929;186213 -26 42960303;-669361 -24 42960301;-93\
    6301 -26 42960079;-734805 -25 42960077;-4202091 -26 42960073;-4440237 -25 42960071;-309645\
    3 -24 42960070;-4398833 -26 42960045;-4717233 -25 42960038;-6746157 -26 42960037;304851 -2\
    6 42959885;-1479219 -23 42959878;-2783135 -26 42959877;-8670915 -26 42959872;-2471623 -26 \
    41942380;-921675 -25 41942379;-357201 -25 41942155;-1221669 -25 41942149;-3942679 -25 4194\
    2148;-1056549 -26 41942063;-124367 -25 41942059;-435757 -26 41942052;-1736995 -25 41942050\
    \x3b-5703241 -26 41942049;-11943 -20 41941356;-1158821 -26 41941355;-1191527 -26 41941131;\
    -1536201 -26 41941125;-3305971 -26 41941124;-467399 -25 41941039;-119851 -25 41941035;5894\
    07 -26 41941028;-1860807 -26 41941026;-2665209 -26 41941025;-6801135 -25 41680271;-509852\
    5 -26 41680268;-2586651 -24 41680236;-1583715 -25 41680235;-1881653 -26 41680172;-4679553 \
    -26 41680171;-4082597 -25 41680170;-3469727 -26 41680169;-627003 -24 41680079;-284387 -25 \
    41680076;-287605 -24 41680075;-965599 -25 41680073;-1079915 -26 41680071;-308309 -26 41680\
    070;-166591 -23 41680012;-194435 -25 41680011;-7456251 -26 41680005;-6218547 -24 41680004;\
    -634275 -26 41679980;-1128383 -26 41679979;-700747 -26 41679972;-2524243 -25 41679971;-999\
    405 -25 41679919;456765 -26 41679916;-322095 -25 41679915;-310945 -24 41679908;-3704131 -2\
    5 41679907;-2911479 -26 41679906;-1337457 -23 41679905;-1867485 -24 41679247;-660263 -25 4\
    1679244;-1393489 -24 41679212;-2269521 -26 41679211;-457855 -26 41679148;-583311 -23 41679\
    147;-3138731 -25 41679146;-928575 -24 41679145;-88235 -25 41679055;-163329 -24 41679052;-9\
    84409 -26 41679051;181843 -26 41679049;288645 -24 41679047;777397 -26 41679046;-1143489 -2\
    5 41678988;-865995 -26 41678987;-591855 -23 41678981;-11136027 -26 41678980;-625243 -26 41\
    678956;-125829 -23 41678955;324417 -26 41678948;-1005227 -25 41678947;-438827 -24 41678895\
    \x3b465797 -26 41678892;-317579 -25 41678891;201637 -24 41678884;-522737 -23 41678883;-162\
    287 -23 41678882;-577949 -23 41678881;-5368053 -26 41676271;-28946343 -26 41676143;-140684\
    5 -24 41676140;-1450579 -24 41676139;-223603 -22 41675919;-4302621 -25 41675916;-1416453 -\
    25 41675915;-9084143 -25 41675909;-3263091 -25 41675908;-235797 -23 41675887;-1019675 -26 \
    41675884;-325045 -22 41675883;-467091 -24 41675876;-737147 -25 41675875;-1385523 -25 41675\
    823;-758671 -26 41675820;246791 -26 41675819;-737649 -25 41675812;-558167 -24 41675811;-10\
    47137 -26 41675809;-369889 -23 41675247;-18738119 -26 41675119;-2134637 -25 41675116;-2966\
    615 -26 41675115;-1076925 -25 41674895;-1072389 -23 41674892;-352277 -24 41674891;-719641\
    1 -25 41674885;-219229 -21 41674884;-985459 -25 41674863;-26677 -21 41674860;-1434589 -25 \
    41674859;244677 -26 41674852;-97147 -24 41674851;-27469 -22 41674799;-148165 -24 41674796;\
    162249 -26 41674795;637743 -26 41674788;1118161 -25 41674787;38569 -26 41674785;-5972621 -\
    26 41672079;-1142833 -25 41672076;-6162999 -26 41672044;-657549 -25 41672043;-1856107 -26 \
    41671820;-49495 -20 41671819;-564755 -24 41671813;551851 -26 41671812;5615 -25 41671727;14\
    75227 -26 41671724;-1065285 -26 41671723;-1156293 -24 41671716;1023301 -26 41671714;88966\
    7 -26 41671713;-773781 -25 41671055;123275 -26 41671052;-4804893 -26 41671020;-550859 -25 \
    41671019;-432309 -26 41670796;-3154615 -26 41670795;-46411 -23 41670789;153639 -25 4167078\
    8;585693 -24 41670703;1390685 -26 41670700;-449637 -25 41670699;-2512131 -26 41670692;8144\
    49 -24 41670690;1975373 -26 41670689;-1888185 -26 41549295;-681635 -23 41549167;-421539 -2\
    0 41549164;-13823419 -26 41549163;-982419 -25 41549103;-14993183 -25 41549099;-3497453 -2\
    6 41549098;-8075897 -26 41549097;-156389 -22 41549007;-3595529 -26 41549003;-209773 -22 41\
    549001;-1593997 -24 41548998;-309163 -25 41548943;-10651 -20 41548939;-947811 -23 41548933\
    \x3b-13046151 -25 41548932;8903 -23 41548879;-1071239 -25 41548876;-1029731 -26 41548875;-\
    27715 -20 41548868;-61473 -20 41548867;-4695073 -25 41548866;-942261 -26 41548847;61309 -2\
    6 41548843;-808023 -26 41548836;-785405 -23 41548834;-4996415 -26 41548833;-67569 -23 4154\
    8271;-1207457 -26 41548143;-19365383 -26 41548140;-2475253 -24 41548139;-1264325 -26 41548\
    079;-24410471 -26 41548075;10621 -25 41548074;-7289775 -26 41548073;-768859 -24 41547983;-\
    847151 -23 41547979;-2421505 -26 41547977;-3116145 -25 41547974;-1095451 -26 41547919;-817\
    957 -25 41547915;-4861077 -26 41547909;-12354141 -26 41547908;627 -19 41547855;-59343 -21 \
    41547852;-1020699 -26 41547851;34571 -23 41547844;-2321089 -26 41547843;-1657041 -25 41547\
    842;-410255 -25 41547823;70341 -26 41547819;217141 -26 41547812;-1528437 -25 41547810;-195\
    8383 -26 41547809;-2050027 -26 41547247;-2590595 -25 41547119;-37027651 -26 41547116;-9219\
    845 -25 41547115;-851031 -24 41547055;-28993473 -26 41547051;-4192103 -26 41547050;-351018\
    3 -26 41547049;-1104619 -25 41546959;-499177 -24 41546955;-942119 -25 41546953;-376557 -2\
    4 41546950;-3925689 -26 41546895;-4528901 -26 41546891;-2500773 -24 41546885;-3056455 -26 \
    41546884;-313963 -25 41546831;-2731877 -25 41546828;-1070811 -26 41546827;-88279 -22 41546\
    820;-1152753 -26 41546819;-1106561 -25 41546818;-1173543 -26 41546223;-2992003 -26 4154609\
    5;-13348375 -25 41546092;-1684675 -23 41546091;-2703611 -26 41546031;-11708789 -25 4154602\
    7;-5261 -19 41546026;-2724061 -26 41546025;-1391225 -25 41545935;-5178387 -26 41545931;-94\
    9375 -26 41545929;-681265 -25 41545926;-244539 -22 41545871;-3105103 -26 41545867;-253605 \
    -21 41545861;-825257 -24 41545860;-461915 -26 41545807;-783053 -24 41545804;-1155353 -26 4\
    1545803;700577 -26 41545796;540871 -25 41545795;-140927 -23 41545794;-417999 -22 41541103;\
    -114033 -19 41541007;-2754323 -24 41541004;-3324515 -25 41540975;-52048319 -26 41540972;-7\
    507035 -25 41540971;-807749 -25 41540911;-27141841 -26 41540908;-29246481 -26 41540907;-11\
    14187 -24 41540906;-9920245 -25 41540905;-2015913 -25 41540815;-2287985 -26 41540812;-1622\
    133 -25 41540811;-1237399 -24 41540809;-6275985 -25 41540806;-1776051 -25 41540751;-43865 \
    -20 41540748;-697687 -23 41540747;-3177969 -25 41540741;758487 -25 41540740;157625 -26 415\
    40687;-1340739 -25 41540684;-233635 -24 41540683;-2281169 -25 41540676;-138159 -25 4154067\
    4;-62951 -24 41540655;286349 -23 41540652;-2631 -18 41540651;-521159 -23 41540644;493441 -\
    24 41540642;150839 -26 41540641;-2952835 -26 41540079;-4915025 -26 41539983;-3027501 -25 4\
    1539980;-4459843 -26 41539951;-38878529 -26 41539948;-12033961 -26 41539947;-26809 -23 415\
    39887;-10782973 -25 41539884;-11835293 -25 41539883;1290321 -25 41539882;-9134123 -25 4153\
    9881;-2589125 -25 41539791;-170927 -21 41539788;-6425945 -26 41539787;-1539935 -25 4153978\
    5;-6132287 -25 41539782;-133019 -22 41539727;-691781 -25 41539724;-2777683 -25 41539723;-1\
    290237 -25 41539717;256957 -24 41539716;73083 -26 41539663;-21871 -22 41539660;-768529 -2\
    6 41539659;-2449297 -26 41539652;202347 -24 41539650;1039869 -25 41539631;1103125 -25 4153\
    9628;-507525 -26 41539627;-2056231 -26 41539620;3221377 -25 41539618;1236545 -26 41539617;\
    -413267 -26 41538959;-2497549 -24 41538956;-45408185 -26 41538924;-13576461 -26 41538923;-\
    6537237 -24 41538703;-2247035 -25 41538700;-7063397 -24 41538699;-182689 -21 41538693;-535\
    4531 -25 41538692;-172291 -24 41538639;-1722927 -25 41538636;-1645445 -26 41538635;-25066\
    7 -23 41538628;-1406225 -25 41538626;208907 -25 41537935;-6110639 -26 41537932;-8191355 -2\
    4 41537900;-1377889 -23 41537899;-20573053 -26 41537679;-773261 -24 41537676;-22677693 -2\
    6 41537675;595671 -25 41537669;-4568409 -25 41537668;-3870843 -26 41537615;-2296139 -25 41\
    537612;-1206781 -24 41537611;-67805 -25 41537604;-1262527 -25 41537602;-401255 -26 4153700\
    7;-84093 -22 41536879;-21154425 -26 41536876;-4618225 -25 41536875;87335 -24 41536655;-660\
    0489 -24 41536651;-959295 -26 41536645;-11764593 -26 41536644;-764801 -25 41536559;-96836\
    1 -25 41536555;-398307 -24 41536548;-3087991 -25 41536545;261849 -26 41535983;-514407 -26 \
    41535855;-15248583 -26 41535852;-6683101 -26 41535851;1049853 -26 41535631;-20826061 -26 4\
    1535627;319925 -23 41535621;-10978471 -26 41535620;-1051407 -25 41535535;-5118401 -26 4153\
    5531;-658365 -26 41535524;-1508071 -24 41535521;-2625361 -26 41483628;-166401 -26 41483627\
    \x3b-146397 -25 41483403;-2569575 -26 41483397;-568967 -22 41483396;-1014095 -26 41483311"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 8663).take 144) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows).drop 471).take 144 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 471 144 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 533
    (certificateNumeral% "476601434892712198732241323724358379381428280242983792424332918358340\
    7541868678631216469")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 253).take 389)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 8663).take 144) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-40529 -23 41483307;-1073013 -26 4148\
    3300;-3371761 -26 41483298;-1085415 -24 41483297;-459045 -25 41482604;32383 -22 41482603;-\
    769919 -26 41482379;-831219 -25 41482373;-4524085 -26 41482372;-111543 -23 41482287;-4925 \
    -20 41482283;-47849 -26 41482276;-879289 -25 41482274;-325907 -24 41482273;-8479579 -26 41\
    475471;-4832697 -26 41475468;-2734615 -25 41475436;-139091 -23 41475435;-4503355 -26 41475\
    212;-301727 -23 41475211;-2048459 -25 41475205;965123 -26 41475204;-5751 -17 41475119;4865\
    95 -25 41475116;-542791 -26 41475115;-2053219 -25 41475108;950463 -26 41475106;-507573 -2\
    5 41475105;-506815 -23 41474447;-605939 -24 41474444;-1027781 -24 41474412;-224837 -24 414\
    74411;-3079557 -26 41474188;-2400751 -26 41474187;-1104593 -25 41474181;360275 -25 4147418\
    0;-306485 -25 41474095;111081 -23 41474092;-94195 -24 41474091;-1993397 -26 41474084;15924\
    79 -25 41474082;2205 -21 41474081;98053 -24 41471471;-1614731 -26 41471343;-2523917 -23 41\
    471340;-10226667 -26 41471339;-544973 -25 41471119;-25409063 -26 41471115;-1653945 -26 414\
    71109;-7198879 -26 41471108;-154577 -23 41471023;-337901 -26 41471019;-60549 -25 41471012;\
    -653111 -25 41471009;-230503 -26 41470447;-2828173 -26 41470319;-14812015 -25 41470316;-15\
    638141 -26 41470315;-76563 -24 41470255;4419337 -26 41470251;-7278871 -26 41470249;-182433\
    5 -26 41470095;-20018413 -26 41470091;-3314021 -26 41470089;932375 -25 41470085;-585059 -2\
    2 41470084;-731251 -24 41469999;-3619825 -26 41469995;-3577357 -25 41469993;-410901 -26 41\
    469988;-5260877 -25 41469985;-1006289 -24 40893804;-1051207 -24 40893803;-463043 -25 40893\
    641;-1287457 -26 40893639;-3821033 -26 40893638;-423105 -25 40893611;-3764089 -25 40893609\
    \x3b507381 -25 40893606;-13548579 -26 40893605;-3227837 -26 40893579;-2802359 -25 40893577\
    \x3b-1230167 -24 40893574;-5396193 -25 40893573;-4648743 -25 40893572;-610377 -25 40893487\
    \x3b-2389627 -26 40893483;59171 -24 40893481;-2882607 -26 40893479;-577511 -24 40893478;-8\
    67833 -25 40893477;-461973 -24 40893476;-7263705 -26 40893474;-4317281 -24 40893473;59457 \
    -23 40893451;-109773 -24 40893449;-449113 -25 40893446;-164981 -25 40893445;-3659863 -26 4\
    0893444;-1562613 -26 40893441;-1088267 -24 40893440;-305307 -25 40892780;-903671 -24 40892\
    779;-1857695 -26 40892715;-1265485 -23 40892713;-1047811 -25 40892619;-9103299 -25 4089261\
    7;-2773727 -25 40892615;-6399579 -26 40892614;-82267 -24 40892587;-382431 -22 40892585;701\
    599 -25 40892582;-3989537 -26 40892581;-28617 -19 40892555;-285203 -22 40892553;-2485597 -\
    26 40892550;31351 -22 40892549;-1268991 -23 40892548;-244313 -24 40892463;-2880129 -26 408\
    92459;-6617061 -26 40892457;-180117 -22 40892455;-187101 -22 40892454;3476813 -26 40892453\
    \x3b-8655589 -26 40892452;-852253 -22 40892450;-888375 -24 40892449;-8869803 -25 40885647;\
    -1364493 -24 40885644;-1713821 -24 40885612;-1606261 -25 40885611;-2253169 -26 40885548;-5\
    51959 -23 40885545;-6407129 -26 40885516;-511297 -23 40885513;-797053 -24 40885512;-369389\
    1 -26 40885452;-3944205 -26 40885449;-289183 -26 40885448;-10425 -20 40885447;-4627069 -2\
    6 40885446;-6333667 -26 40885420;-2749849 -25 40885419;-13171841 -26 40885417;-116661 -24 \
    40885416;132509 -25 40885414;-6665771 -25 40885413;-7796463 -26 40885388;-2604387 -25 4088\
    5387;-2098341 -24 40885385;-2317339 -26 40885384;-5785837 -26 40885382;-29613999 -26 40885\
    381;-1447989 -23 40885380;-2201527 -25 40885295;-1972181 -25 40885292;-3455125 -26 4088529\
    1;-167871 -21 40885289;-6121909 -26 40885288;-1077249 -25 40885287;-1069185 -25 40885286;-\
    7461579 -26 40885285;-3653653 -26 40885284;-1530073 -24 40885282;-4667761 -25 40885281;-18\
    45689 -25 40885260;222333 -26 40885259;-2084779 -26 40885257;-1132477 -26 40885256;-249909\
    3 -26 40885254;-581889 -26 40885253;-1066469 -25 40885252;-4007263 -25 40885249;-1920713 -\
    25 40885248;-555593 -22 40884623;46869 -25 40884620;-64673 -20 40884588;-3418673 -26 40884\
    587;-17014315 -26 40884524;-934347 -25 40884523;-19465895 -26 40884521;-1203641 -26 408844\
    92;-224139 -24 40884489;-602799 -26 40884488;-15474905 -26 40884428;-1111731 -26 40884427;\
    -517131 -21 40884425;-4722575 -24 40884424;-843169 -26 40884423;-14640467 -26 40884422;-39\
    1983 -22 40884396;-1799779 -25 40884395;-17366549 -26 40884393;-13448543 -25 40884392;-941\
    3103 -26 40884390;-1362661 -23 40884389;-156431 -25 40884364;-3734631 -26 40884363;-203274\
    5 -25 40884361;-1712925 -23 40884360;-17577553 -26 40884358;-13954425 -26 40884357;-171294\
    9 -23 40884356;130015 -25 40884271;-1661253 -24 40884268;-1481073 -25 40884267;-22704589 -\
    26 40884265;-8978297 -25 40884264;-769363 -25 40884263;-4190801 -25 40884262;-9650289 -26 \
    40884261;-10386293 -26 40884260;-138543 -20 40884258;-4140561 -26 40884257;-1197221 -24 40\
    881647;269313 -25 40881519;-4360993 -23 40881516;-20149089 -26 40881515;-1977739 -26 40881\
    455;-751793 -26 40881451;-6300851 -26 40881449;-2460207 -26 40881391;-4146081 -26 40881387\
    \x3b-1791207 -25 40881385;-6025527 -26 40881384;947749 -26 40881383;-2506069 -26 40881355;\
    -2166881 -26 40881353;530543 -26 40881351;-1332207 -26 40881350;-6810057 -26 40881327;-224\
    56413 -26 40881323;-6591511 -26 40881321;1086617 -26 40881319;-524391 -26 40881318;-349707\
    3 -25 40881317;-5569361 -25 40881295;-359865 -20 40881291;-6636649 -26 40881289;-954593 -2\
    3 40881287;-2041921 -26 40881286;-9844355 -25 40881285;-12593871 -26 40881284;-798655 -24 \
    40881199;-5263305 -26 40881195;-4364291 -26 40881193;-4587647 -26 40881191;154149 -26 4088\
    1190;-8067313 -26 40881189;-6345469 -26 40881188;-14525849 -26 40881185;-3591549 -26 40881\
    167;-981595 -26 40881163;-3293959 -26 40881161;-96747 -21 40881159;-1395315 -26 40881158;-\
    3376321 -26 40881157;-1582551 -25 40881156;-1953661 -25 40881153;-1179643 -25 40881152;-29\
    04643 -26 40880623;550197 -24 40880495;-5769065 -24 40880492;-3378363 -24 40880491;-129537\
    9 -26 40880431;-6727291 -25 40880427;-14029881 -26 40880425;-959179 -25 40880367;-191035 -\
    26 40880363;-3555285 -25 40880361;-8514021 -24 40880360;-5690687 -26 40880359;-8428653 -2\
    6 40880331;-1048733 -24 40880329;-11283279 -26 40880327;-7114331 -26 40880326;-634969 -23 \
    40880303;-19530063 -26 40880299;-31349 -23 40880297;-113655 -22 40880295;-759675 -23 40880\
    294;-8560089 -26 40880293;-657125 -25 40880271;-6095129 -25 40880267;-2053 -20 40880265;-7\
    145861 -25 40880263;-502859 -24 40880262;-822767 -25 40880261;-8186831 -26 40880260;-10852\
    61 -24 40880175;-162197 -20 40880171;-12042175 -26 40880169;-7558411 -25 40880167;-278989 \
    -23 40880166;-8109347 -25 40880165;-4351147 -25 40880164;-8289727 -25 40880161;-357835 -2\
    6 40879467;-1168075 -26 40879403;-456505 -26 40879401;-1654577 -26 40879307;987153 -26 408\
    79305;1267747 -25 40879303;168625 -22 40879302;-347615 -23 40879275;-18583 -22 40879273;38\
    0259 -26 40879270;91055 -22 40879269;-668915 -23 40879243;-3199519 -26 40879241;-1075119 -\
    24 40879238;-1036719 -26 40879237;-50941 -23 40879236;-1277837 -25 40879115;-555003 -25 40\
    879113;-92925 -23 40879110;-136191 -23 40879109;-566943 -25 40879108;534855 -26 40879104;-\
    33697 -22 40878443;-1024481 -26 40878379;-904523 -24 40878377;-1473901 -26 40878283;-64190\
    81 -26 40878281;-20591039 -26 40878279;-1685885 -25 40878278;-1246711 -25 40878251;381634\
    7 -26 40878249;8572247 -26 40878246;-1590025 -24 40878245;75547 -26 40878219;-639369 -24 4\
    0878217;-2938057 -25 40878214;484623 -24 40878213;-2657293 -25 40878212;-74563 -25 4087741\
    9;-358267 -25 40877227;-626649 -23 40877225;-173579 -23 40877221;-143847 -26 40877099;-141\
    6939 -25 40877097;79425 -25 40877095;201453 -25 40877094;-263625 -24 40877093;-784763 -26 \
    40877090;28757 -22 40877089;-73537 -24 40877067;-513571 -25 40877061;-116863 -26 40877057;\
    -525485 -25 40877056;-47975 -23 40876395;-187883 -25 40876203;-1723093 -23 40876201;-15988\
    93 -24 40876197;-2220497 -26 40876075;-6140895 -26 40876073;-1768695 -24 40876071;-227375\
    3 -25 40876070;-5323581 -26 40876069;-366285 -21 40876066;599935 -25 40876065;-1123081 -2\
    4 40631695;-7238849 -26 40631692;-1972655 -24 40631660;-1370559 -25 40631659;400967 -23 40\
    631596;-1536503 -26 40631593;-89767 -26 40631500;-1598531 -26 40631497;-651143 -26 4063149\
    5;-623565 -26 40631494;-5419095 -26 40631468;562379 -26 40631467;-15303823 -26 40631465;-2\
    128155 -24 40631462;-33977003 -26 40631461;-283127 -23 40631436;-2260961 -26 40631435;-211\
    8275 -26 40631433;-11773469 -26 40631430;-9710491 -25 40631429;-14962613 -26 40631428;1321\
    51 -25 40631404;-682211 -25 40631403;240989 -24 40631401;-8266937 -26 40631398;-1580491 -2\
    5 40631397;1103805 -26 40631396;-2989903 -25 40631395;-553233 -24 40631343;-58081 -25 4063\
    1340;-3047541 -26 40631339;1082159 -25 40631337;-1053527 -25 40631335;306707 -26 40631334;\
    -1748475 -25 40631333;-3310787 -26 40631332;-2918717 -24 40631331;-5541905 -26 40631330;-2\
    5748999 -26 40631329;865671 -25 40631308;834659 -26 40631307;-870995 -25 40631305;-55411 -\
    24 40631302;-855741 -26 40631301;-3976829 -26 40631300;-31753 -20 40631299;1384989 -25 406\
    31297;-2124215 -25 40631296;-538891 -25 40630671;-264751 -22 40630668;-33173 -21 40630636;\
    -1014415 -26 40630635;1504635 -26 40630572;-999761 -26 40630571;-20373829 -26 40630569;155\
    0707 -25 40630476;-126991 -22 40630475;-14574565 -26 40630473;-1113713 -26 40630471;-22754\
    19 -25 40630470;-2567129 -25 40630444;-233 -16 40630443;-2506651 -23 40630441;-13721243 -2\
    6 40630438;-1038455 -23 40630437;-7403521 -26 40630412;-2024007 -25 40630411;755001 -25 40\
    630409;-1905843 -24 40630406;-1565357 -24 40630405;-1721523 -25 40630404;-75095 -22 406303\
    80;-140115 -23 40630379;-3723949 -26 40630377;1319 -24 40630374;-837249 -26 40630373;-1450\
    937 -24 40630372;-4957169 -26 40630371;-215741 -23 40630319;-19831 -25 40630316;-106487 -2\
    1 40630315;1770993 -26 40630313;-966081 -26 40630311;-164839 -26 40630310;1089423 -26 4063\
    0309;-686889 -25 40630308;-4067879 -25 40630307;-3600095 -25 40630306;-1397415 -25 4063030\
    5;-26558471 -26 40627695;-2589697 -25 40627599;-1525543 -24 40627596;-5061641 -23 40627567\
    \x3b-1785909 -24 40627564;-1654277 -25 40627563;1049595 -26 40627503;741689 -24 40627500;-\
    320835 -25 40627499;-3710271 -25 40627497;-3520033 -26 40627439;-1476375 -24 40627435;-294\
    4585 -26 40627433;-1841133 -24 40627431;57791 -23 40627404;-2864307 -26 40627403;-243393 -\
    23 40627401;-427379 -25 40627399;1133903 -26 40627398;-16848183 -26 40627375;-6036579 -25 \
    40627372;-3390119 -26 40627371;-3886585 -24 40627369;-10091861 -25 40627367;-8258615 -26 4\
    0627366;-1045179 -22 40627365;-8060203 -26 40627343;-2803211 -25 40627340;-3462003 -25 406\
    27339;-126871 -25 40627337;-31215 -26 40627335;-7448255 -26 40627334;-23809997 -25 4062733\
    3;-1829833 -23 40627332;-1880969 -26 40627311;-1530789 -26 40627308;-4894235 -25 40627307;\
    -56141 -20 40627305;-13337339 -26 40627303;-5881107 -26 40627302;-4890169 -26 40627301;-28\
    3879 -26 40627300;797577 -26 40627299;-2464561 -25 40627247;-1237769 -26 40627244;-129586\
    5 -26 40627243;-3003579 -26 40627241;-1352153 -25 40627239;84803 -22 40627238;-5484361 -2\
    6 40627237;-42419 -24 40627236;-10388989 -26 40627235;-2378137 -25 40627233;3662197 -25 40\
    627215;593681 -26 40627212;-847703 -24 40627211;43355 -26 40627209;768749 -26 40627207;-24\
    9187 -26 40627206;-1667127 -26 40627205;-2745961 -25 40627204;-111579 -25 40627203"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 642).take 236) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.rows.drop 130).take 236 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 130 236
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 8807).take 425) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows).drop 103).take 425 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 103 425 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 661
    (certificateNumeral% "456296722401673150263848827074209734765851711109533484965942690380388\
    3715473264625158817304097825966627206280379893239017866376680125992657656125110710888612\
    5426646638862693336489826862562397874274050499054042106444409675218697425440359009749312\
    9162982251300929195557426619863771378385569009687603445760")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 642).take 236)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 8807).take 425) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-347321 -26 40627201;-694031 -26 4062\
    7200;-39621 -19 40626671;-1231591 -25 40626575;-1231329 -24 40626572;-5698223 -24 40626543\
    \x3b-138357 -21 40626540;2038605 -26 40626539;-1743021 -22 40626479;407411 -24 40626476;-1\
    0955947 -26 40626475;-18791365 -25 40626473;-4394823 -26 40626415;-1257377 -26 40626411;-6\
    277319 -26 40626409;-28885909 -26 40626407;1107967 -25 40626380;-12247135 -26 40626379;-24\
    711 -25 40626377;-6508215 -25 40626375;-8301375 -26 40626374;-8416097 -25 40626351;-103703\
    73 -26 40626348;-2366233 -25 40626347;-11214975 -24 40626345;-50399355 -25 40626343;-39798\
    1 -20 40626342;-17372233 -25 40626341;-16874069 -26 40626319;-5832155 -26 40626316;-374507\
    1 -25 40626315;-11324751 -26 40626313;-2533387 -23 40626311;-17838327 -26 40626310;-536418\
    79 -26 40626309;-2885943 -23 40626308;-20362223 -26 40626287;-1018493 -25 40626284;-256269\
    3 -25 40626283;-21446173 -26 40626281;-1226623 -23 40626279;-2221271 -26 40626278;-293646\
    3 -24 40626277;-22968009 -25 40626276;-1501845 -23 40626275;-133019 -25 40626223;-1509201 \
    -26 40626220;-1375411 -24 40626219;-5868999 -26 40626217;-15121545 -26 40626215;-2112191 -\
    25 40626214;-8708507 -26 40626213;-619555 -26 40626212;-5004527 -26 40626211;-2363775 -26 \
    40626209;-16480883 -25 40625551;-35838949 -26 40625548;35 -24 40625516;-3183111 -26 406255\
    15;293651 -24 40625452;-890187 -25 40625451;-2321973 -25 40625449;-1943 -26 40625356;-2073\
    129 -26 40625355;-1802465 -26 40625353;-9544835 -26 40625351;-3813023 -26 40625350;-317591\
    93 -26 40625324;-6482749 -26 40625323;-222429 -24 40625321;-4532543 -24 40625318;223021 -2\
    4 40625317;-23462621 -26 40625292;-2884987 -24 40625291;-507253 -25 40625289;-3064685 -25 \
    40625286;-12203371 -26 40625285;-5867813 -26 40625284;2546185 -26 40625260;-326081 -23 406\
    25259;-156147 -24 40625257;-4539911 -25 40625254;-5300851 -26 40625253;-4335203 -26 406252\
    52;83033 -26 40625251;7268437 -26 40625164;-2462605 -26 40625163;48705 -22 40625161;-28554\
    55 -26 40625158;-4217491 -26 40625157;-3677627 -25 40625156;1404011 -26 40625155;-1707575 \
    -25 40625152;-10575041 -25 40624527;-6558189 -25 40624524;831151 -25 40624492;-1423879 -2\
    6 40624491;-4372819 -23 40624428;-96319 -25 40624427;-7131693 -25 40624425;-8318791 -26 40\
    624332;-2440813 -26 40624331;-8615335 -26 40624329;-19852145 -26 40624327;-31486003 -26 40\
    624326;-20181533 -26 40624300;-1826745 -24 40624299;-3020203 -25 40624297;-48322563 -26 40\
    624294;-1003595 -25 40624293;-28236599 -26 40624268;-3624691 -26 40624267;-2809271 -24 406\
    24265;-13084473 -26 40624262;-12120301 -26 40624261;-493751 -22 40624260;-5799733 -24 4062\
    4236;-58673 -20 40624235;-17834433 -26 40624233;-5691991 -25 40624230;-695013 -23 40624229\
    \x3b-36192143 -26 40624228;-2326089 -24 40624227;-3945361 -25 40623503;-4567283 -24 406235\
    00;-4107437 -25 40623468;-54089 -21 40623467;-13754151 -26 40623404;118463 -26 40623401;-8\
    74595 -24 40623308;-625159 -26 40623305;-15443 -25 40623303;-1014095 -25 40623302;-1364921\
    9 -26 40623276;-45387 -20 40623275;-8937641 -24 40623273;-4190681 -24 40623270;-2358951 -2\
    5 40623269;-2722447 -25 40623244;-3055557 -26 40623243;-180619 -22 40623241;-1239011 -26 4\
    0623238;-3894641 -25 40623237;-638725 -25 40623236;317715 -25 40623151;-2145995 -24 406231\
    48;-3151857 -26 40623147;-5252705 -25 40623145;-1378945 -26 40623143;-7959591 -26 40623142\
    \x3b-4109243 -25 40623141;-2620763 -26 40623140;-658541 -25 40623138;-1161677 -26 40623137\
    \x3b-1045169 -26 40623116;72667 -23 40623115;-588621 -24 40623113;-78055 -22 40623110;-350\
    311 -26 40623109;-576311 -24 40623108;-1486973 -26 40623105;-2230539 -26 40623104;239849 -\
    24 40622479;-7003691 -26 40622476;-2749331 -25 40622444;-100055 -23 40622443;-7945835 -26 \
    40622380;-126345 -23 40622379;-10605763 -25 40622377;-843911 -23 40622284;-1047965 -26 406\
    22283;-10245103 -25 40622281;897643 -24 40622279;-11388819 -26 40622278;3278541 -26 406222\
    52;-2322741 -26 40622251;-5985347 -24 40622249;-15143737 -26 40622246;-9946849 -26 4062224\
    5;-15363191 -26 40622220;-183333 -22 40622219;-15257461 -25 40622217;-1845163 -23 40622214\
    \x3b-13332651 -26 40622213;-12224741 -25 40622212;2649257 -25 40622127;-7076541 -26 406221\
    24;-2528419 -26 40622123;-36013433 -26 40622121;377065 -26 40622119;-654729 -21 40622118;-\
    13652529 -26 40622117;-11447337 -25 40622116;162629 -24 40622114;-5458315 -26 40622113;-27\
    88439 -26 40619503;247801 -25 40619407;-5898913 -24 40619404;-932151 -25 40619375;-1572782\
    5 -24 40619372;-19009319 -26 40619371;-110063 -22 40619311;-9502687 -26 40619308;429853 -2\
    5 40619307;-4095463 -26 40619305;-8159373 -26 40619247;-911113 -24 40619243;-2530053 -26 4\
    0619241;-1276649 -24 40619239;-2101167 -26 40619212;-1676485 -26 40619211;-360927 -26 4061\
    9209;-4379 -23 40619207;-193781 -24 40619206;-5683485 -26 40619183;-23352685 -26 40619180;\
    -17821727 -26 40619179;-307167 -19 40619177;-5978161 -26 40619175;-10635107 -26 40619174;-\
    26414949 -26 40619173;-160835 -26 40619151;-9843141 -25 40619148;-20467765 -26 40619147;-3\
    58653 -23 40619145;-2505027 -26 40619143;59705 -24 40619142;-35859127 -26 40619141;-193216\
    17 -26 40619140;-1110999 -24 40619055;-4221467 -25 40619052;-885853 -24 40619051;-5828505 \
    -25 40619049;-292511 -24 40619047;-5021013 -26 40619046;-660317 -22 40619045;-6803479 -26 \
    40619044;-5742783 -24 40619041;-2835487 -25 40619023;-1019447 -26 40619020;-681029 -26 406\
    19019;-8425081 -26 40619017;-2304465 -24 40619015;-839909 -26 40619014;-3239745 -25 406190\
    13;-6166999 -26 40619012;-592267 -24 40619009;-8592735 -26 40619008;-3956133 -26 40618479;\
    539441 -24 40618383;-7071969 -25 40618380;-50535 -24 40618351;-9821983 -24 40618348;-12578\
    233 -26 40618347;287697 -25 40618287;-12891181 -26 40618284;-3698107 -25 40618283;-1928266\
    5 -26 40618281;-1472741 -24 40618223;-244771 -26 40618219;-1439195 -26 40618217;1490409 -2\
    6 40618215;-2881059 -26 40618188;-5200883 -26 40618187;-9378299 -26 40618185;-5409409 -26 \
    40618183;-2208111 -24 40618182;-2686075 -23 40618159;-6469147 -25 40618156;-16299663 -26 4\
    0618155;-3004613 -23 40618153;-4662063 -26 40618151;-3985363 -24 40618150;-14991007 -26 40\
    618149;141181 -21 40618127;-27328929 -26 40618124;-1104775 -22 40618123;-24192099 -26 4061\
    8121;-2244645 -26 40618119;-989313 -23 40618118;-3702275 -24 40618117;-35459941 -26 406181\
    16;-1684211 -24 40618031;-14346117 -26 40618028;-2541461 -24 40618027;-36657805 -26 406180\
    25;-12281773 -26 40618023;-12816499 -26 40618022;-21996121 -26 40618021;-13310291 -25 4061\
    8020;-14586095 -25 40618017;2693429 -26 40617356;-84749 -24 40617323;273905 -25 40617260;-\
    485355 -25 40617259;-1826235 -26 40617257;-199503 -22 40617164;-1267499 -26 40617163;17849\
    73 -26 40617161;-491907 -25 40617159;-235443 -26 40617158;-101755 -24 40617132;-507163 -2\
    5 40617131;-3347007 -25 40617129;-136319 -22 40617126;-4791007 -26 40617125;2514333 -26 40\
    617100;-1078315 -24 40617099;-741463 -25 40617097;-1705175 -25 40617094;-2069723 -24 40617\
    093;-381573 -25 40617092;-1609491 -26 40616972;-713365 -25 40616971;-33743 -20 40616969;-5\
    022699 -26 40616966;162547 -24 40616965;-4544295 -26 40616964;-4854537 -26 40616960;35177\
    7 -25 40616332;-322661 -25 40616299;450217 -25 40616236;19565 -24 40616235;-721447 -24 406\
    16233;-1238337 -25 40616140;-499089 -24 40616139;31525 -24 40616137;-1596775 -24 40616135;\
    -1353057 -24 40616134;-7052337 -25 40616108;-820341 -24 40616107;-470565 -25 40616105;2936\
    931 -25 40616102;-732381 -25 40616101;129223 -22 40616076;-99451 -23 40616075;3431373 -26 \
    40616073;64211 -22 40616070;1140847 -26 40616069;-5227613 -26 40616068;-421329 -25 4061530\
    8;17033 -25 40615275;-3082031 -26 40615212;63297 -26 40615211;-17451299 -26 40615209;-8359\
    83 -26 40615116;-353441 -26 40615115;-3832925 -26 40615113;-322253 -26 40615111;-131627 -2\
    6 40615110;-11657925 -26 40615084;-753419 -26 40615083;-1967643 -23 40615081;-18085751 -2\
    6 40615078;-3066995 -25 40615077;-330449 -25 40615020;-509943 -24 40615017;895061 -26 4061\
    5014;-1837423 -26 40615013;857051 -26 40615011;-234813 -26 40614956;-679497 -26 40614955;-\
    893401 -25 40614953;-52053 -24 40614951;-595939 -26 40614950;-358535 -26 40614949;-538183 \
    -25 40614947;-176649 -25 40614946;-484939 -26 40614945;-3536935 -25 40614924;-91729 -24 40\
    614923;-6081155 -26 40614921;-4234783 -26 40614918;-3371199 -26 40614917;-342503 -24 40614\
    915;322495 -25 40614913;-1457665 -26 40614912;-1411365 -26 40614284;-210927 -24 40614251;-\
    1254829 -24 40614188;31759 -25 40614187;-3628837 -24 40614185;-363707 -26 40614092;-106555\
    1 -25 40614091;-2338167 -24 40614089;-4348143 -25 40614087;-493227 -24 40614086;-3822583 -\
    26 40614060;-908789 -25 40614059;-27299787 -26 40614057;-12021665 -26 40614054;-5910313 -2\
    6 40614053;-40123 -24 40613996;443121 -26 40613993;-86987 -24 40613990;-7979195 -26 406139\
    89;-924327 -26 40613987;-2438349 -26 40613932;-1628453 -26 40613931;-3243779 -25 40613929;\
    -3157175 -25 40613927;-5373849 -25 40613926;-10647219 -26 40613925;-4272769 -26 40613923;-\
    348859 -23 40613922;-2921819 -26 40613921;-634867 -22 40611311;-160453 -25 40611179;-43016\
    89 -25 40610991;-5904645 -26 40610988;1169433 -26 40610987;269765 -23 40610985;-29767847 -\
    26 40610981;-32702031 -26 40610927;-1536181 -26 40610924;-23694901 -26 40610921;-2239765 -\
    23 40610919;-20648443 -26 40610917;-19973507 -26 40610915;-108293 -25 40610860;-522281 -2\
    6 40610859;-10545689 -26 40610857;402565 -24 40610855;-1407493 -26 40610854;-1219961 -25 4\
    0610853;186265 -26 40610851;-85785 -25 40610849;-10649651 -25 40610831;-5439499 -26 406108\
    27;-18329181 -26 40610821;-33006477 -26 40610819;-389895 -25 40610817;-7405903 -26 4061081\
    6;221663 -25 40610287;-556035 -25 40610155;4206759 -26 40609967;-381129 -25 40609964;-1355\
    249 -25 40609963;-5396831 -25 40609961;-12423537 -26 40609957;281847 -22 40609903;336841 -\
    26 40609900;7889883 -26 40609897;62159 -21 40609895;-2961397 -26 40609893;-2802491 -26 406\
    09891;20263 -20 40609836;90283 -22 40609835;-572633 -25 40609833;99963 -22 40609831;-98305\
    5 -24 40609830;-1022681 -25 40609829;-1025277 -25 40609827;-2113133 -25 40609825;-2059249 \
    -24 40607116;22899 -23 40607083;-6008469 -24 40606892;6603 -24 40606891;-18179709 -26 4060\
    6889;-534917 -22 40606885;-459351 -24 40606764;-889091 -26 40606763;-17913013 -26 40606761\
    \x3b-183531 -25 40606759;-2332537 -26 40606758;-418485 -25 40606757;27303 -24 40606754;112\
    843 -26 40606753;-216129 -21 40606732;-1137 -20 40606731;37153 -24 40606725;-919675 -26 40\
    606721;50185 -23 40606720;-631277 -22 40606092;-114977 -24 40606059;-7852247 -26 40605868;\
    -689147 -25 40605867;-30549927 -26 40605865;-3263297 -24 40605861;-7058591 -26 40605740;-7\
    69529 -25 40605739;-12450019 -26 40605737;380215 -25 40605735;-669129 -23 40605734;-202371\
    9 -23 40605733;116981 -25 40605730;-2486389 -25 40605729;-336077 -23 40500719;-2206239 -2\
    4 40500591;-6329901 -26 40500588;-829815 -23 40500587;-249165 -22 40500527;997723 -25 4050\
    0523;-3990567 -26 40500521;-269313 -26 40500427;-1275363 -26 40500425;129735 -23 40500422;\
    -948789 -26 40500399;-4407873 -26 40500395;-8656915 -26 40500393;-4777945 -25 40500390;-53\
    6849 -20 40500389;-522043 -24 40500367;-733661 -25 40500363;-1061539 -26 40500361;-200157\
    1 -24 40500358;-10920475 -26 40500357;-13816139 -26 40500356;-1763689 -26 40500303;-212531\
    5 -25 40500300;-361357 -26 40500299;-57057 -24 40500297"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 878).take 161) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.rows).drop 366).take 161 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 366 161
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 9232).take 482) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows.drop 16).take 482 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 16 482 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 643
    (certificateNumeral% "299478234878802885700635885524942409663264009274778073778426806812776\
    1676327645846746851445653970234000490766283659861095880424215624077983001868774905305360\
    4535715765760363887712111839847263289920167124400956508889954234644980481894226163473236\
    900265853914319768734996672524710511264218394975086010766295589")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 878).take 161)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 9232).take 482) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-216993 -21 40500294;-6438129 -26 405\
    00293;-64619 -24 40500292;-1529827 -23 40500291;-9472737 -25 40500290;-358221 -25 40500271\
    \x3b-2181525 -26 40500267;1300413 -26 40500265;-227371 -25 40500262;-1170001 -26 40500261;\
    -1664433 -25 40500260;-9449623 -26 40500258;-3120993 -24 40500257;-146163 -26 40500239;-74\
    5677 -26 40500235;-997581 -25 40500233;-517991 -25 40500230;-3876649 -26 40500229;-240193\
    1 -25 40500228;-151987 -25 40500226;-1556773 -26 40500225;-6004595 -26 40500224;-555189 -2\
    6 40499695;-1824781 -26 40499567;-107035 -22 40499564;-981455 -26 40499563;-1759973 -26 40\
    499503;-329215 -24 40499499;-3543003 -24 40499497;-541291 -25 40499407;-2080807 -26 404994\
    03;-6816773 -26 40499401;-156105 -25 40499398;-3602025 -25 40499375;-5387101 -26 40499371;\
    -4163677 -24 40499369;-13765305 -26 40499366;-16506967 -26 40499365;-1248943 -25 40499343;\
    -3802483 -25 40499339;-713947 -24 40499337;-5616933 -26 40499334;-4756689 -25 40499333;-20\
    73455 -26 40499332;-43837 -25 40499279;-1257087 -25 40499276;-915085 -25 40499275;-230798\
    7 -26 40499273;-2969407 -26 40499270;-6610469 -26 40499269;-4756667 -25 40499268;-1225102\
    9 -26 40499267;-1950613 -25 40499266;-9449 -22 40499247;-347645 -23 40499243;158735 -24 40\
    499241;-224217 -26 40499238;-838403 -25 40499237;-486903 -26 40499236;-1539495 -25 4049923\
    4;-1185511 -26 40499233;-2108441 -26 40498671;-7787131 -26 40498543;-42459997 -26 40498540\
    \x3b-1511511 -22 40498539;-768147 -24 40498479;213707 -25 40498475;-2397273 -26 40498473;-\
    1278313 -26 40498383;-6373597 -25 40498379;1657933 -26 40498377;-4580221 -25 40498374;-267\
    4939 -26 40498351;-6380193 -24 40498347;-3331471 -26 40498345;-18739297 -26 40498342;-4259\
    517 -25 40498341;-327311 -23 40498319;-7255713 -26 40498315;876469 -25 40498313;1019153 -2\
    6 40498310;-20120159 -26 40498309;-4070877 -26 40498308;-2215145 -26 40498255;-17567789 -2\
    6 40498252;-1541755 -26 40498251;-3367583 -26 40498249;-15423351 -26 40498246;60327 -24 40\
    498245;-216539 -24 40498244;-15709703 -26 40498243;248107 -26 40498242;-859077 -25 4049819\
    1;575947 -24 40498187;-135873 -24 40498185;-2407087 -25 40498182;222693 -25 40498181;-3019\
    69 -23 40498180;-150219 -21 40498178;-614641 -24 40498176;-95815 -22 40497647;-3106423 -2\
    6 40497519;-22694887 -26 40497516;-8581445 -26 40497515;-1464749 -26 40497455;-3432509 -2\
    3 40497451;-6513643 -25 40497449;-2973 -26 40497359;-3561317 -25 40497355;-265925 -23 4049\
    7353;-28015523 -26 40497350;-9394327 -26 40497327;-13135963 -25 40497323;-14386593 -25 404\
    97321;-43297289 -25 40497318;-4530845 -23 40497317;-3981585 -26 40497295;-1867697 -23 4049\
    7291;-14378721 -26 40497289;-1010955 -24 40497286;-30585111 -26 40497285;-12654729 -26 404\
    97284;-1354823 -26 40497231;-11223903 -25 40497228;-25742085 -26 40497227;-9341195 -25 404\
    97225;-15570425 -26 40497222;-2853699 -23 40497221;-34277913 -26 40497220;-13321995 -26 40\
    497219;-700039 -22 40497218;-9298997 -26 40492527;-23286531 -26 40492431;-1294163 -23 4049\
    2428;-8680011 -26 40492399;-11430641 -26 40492396;-4153333 -26 40492395;-323439 -23 404923\
    35;-11606561 -26 40492332;877233 -25 40492331;-1816497 -26 40492329;-2666765 -26 40492239;\
    -3514941 -26 40492236;19617 -24 40492235;-447849 -25 40492233;324807 -26 40492230;-538708\
    9 -25 40492207;-7630333 -25 40492204;-1829927 -24 40492203;-43330407 -26 40492201;-2496911\
    7 -26 40492198;-3191097 -23 40492197;-5373665 -26 40492175;-755881 -23 40492172;-1218023 -\
    25 40492171;-1623449 -26 40492169;-1240869 -24 40492166;-338091 -20 40492165;445169 -26 40\
    492164;-9136357 -26 40492111;-6037671 -26 40492108;-812499 -25 40492107;-128161 -22 404921\
    05;-5187195 -26 40492102;-5711771 -24 40492101;-319055 -23 40492100;-5344557 -26 40492098;\
    -1179271 -25 40492079;-4738865 -26 40492076;-1989807 -26 40492075;-2062907 -24 40492073;-1\
    958471 -24 40492070;-3948285 -26 40492069;-861383 -25 40492068;-4789029 -26 40492066;-8518\
    33 -26 40492065;-1333709 -25 40492047;-1108949 -26 40492044;222509 -25 40492043;-2639449 -\
    26 40492041;-2042085 -26 40492038;-3276081 -24 40492037;-20500065 -26 40492036;-4004103 -2\
    6 40492034;330725 -26 40492033;-1775095 -26 40492032;614359 -24 40491503;-1885267 -25 4049\
    1407;-285365 -22 40491404;-2643503 -25 40491375;-3351611 -25 40491372;-924701 -25 40491371\
    \x3b-2507447 -24 40491311;663479 -25 40491308;-1191851 -26 40491307;-12605891 -25 40491305\
    \x3b-753857 -24 40491215;-395487 -25 40491212;-444731 -24 40491211;-575941 -22 40491209;-2\
    085719 -24 40491206;-194301 -22 40491183;2534987 -25 40491180;-686961 -23 40491179;-273225\
    61 -26 40491177;-13419903 -26 40491174;-16089543 -26 40491173;-5190529 -25 40491151;-10356\
    889 -26 40491148;-1830459 -25 40491147;-5497721 -25 40491145;-402137 -22 40491142;-1276624\
    3 -26 40491141;-11790937 -26 40491140;-2326937 -26 40491087;1398249 -26 40491084;-3238769 \
    -26 40491083;-2241451 -24 40491081;-10233775 -26 40491078;-7537931 -26 40491077;-11923245 \
    -26 40491076;4330441 -26 40491074;3703829 -26 40491055;-4665355 -26 40491052;-1243199 -25 \
    40491051;-15526791 -26 40491049;-9682739 -26 40491046;-7153275 -26 40491045;-9161259 -26 4\
    0491044;46347 -20 40491042;-1689319 -24 40491041;-12528139 -26 40490479;-130207 -22 404903\
    83;-242865 -25 40490380;-33870563 -25 40490351;-2387881 -23 40490348;-37579785 -26 4049034\
    7;-249633 -23 40490287;-2768565 -26 40490284;552423 -26 40490283;-796015 -24 40490281;-291\
    4535 -25 40490191;-7549853 -25 40490188;-7245305 -26 40490187;376671 -26 40490185;-953326\
    7 -25 40490182;-5429945 -24 40490159;-33479297 -26 40490156;-45451597 -26 40490155;-864808\
    3 -25 40490153;-27947525 -26 40490150;-20753703 -25 40490149;-17207173 -26 40490127;-17116\
    87 -26 40490124;-20966993 -26 40490123;23483 -23 40490121;-2765315 -26 40490118;-40126615 \
    -26 40490117;-3323871 -25 40490116;-5085497 -25 40490063;-7186841 -25 40490060;-161557 -2\
    6 40490059;-4144685 -26 40490057;-20867143 -26 40490054;-4016731 -24 40490053;-513183 -23 \
    40490052;-5002779 -26 40490050;-4336819 -26 40489999;-17722145 -26 40489996;-16165247 -26 \
    40489995;-6003581 -26 40489993;-20040077 -26 40489990;-3184871 -23 40489989;-6643009 -24 4\
    0489988;-1742883 -24 40489986;-14414619 -26 40489984;141683 -22 40489455;418749 -24 404893\
    59;-829869 -26 40489356;-32625179 -26 40489327;436981 -26 40489324;-1008249 -22 40489323;1\
    493389 -24 40489263;-476947 -24 40489260;-2159643 -22 40489259;-2880633 -26 40489257;-6390\
    847 -26 40489167;-11507491 -26 40489164;-10392147 -26 40489163;-1125895 -24 40489161;-1069\
    3505 -25 40489158;-9609943 -26 40489135;-18304081 -26 40489132;-21715875 -26 40489131;-457\
    8999 -25 40489129;-13791535 -24 40489126;-14521063 -26 40489125;-5587689 -25 40489103;1162\
    043 -26 40489100;-3076621 -23 40489099;-4954461 -26 40489097;-111327 -22 40489094;-230149\
    7 -25 40489093;-9169877 -26 40489092;-7754001 -26 40489039;-3043665 -25 40489036;-2191187\
    1 -26 40489035;-18565325 -26 40489033;-2718959 -23 40489030;-11935067 -26 40489029;-788792\
    9 -24 40489028;-4965257 -26 40489026;-281129 -22 40488431;-300095 -22 40488303;-39991791 -\
    26 40488300;-19909239 -26 40488299;-7355097 -26 40488235;121175 -26 40488233;-1369573 -26 \
    40488143;-2429253 -25 40488139;17659 -23 40488137;-1513191 -26 40488134;-935899 -25 404881\
    11;-10383011 -25 40488107;-23121723 -26 40488105;-1251051 -23 40488102;-1060729 -22 404881\
    01;-124609 -25 40488079;-9298649 -25 40488075;-302601 -26 40488073;1372177 -26 40488070;-2\
    550041 -26 40488069;-9839061 -26 40488068;-3793483 -26 40487983;-6992453 -26 40487979;-678\
    0009 -26 40487977;-6773935 -26 40487974;-194477 -22 40487973;-1178019 -26 40487972;-343972\
    5 -24 40487969;-2111515 -25 40487951;-3433395 -26 40487947;-1154455 -25 40487945;-2160557 \
    -26 40487942;-1499043 -26 40487941;-756557 -26 40487940;-2899471 -26 40487937;-4109999 -2\
    6 40487936;-1547329 -26 40487407;-2214721 -26 40487279;-22430611 -26 40487276;-7710363 -2\
    5 40487275;-904597 -24 40487211;-4947499 -25 40487209;-768091 -26 40487119;-9724521 -26 40\
    487115;41819 -26 40487113;-12051313 -26 40487110;-1076713 -25 40487087;-2406853 -24 404870\
    83;-15042919 -26 40487081;-2494927 -26 40487078;-3833215 -24 40487077;451295 -26 40487055;\
    -20631489 -26 40487051;-11302615 -26 40487049;395497 -23 40487046;-1205081 -25 40487045;-1\
    5175517 -26 40487044;-2491173 -26 40486959;-16836497 -26 40486955;-1651433 -23 40486953;-2\
    049395 -24 40486950;-8326685 -26 40486949;-6182897 -26 40486948;-17799191 -26 40486945;-19\
    21607 -26 40486383;-415187 -24 40486255;-7374207 -25 40486252;-2228083 -25 40486251;-45974\
    7 -26 40486187;-529817 -24 40486185;232099 -26 40486095;-659163 -23 40486091;1412453 -26 4\
    0486089;-4046737 -25 40486086;-591857 -24 40486063;2053781 -25 40486059;-6251801 -26 40486\
    057;66065 -22 40486054;-3529181 -25 40486053;3842053 -26 40486027;5443 -21 40486025;38943\
    5 -26 40486022;-3536269 -25 40486021;-317637 -25 40486020;-101511 -24 40485903;-196749 -2\
    2 40485899;-498219 -24 40485897;-4672391 -26 40485894;-1782807 -26 40485893;-462341 -24 40\
    485892;-6016917 -26 40485888;-20737 -26 40485359;-103529 -23 40485231;-14055167 -26 404852\
    28;-675429 -25 40485227;-138943 -24 40485167;-1619439 -25 40485163;-2378403 -25 40485161;-\
    1618173 -26 40485071;-1490537 -26 40485067;103071 -26 40485065;-5708225 -26 40485062;-2972\
    973 -24 40485035;-755559 -25 40485033;4049045 -26 40485030;-609809 -24 40485029;-62205 -2\
    4 40485007;3462763 -25 40485003;-1920923 -26 40485001;-1483107 -25 40484998;-204299 -23 40\
    484997;-2884919 -25 40484996;84297 -23 40484335;-461045 -24 40484204;-912197 -26 40484203;\
    -1490641 -26 40484143;-1141143 -24 40484139;-6557545 -25 40484137;-1597429 -26 40484043;-4\
    44521 -23 40484041;-506985 -25 40484038;-701481 -25 40484015;-790625 -22 40484011;-430128\
    9 -25 40484009;-945835 -22 40484006;-898569 -23 40484005;-889437 -26 40483919;-1022253 -2\
    6 40483916;-551041 -26 40483915;-6974249 -26 40483913;-567993 -26 40483910;-9500899 -26 40\
    483909;-4245397 -25 40483907;-757313 -25 40483906;22413 -26 40483887;-343081 -25 40483883;\
    -1102337 -26 40483881;-152049 -24 40483878;625153 -26 40483877;-1719685 -26 40483874;-1189\
    703 -26 40483873;-128799 -23 40483855;-3748949 -25 40483851;-10076443 -26 40483849;-149559\
    7 -25 40483846;-1689105 -24 40483845;-571093 -24 40483842;-104799 -25 40483841;2769 -19 40\
    483840;35455 -25 40483311;-364559 -26 40483183;-830173 -26 40483180;-1081427 -26 40483179;\
    -3170629 -26 40483115;-9962529 -26 40483113;-1119467 -26 40483023;-1782689 -26 40483019;-2\
    280059 -26 40483017;-1586435 -26 40483014;-547315 -24 40482991;-137239 -25 40482987;-4168\
    1 -24 40482985;-783543 -25 40482982;-1739787 -26 40482981;-1425355 -26 40482895;-513411 -2\
    5 40482892;269793 -24 40482891;-320523 -24 40482889;-828753 -26 40482886;-4968335 -26 4048\
    2885;-154505 -24 40482883;-51245 -26 40482882;102359 -23 40482863;-3388081 -26 40482859;-4\
    14151 -25 40482857;-279917 -22 40482854;-2360267 -26 40482853;-3090055 -26 40482850;-13154\
    07 -25 40482849;388851 -26 40482287;-667747 -25 40482159;-7501095 -25 40482156;-649357 -2\
    2 40482155;-1195417 -26 40482095;-6134873 -26 40482091;-258029 -25 40482089;-40291 -21 404\
    81999;-16972127 -25 40481995;-4813969 -24 40481993;-17706375 -26 40481990;1213749 -26 4048\
    1967;-921589 -22 40481963;3635801 -26 40481961;-11819375 -25 40481958;-6563549 -25 4048195\
    7;-1301955 -26 40481871;-5910105 -26 40481868;-13756097 -25 40481867;-17985973 -26 4048186\
    5;-29503775 -26 40481862"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 1039).take 216) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.rows.drop 15).take 216 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 15 216 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 9714).take 506) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows).drop 498).take 506 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 498
    506 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 722
    (certificateNumeral% "213735062823076284824405777157409724885217061070197537591446382463776\
    9367579502176806853851606296645269674921512507421700855954498273583036676561708829299014\
    5551883238434541996619633669116764597223655387687740494389942172857309926030006271670975\
    389585539814065022233931458112169")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 1039).take 216)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 9714).take 506) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-285971 -20 40481861;-16315791 -26 40\
    481859;-935519 -22 40481858;-164179 -22 40481807;-19570283 -25 40481803;-12753155 -26 4048\
    1801;-6760181 -24 40481798;-2367629 -24 40481797;-6902901 -24 40481794;-6796497 -26 404817\
    92;-191641 -25 40481263;237155 -26 40481135;138765 -26 40481132;878591 -25 40481131;41336\
    3 -24 40481067;-1053403 -25 40481065;-1444785 -26 40480975;-317127 -23 40480971;-968627 -2\
    5 40480969;-848783 -24 40480966;-2468573 -26 40480943;1717091 -26 40480939;-1696375 -23 40\
    480937;-286797 -23 40480934;-1042739 -26 40480933;-916037 -25 40480847;-4480571 -25 404808\
    44;474849 -24 40480843;8200579 -26 40480841;663527 -24 40480838;1761783 -25 40480837;-1338\
    661 -26 40480835;-2063045 -26 40480834;174825 -26 40476143;-230123 -26 40476047;-90301 -1\
    9 40476044;-953205 -26 40476015;-2107689 -26 40476012;197983 -25 40476011;-16167941 -25 40\
    475951;-9950703 -25 40475948;-78277 -24 40475947;-4833629 -24 40475945;-1165389 -26 404758\
    55;-821719 -26 40475852;-636803 -26 40475851;-4163611 -26 40475849;-438901 -25 40475846;-2\
    36251 -24 40475823;-10422615 -25 40475820;-5301821 -26 40475819;-17765215 -25 40475817;-33\
    90037 -23 40475814;-18703475 -26 40475813;-9794069 -26 40475727;246577 -26 40475724;-18735\
    81 -26 40475723;-6078193 -25 40475721;381111 -25 40475718;-1670321 -24 40475717;-4852917 -\
    25 40475714;241879 -26 40475695;-107061 -24 40475692;-3445 -21 40475691;-14295735 -26 4047\
    5689;-786721 -23 40475686;651571 -26 40475685;-87571 -23 40475682;144791 -25 40475681;-857\
    9979 -25 40475663;-13216145 -26 40475660;-4711923 -26 40475659;-11657539 -25 40475657;-224\
    7187 -26 40475654;-9482567 -25 40475653;-13296287 -26 40475650;296451 -26 40475649;-324949\
    1 -25 40475648;-458075 -26 40475119;-936277 -26 40475023;-15458869 -26 40475020;-797781 -2\
    6 40474991;-1052323 -26 40474988;-386905 -26 40474987;-6876375 -26 40474924;-861811 -26 40\
    474923;-1552691 -22 40474921;-1470635 -25 40474831;-905053 -24 40474828;567065 -25 4047482\
    7;-2113831 -26 40474825;-1276081 -25 40474822;-279101 -26 40474799;-8720021 -26 40474796;2\
    11955 -22 40474795;-25864785 -26 40474793;255993 -24 40474790;-3351385 -24 40474789;17006\
    5 -25 40474703;52615 -23 40474700;194879 -25 40474699;-709769 -25 40474697;-3431681 -26 40\
    474694;-688555 -25 40474693;-558485 -26 40474690;-220993 -25 40474671;-4098937 -25 4047466\
    8;611309 -26 40474667;-4379665 -26 40474665;-1498129 -23 40474662;-1503807 -25 40474661;-2\
    89535 -23 40474658;-649987 -25 40474657;-513911 -25 40473999;2831277 -25 40473996;-1072916\
    9 -26 40473964;-1105383 -25 40473963;3221041 -26 40473775;-30173799 -26 40473772;-1424897\
    1 -26 40473771;-2896155 -26 40473769;-14468237 -26 40473765;-12906967 -26 40473679;-105311\
    95 -26 40473676;-15793117 -25 40473675;-18981607 -26 40473673;-17241611 -26 40473670;-1152\
    93 -19 40473669;-26297913 -26 40473666;-16490865 -26 40473612;-11586911 -25 40473611;-1686\
    1169 -25 40473605;-36640585 -26 40473602;-10574769 -26 40473600;154799 -24 40472975;-78640\
    3 -26 40472972;4186809 -26 40472940;595613 -23 40472939;2477 -20 40472751;265637 -23 40472\
    748;4896397 -26 40472747;-1106391 -25 40472745;823947 -26 40472741;-434497 -22 40472655;-4\
    429155 -26 40472652;831029 -24 40472651;-42225 -24 40472649;1152801 -26 40472646;1289993 -\
    25 40472645;1058673 -26 40472642;-1244363 -26 40472047;-522141 -24 40471919;-1703707 -25 4\
    0471916;-1994815 -24 40471915;-156839 -26 40471727;-7689395 -25 40471723;-10782405 -26 404\
    71721;-6630751 -26 40471717;-2068141 -26 40471599;-1920149 -26 40471595;-13353227 -26 4047\
    1593;-926719 -24 40471590;-90225 -23 40471589;-219119 -25 40471585;-62439 -22 40471567;-95\
    3907 -23 40471563;-263523 -23 40471557;-1089891 -25 40471553;-229641 -26 40471552;-129191 \
    -23 40471023;-460063 -25 40470895;-3015137 -26 40470892;-2088347 -24 40470891;-4103609 -2\
    6 40470703;-1978879 -24 40470699;-9227733 -26 40470697;-10957307 -25 40470693;-3083 -21 40\
    470575;-3954501 -24 40470571;-9152335 -26 40470569;-8595755 -26 40470566;-36989 -24 404705\
    65;-8540271 -26 40470561;-541579 -23 40435052;-424505 -25 40435051;-740611 -25 40434987;-3\
    45479 -24 40434985;-75801 -24 40434859;-203871 -25 40434857;-10172947 -26 40434853;-56792\
    3 -25 40434735;-1576113 -26 40434731;90527 -26 40434729;-637961 -24 40434725;-1955427 -24 \
    40434722;-4550323 -25 40434721;-27067 -20 40434699;-682331 -26 40434697;-1085545 -26 40434\
    693;-527717 -24 40434692;-171951 -26 40434689;-1652697 -24 40434688;-6452319 -25 40426895;\
    -5653661 -26 40426892;-853417 -23 40426860;-40011 -23 40426859;-369939 -25 40426796;-25604\
    9 -24 40426795;-54257 -22 40426793;-135397 -21 40426668;-553185 -24 40426667;-956365 -24 4\
    0426665;-8849235 -26 40426661;-2638027 -25 40426543;-3241271 -26 40426540;-368669 -25 4042\
    6539;134333 -24 40426537;-13524543 -26 40426533;-443513 -25 40426530;-4928595 -26 40426529\
    \x3b-2583373 -26 40426508;-1076263 -26 40426507;-19429 -24 40426505;-14817795 -26 40426501\
    \x3b-5709905 -26 40426500;-1953039 -25 40426497;2188297 -26 40426496;-67723 -24 40422895;-\
    611453 -24 40422767;-13048589 -25 40422764;-5361385 -25 40422763;-222327 -25 40422699;1305\
    9 -26 40422697;-101955 -26 40422575;-14721045 -26 40422571;-1531771 -25 40422569;-6136197 \
    -25 40422565;-165851 -24 40422447;-34607 -21 40422443;-31149 -21 40422441;-3326761 -25 404\
    22437;-2713637 -26 40422433;-211063 -23 40422415;-12725743 -26 40422411;-148377 -26 404224\
    09;-7266963 -25 40422405;-3241467 -25 40422404;-108247 -22 40422401;-3670009 -26 40422400;\
    -459045 -25 40418668;1174687 -26 40418667;-350745 -24 40418603;-278289 -26 40418601;-11085\
    21 -26 40418475;-3253551 -26 40418473;-1325679 -25 40418469;-111543 -23 40418351;-563879 -\
    26 40418347;-4934155 -26 40418345;-1706163 -26 40418341;-6766345 -26 40418338;-391813 -24 \
    40418337;-838879 -25 40418315;-851929 -26 40418313;-255257 -25 40418309;-22367 -21 4041830\
    5;-236143 -26 40418304;-506815 -23 40410511;205287 -23 40410508;-1027781 -24 40410476;1302\
    83 -25 40410475;-9728169 -25 40410412;-276939 -24 40410411;-822083 -25 40410409;-1391697 -\
    25 40410284;-2173691 -26 40410283;-2112365 -24 40410281;-151335 -24 40410277;-306485 -25 4\
    0410159;-670615 -24 40410156;-82069 -25 40410155;-6033979 -25 40410153;-853287 -24 4041014\
    9;-184117 -23 40410146;-1909295 -26 40410145;-15018401 -26 40410124;-493779 -24 40410123;-\
    932741 -23 40410121;-2457241 -24 40410117;-1241563 -24 40410113;98609 -25 40410112;-10488\
    3 -25 40406511;-1999941 -26 40406383;-15568863 -26 40406380;-59969 -20 40406379;-7179 -23 \
    40406319;-546099 -23 40406315;513077 -26 40406313;299279 -25 40406191;-587473 -23 40406187\
    \x3b-876055 -26 40406185;-988119 -23 40406181;-1306831 -26 40406063;-1220577 -24 40406059;\
    -397717 -25 40406057;4873027 -26 40406053;-6176725 -26 40406049;-1867121 -26 40406031;-632\
    5349 -25 40406027;-4302591 -26 40406025;-2630077 -26 40406021;-1325033 -25 40406017;-37124\
    5 -22 40406016;-1553533 -26 40369351;-1180739 -25 40369350;55517 -26 40369286;-195225 -24 \
    40369285;-3361273 -26 40369284;-164205 -26 40369163;33233 -25 40369158;-96977 -24 40369156\
    \x3b-428853 -24 40369153;-4399613 -26 40369152;-6842543 -26 40361228;66837 -26 40361224;-8\
    5755 -22 40361160;76869 -25 40361159;-22137 -19 40361158;74869 -22 40361096;-1350205 -25 4\
    0361094;-5829771 -26 40361093;-2972163 -26 40361092;-947521 -25 40360972;-21227 -25 403609\
    71;-728711 -25 40360968;-349071 -25 40360966;699455 -26 40360964;-2183551 -25 40360961;-87\
    0225 -25 40360960;-2045245 -26 40357359;330569 -25 40357103;-604371 -24 40357099;-1030122\
    5 -26 40357096;-2396427 -26 40357095;-6987 -25 40357063;-943207 -26 40357062;-1575405 -26 \
    40357007;-941437 -23 40356999;-2265737 -26 40356998;-9430479 -26 40356997;-3048995 -25 403\
    56996;-173099 -24 40356879;109125 -24 40356875;-1617913 -26 40356871;-607629 -26 40356870;\
    -1994893 -26 40356868;-1015189 -25 40356865;-4506627 -26 40356864;-1382141 -26 40355179;14\
    92219 -26 40355019;-4395383 -26 40355015;-289857 -23 40355014;-218723 -24 40354955;-457730\
    3 -26 40354950;-460877 -24 40354949;-438509 -25 40354948;-158201 -23 40354827;-814407 -24 \
    40354822;-1617635 -25 40354820;-2534883 -25 40354816;-377351 -22 33553480;-2752865 -26 335\
    53479;-276233 -25 33553475;18991 -26 33553474;82397 -23 33553410;-123939 -25 33553408;-122\
    2249353225265928438536537881 -102 33488108;-1025236696307800399553176985661918325 13856374\
    333745918986868891555570122752 33488107;-3323148007757814477789275615121220237 13856374333\
    745918986868891555570122752 33488104;-7673774437105272595578298305971132843 48576533260022\
    579878717058408018608128 33488103;-879617 -22 33487944;-1245247 -24 33487943;12759 -20 334\
    87939;92381 -23 33487938;19675 -26 33487879;53121 -22 33487874;-63837 -25 33487872;-180363\
    8981557237341656562951595717267 6928187166872959493434445777785061376 33486188;-2314212283\
    608898855706058124583605831 12144133315005644969679264602004652032 33486187;-1075247090368\
    3497837289699349281 -104 33485900;-867760101188832502866174689366150371 692818716687295949\
    3434445777785061376 33485899;-251133 -21 33485896;-2228123 -26 33485895;-19286744002694305\
    70908726353308371067 13856374333745918986868891555570122752 33485891;-50324965174833317493\
    57809328080633387 48576533260022579878717058408018608128 33485890;210435 -26 33485826;3005\
    1 -24 33485824;-5863473490782434123535553197757 -104 33484872;-710283506069864606179172393\
    070382417 13856374333745918986868891555570122752 33484871;-9902693508100600776507335997578\
    235 54985612435499678519320998236389376 33484867;-1784195533941896293774275387564506983 12\
    144133315005644969679264602004652032 33484866;-2915509 -26 16776556;-1623523 -26 16776555;\
    -21174009 -26 16776363;-1259157 -25 16776362;-3041945 -26 16776357;-3899173 -25 16776268;-\
    2052543 -26 16776267;-21781 -17 16776266;-155073 -21 16776264;-6265023 -26 16776263;-98795\
    13 -26 16776261;-150927 -21 16776259;-522875 -23 16776258;-107143 -22 16776235;47359 -25 1\
    6776229;-1218295 -24 16776226;-154123 -23 16776225;204047 -25 16776197;2018175 -26 1677619\
    4;-277929 -24 16776192;-2859565 -26 16775532;98849 -25 16775531;-355349 -20 16775339;-4217\
    3252559135565421658780215082671 659827349225996142231851978836672512 16775338;-38958374749\
    43956256662333166303879 27259558507307845049785105728405504 16775333;-8946513 -26 16775244\
    \x3b-156727 -22 16775243;-272060035584388567325711950119 -99 16775242;-4986595022121386577\
    058249004531 -104 16775240;-104376040642478754924112548544189783 5773489305727466244528704\
    81482088448 16775239;-421460452840703041879166269976563409 7697985740969954992704939753094\
    51264 16775237;-2512668605041178728900281986144221751 692818716687295949343444577778506137\
    6 16775235;-9674696051976714868037543290260193451 24288266630011289939358529204009304064 1\
    6775234;-132439 -23 16775211;-426339 -26 16775205;-1867729 -25 16775202;-146275 -24 167752\
    01;437224881249806531504411496165469867 3464093583436479746717222888892530688 16711020;-35\
    9643784802930864096436163555 -103 16711019;1859974247444636375746584688824959 511116722012\
    0220946834707324076032 16710987;-1217190160844201199660552537221920777 6939504751431797125\
    531008344002658304 16710986;35365903845900176637404097458237 14197686722556169296763075900\
    2112 16710892;350599618549171518571180590859668015 1539597148193990998540987950618902528 1\
    6710891;175329820474282262300349651354651091 1979482047677988426695555936510017536 1671089\
    0;-1941945919421480099239420158908293735 6928187166872959493434445777785061376 16710888;-4\
    683045235184742596450837041709855383 24288266630011289939358529204009304064 16710887;-2147\
    6909 -26 16710827;-2255943 -25 16710826;-821907 -22 16710823;-1356035 -26 16710821;-645671\
    3 -26 16710732;-117527 -23 16710731;-821907 -22 16710730;-435061 -21 16710728;-2738955 -2\
    4 16710727;-58837 -20 16710725;146767 -24 16710723;20203 -21 16710722;-1045305 -25 1671069\
    9;121105 -24 16710693;-533199 -23 16710690;-1569169 -26 16710689;-231407 -26 16710666;1245\
    9 -23 16710663;299427 -25 16710661;2590455 -26 16710658;-1467 -17 16710656;720816726388554\
    513173423902596210481 6928187166872959493434445777785061376 16709996;-486169 -26 16709995;\
    1525842351936408706205040397881983 5111167220120220946834707324076032 16709963;-9858776117\
    645180132894168164658971 30667003320721325681008243944456192 16709962;16008785343609143493\
    999196941413 141976867225561692967630759002112 16709868;3506923033616979789152881232315540\
    95 1539597148193990998540987950618902528 16709867;-4683734789501472449808422404620405535 1\
    3856374333745918986868891555570122752 16709866;-4736768194139152415680228865083727671 6928\
    187166872959493434445777785061376 16709864;-411320057600758519652504452820725927 599710287\
    160772591095272326024921088 16709863;-5761309 -24 16709803;-346743670772799512937062899152\
    84197 329913674612998071115925989418336256 16709802;-9680397216581804564204189450041 -104 \
    16709799;-2313796758916148568082008153587015 27259558507307845049785105728405504 16709797;\
    -475305 -22 16709708;-1395305 -26 16709707;-9680397216581804564204189450041 -104 16709706;\
    -1490267775000689246709914012691 -101 16709704;-338765865010431071352949046028875155 11546\
    97861145493248905740962964176896 16709703;-2332827624623958978700904214770838343 692818716\
    6872959493434445777785061376 16709701;-17846524655984768259922241983137435 109971224870999\
    357038641996472778752 16709699;-5528504437871841809608663972254349163 24288266630011289939\
    358529204009304064 16709698;-717917 -25 16709675;-36637 -26 16709669;-1563935 -25 16709666\
    \x3b-921285 -26 16709665;814705202155820387423503023332978347 3464093583436479746717222888\
    892530688 16708972;428770788874220216766411959325 -103 16708971;26777668202105494964003079\
    51930023 5111167220120220946834707324076032 16708779;-498393 -24 16708778;-202993693578038\
    567530613546625234769 4416048478183870898065187128001691648 16708773;770625206697206742308\
    2878315707 17747108403195211620953844875264 16708684;447125428737117304032637729160688083 \
    1539597148193990998540987950618902528 16708683;-473411 -21 16708682;-69997 -19 16708680;-4\
    690797 -26 16708679;221791010396439579309417221535480863 173204679171823987335861144444626\
    5344 16708677;-8880241 -26 16708675;-6586508235463513981297698227235825439 485765332600225\
    79878717058408018608128 16708674;-40647 -26 16708613;41997 -22 16708610;90153 -24 16708608\
    \x3b1470001819640208131271908179813015345 6928187166872959493434445777785061376 16707948;7\
    27475 -24 16707947;2343634924702321826858763660987047 5111167220120220946834707324076032 1\
    6707755"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 1255).take 358) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.rows).drop 231).take 358 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 231
    358 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 10220).take 273) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows).drop 492).take 273 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 492 273
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 631
    (certificateNumeral% "176935476810417569073418864483061866521144468655131716913035935854521\
    7168142040990478140498555157980456511648128797008302036893001337233432731099369604928431\
    21788924589630032212824661071189")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 1255).take 358)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 10220).take 273) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-27175481595424337165753799615485723 \
    659827349225996142231851978836672512 16707754;-1932511199021225381620867676720413939 12144\
    133315005644969679264602004652032 16707749;82603316471651379377457277361 27729856879992518\
    1577403826176 16707660;447218113549643764376745261532574163 153959714819399099854098795061\
    8902528 16707659;-5327436647231587486992798248137 -103 16707658;-6935547177884127396621063\
    096997 -104 16707656;-130013783725473561504723948940495589 1154697861145493248905740962964\
    176896 16707655;-1813939877757143380190875642033 -103 16707653;-14412380520839320884803941\
    03606415711 3464093583436479746717222888892530688 16707651;-321759677470165374156844575843\
    8505097 6072066657502822484839632301002326016 16707650;-4278735 -25 16252237;-3585303 -26 \
    16252234;3867771 -26 16252141;92149 -23 16252140;-439501 -24 16252139;-3535915 -25 1625213\
    8;-3965159 -26 16252136;-662465 -26 16252135;147597 -26 16252106;431389 -25 16252103;-8039\
    73 -25 16252102;-281323 -24 16252045;-2527415 -26 16252043;-18632063 -26 16252042;-593393\
    7 -24 16252039;-7239937 -26 16252037;-2147107 -24 16252036;-4262197 -25 16251978;-4318155 \
    -26 16251976;-972083 -25 16251975;-4889807 -24 16251972;-1934149 -25 16251971;-5072681 -2\
    5 16251970;-1601203 -26 16251914;-1647817 -25 16251911;-2213367 -25 16251909;-154581 -26 1\
    6251908;-231627 -21 16251906;-3138273 -26 16251904;-426514156473367010437486744547 -103 16\
    250285;912035572766813228723498657314936633 13856374333745918986868891555570122752 1625022\
    1;281903362703863022686967793970900651 3464093583436479746717222888892530688 16250220;-547\
    775158578357486149096051683 -102 16250219;-7662899 -25 16250189;1344179 -25 16250187;-4166\
    25 -24 16250186;1822307 -25 16250093;39659 -24 16250092;-2674339 -25 16250091;-5232353 -2\
    6 16250090;-2692699 -26 16250088;1428349 -25 16250087;241855 -26 16250061;923517 -26 16250\
    059;433723 -26 16250058;169847 -26 16250055;-1318187 -25 16250054;843991317124635752379323\
    434816085 7666750830180331420252060986114048 16250029;1480842983678592112213476417573503 2\
    555583610060110473417353662038016 16250027;-1580381 -26 16250026;-1837791 -25 16250023;-19\
    901148922360002594330512011339885601 48576533260022579878717058408018608128 16250021;27474\
    3270836503731333166563829336623 1539597148193990998540987950618902528 16249997;47177533868\
    32898396887034095259 -104 16249995;-10100195 -25 16249994;-13436201 -25 16249991;-58130217\
    951552182360168731633711727 6928187166872959493434445777785061376 16249989;-11204110695599\
    566028085696668827361195 48576533260022579878717058408018608128 16249988;13420019265782239\
    253178902556733 141976867225561692967630759002112 16249933;3228214836216478430574985915193\
    3 141976867225561692967630759002112 16249932;259162013237609315589158587752106543 76979857\
    4096995499270493975309451264 16249931;-9672561 -26 16249930;-2733161 -25 16249928;-356793 \
    -23 16249927;47291739774935070715252111759641043 989741023838994213347777968255008768 1624\
    9925;-2255088349310568904544801403459592807 3464093583436479746717222888892530688 16249924\
    \x3b-1385329698152169418930917505651696231 6928187166872959493434445777785061376 16249923;\
    -4460557182762936136506270202881913495 12144133315005644969679264602004652032 16249922;-94\
    6427 -26 16249866;-993041 -25 16249863;-822253 -24 16249861;-214719 -23 16249860;-1284155 \
    -24 16249858;-1194621 -26 16249856;-846041 -23 16249165;-2652319 -26 16249162;2465201 -26 \
    16249069;-144639 -24 16249068;-1795337 -25 16249067;210369005691216981734062931727518263 4\
    618791444581972995622963851856707584 16249066;529988860607451184936321589684936497 6928187\
    166872959493434445777785061376 16249064;-7227957 -26 16249063;527981 -26 16249034;115293 -\
    25 16249031;-257107 -24 16249030;274835955649030191677274096201222703 15395971481939909985\
    40987950618902528 16248973;1952450743648465090686334021427 -104 16248971;34279347386229424\
    8067006998401621 7666750830180331420252060986114048 16248970;11467110881703644426719321266\
    30527 2555583610060110473417353662038016 16248967;905188417487231693395119342801978769 692\
    8187166872959493434445777785061376 16248965;-15084173918165544335128926878906765663 242882\
    66630011289939358529204009304064 16248964;-5937099236508793890225997960091 141976867225561\
    692967630759002112 16248906;12925029859873751162344958635109 14197686722556169296763075900\
    2112 16248904;259254698050135775933266120123992623 769798574096995499270493975309451264 16\
    248903;-2493230174141092358233626119525859337 6928187166872959493434445777785061376 162489\
    00;-1368531940917972571757089242993910375 6928187166872959493434445777785061376 16248899;-\
    4085289691710490274817676007996404375 12144133315005644969679264602004652032 16248898;-427\
    73 -26 16243853;4460219 -26 16243850;-510175 -22 16243848;-329201 -25 16243845;-1948499 -2\
    6 16243844;133983 -22 16243786;4986963 -26 16243784;181949 -26 16243783;-3064683 -26 16243\
    780;1934765 -26 16243778;1430823 -26 16243717;9631 -23 16243716;562999 -25 16243714;-12763\
    69 -25 16243712;-7745559 -25 16186701;-30165701 -26 16186698;-2136565 -22 16186605;-145617\
    7 -24 16186604;-1468463 -25 16186603;-4644871 -24 16186602;-13450115 -26 16186600;-735967\
    3 -26 16186599;-12965 -26 16186509;-592891 -25 16186507;-18934963 -26 16186506;-6085387 -2\
    4 16186503;-966019 -24 16186501;-377693 -23 16186500;-7182761 -26 16186442;-1488261 -25 16\
    186440;35061 -23 16186439;-3725105 -25 16186436;-594825 -25 16186435;-600839 -23 16186434;\
    -1977525 -26 16186378;-2024139 -25 16186375;-1909573 -25 16186373;1014525 -26 16186372;-77\
    4611 -23 16186370;-1036707 -24 16186368;-2187350729400935390443626435555 -103 16184749;274\
    7581177513038206838388813137090361 13856374333745918986868891555570122752 16184685;2570491\
    15791515283062499370281529003 3464093583436479746717222888892530688 16184684;-265259243730\
    294194625277465571 -102 16184683;-4361419 -23 16184653;-40546193 -26 16184651;-22507085 -2\
    6 16184650;-3148581 -24 16184557;-1005209 -25 16184556;-253189 -23 16184555;-19079841 -26 \
    16184554;-969323 -23 16184552;-181159 -24 16184551;2070680176273505433359908329473681 7666\
    750830180331420252060986114048 16184493;2298635556444505232867199680678567 255558361006011\
    0473417353662038016 16184491;-234027 -25 16184490;-2333949 -26 16184487;-67039796336312655\
    1772864065972106453 48576533260022579878717058408018608128 16184485;3712690810244495167946\
    23702130356691 1539597148193990998540987950618902528 16184461;1059078328530475920097645852\
    397 -101 16184459;-10251645 -25 16184458;-13739101 -25 16184455;56244459085640541631463865\
    5944632149 13856374333745918986868891555570122752 16184453;-197269313791868936299819255708\
    2654823 12144133315005644969679264602004652032 16184452;4963016494457325250054728953019 17\
    747108403195211620953844875264 16184397;7320782631505143381626098527419 177471084031952116\
    20953844875264 16184396;355687823425555101050615726053126611 76979857409699549927049397530\
    9451264 16184395;-520683 -22 16184394;-4124689 -26 16184392;-314845 -25 16184391;108223675\
    840949392083614744238275615 866023395859119936679305722223132672 16184389;-1409459 -22 161\
    84388;-55439 -20 16184387;-5772982661275977483212272847239751455 2428826663001128993935852\
    9204009304064 16184386;-1322749 -26 16184330;-1369363 -25 16184327;-167589 -22 16184325;-2\
    74323 -25 16184324;-980361 -24 16184322;-275397 -23 16184320;-9700117 -25 16183629;-856474\
    5 -26 16183626;-18955477 -26 16183533;1907145 -25 16183532;455707 -25 16183531;66117763295\
    8329902231886457384634935 4618791444581972995622963851856707584 16183530;93690951998028185\
    9901298831520898865 6928187166872959493434445777785061376 16183528;-46627 -23 16183527;371\
    361765836975977138731234502242771 1539597148193990998540987950618902528 16183437;18883951 \
    -26 16183435;1569482333011163929047591893059217 7666750830180331420252060986114048 1618343\
    4;1964503660936277563325655389735591 2555583610060110473417353662038016 16183431;179204735\
    7995482946668584838382987093 13856374333745918986868891555570122752 16183429;-129486995972\
    1749842805852204165186827 5397392584446953319857450934224289792 16183428;39740260651108532\
    923892443569 277298568799925181577403826176 16183370;76580356542480691229695093169 2772985\
    68799925181577403826176 16183368;355780508238081561394723258425012691 76979857409699549927\
    0493975309451264 16183367;-128321733665467862022869139326059489 86602339585911993667930572\
    2223132672 16183364;-6064035 -26 16183363;-6954629911376801133511450249251235615 242882666\
    30011289939358529204009304064 16183362;935839 -25 16178509;-21726929 -25 16178506;-1344247\
    5 -26 16178445;442879 -22 16178444;-2830395 -25 16178442;687463 -25 16178440;-10650541 -2\
    5 16178413;-1082959 -24 16178412;-60995 -19 16178411;-129239 -20 16178410;-8112483 -25 161\
    78408;-3585847 -25 16178407;-239777 -23 16178317;2118531 -25 16178316;206995 -24 16178315;\
    1640403 -25 16178314;-3186829 -24 16178312;1903775 -25 16178311;1069187 -26 16178309;-9383\
    07 -25 16178308;206995 -24 16178250;2381903 -25 16178248;-367193 -24 16178247;547969 -25 1\
    6178244;905743 -25 16178242;745781 -25 16178186;66391 -24 16178184;1186737 -26 16178183;18\
    4473 -24 16178181;162325 -24 16178180;433067 -26 16178178;-493305 -23 16178176;6600525 -2\
    6 16176525;-3553227 -24 16176524;-308177 -25 16176492;-2928859 -25 16176491;-4950907 -24 1\
    6176301;-1018719 -24 16176300;-27662235 -26 16176299;-1875443 -26 16176298;-31902347 -26 1\
    6176293;4505117 -24 16176269;8148241 -26 16176268;2653581 -25 16176267;3057649 -26 1617626\
    6;-1146129 -24 16176264;-2272723 -25 16176261;4562685 -26 16176260;2653581 -25 16176205;14\
    4817 -25 16176204;-2941595 -24 16176203;-60971 -23 16176202;3584393 -26 16176200;-1650721 \
    -26 16176199;-6450509 -26 16176197;-3218203 -26 16176196;-2151189 -25 16176194;798631 -26 \
    16176133;104727 -23 16176132;246903 -25 16176130;-696851 -25 16176128;2733601 -24 16175245\
    \x3b111693 -22 16175242;-2973277 -25 16175240;748535 -23 16175237;454477 -26 16175236;9341\
    35 -22 16175178;-6071519 -26 16175176;-989755 -24 16175175;10050575 -26 16175172;-2865123 \
    -26 16175170;-617847 -24 15727848;-1602891 -26 15727847;-19282989 -26 15727783;-1200863 -2\
    5 15727781;-2054635 -24 15727688;-3745409 -26 15727687;-7037173 -26 15727685;-4082955 -26 \
    15727683;-5046775 -26 15727682;-524481 -26 15727623;285045 -25 15727621;-1131513 -24 15727\
    618;-436189 -25 15727616;309191193640797180363314409719684961 1539597148193990998540987950\
    618902528 15725932;929064036467073600193946053661 -103 15725931;-603861 -24 15725800;10916\
    5 -25 15725799;4715745658907846850343219907865179 15333501660360662840504121972228096 1572\
    5739;-5212829 -24 15725735;-608744241419115755153048576326533301 2698696292223476659928725\
    467112144896 15725733;20444276014337887971220263448637 141976867225561692967630759002112 1\
    5725644;2135651885642092367029738137911 -104 15725643;-9366707 -26 15725640;-2100249 -25 1\
    5725639;-7006554788895150087575138192913961 866023395859119936679305722223132672 15725637;\
    -2037503353178950825103613051746640487 6928187166872959493434445777785061376 15725635;-594\
    798130342750102491859365111274415 3469752375715898562765504172001329152 15725634;130295 -2\
    6 15725575;49033 -26 15725573;-1694165 -25 15725570;-112247 -25 15725568;24639035734243093\
    36119633953771281951 13856374333745918986868891555570122752 15724776;6220563 -26 15724775;\
    3713349972383163841718587035036251 15333501660360662840504121972228096 15724711;-947450428\
    9695196368057354169761859 46000504981081988521512365916684288 15724709;1087157512046854827\
    815362931813 141976867225561692967630759002112 15724616;2136872900719903142496191375671 -1\
    04 15724615;110791655056422561378841173638187479 866023395859119936679305722223132672 1572\
    4613;-1998544829333066900854807661964157543 6928187166872959493434445777785061376 15724611\
    \x3b-542527915475705896906623036870892463 3469752375715898562765504172001329152 15724610;-\
    502303 -26 15711529;-1885101 -25 15711465;-758039 -25 15711464;18331 -21 15711463;-301543 \
    -20 15711401;24341 -20 15711399;-455139 -26 15711397;2000877 -26 15711305;345899 -24 15711\
    304;-1790259 -25 15711303;-2360363 -26 15711301;-2449593 -26 15711299;1763453 -26 15711298\
    \x3b103023 -24 15711241;-16901 -26 15711239;-426733 -26 15711237;340303 -25 15711234;-1425\
    309 -25 15711232;-24938019 -26 15709613;-14229511 -25 15709549;-3755599 -24 15709548;-3290\
    239 -25 15709547;-404721 -26 15709481;-2042613 -26 15709417;-149781 -25 15709416;463313 -2\
    6 15709415;-11108979 -24 15709357;-9843823 -24 15709355;-8754805 -25 15709353;1334667 -26 \
    15709351;-30614381 -26 15709349;-21832917 -25 15709261;-11390643 -25 15709260;-5968911 -2\
    5 15709259;102683 -23 15709257;8481 -23 15709256;-1353297 -24 15709255;-648511 -21 1570925\
    3;-9479591 -25 15709251;-2852011 -25 15709250;349109 -25 15709193;-88729 -23 15709191;-332\
    475 -26 15709189;741345 -26 15709186;-567775 -24 15709184;-1193789 -22 15708457;-29071267 \
    -26 15708393;-9382809 -26 15708392;-3587883 -26 15708391;-6043129 -23 15708329;-69471 -18 \
    15708327;-9412425 -25 15708325;-50026987 -26 15708233;-821393 -22 15708232;-4044741 -25 15\
    708231;-1697269 -24 15708229;-11903433 -26 15708227;-2109367 -25 15708226;-745367 -25 1566\
    2312;-1015541 -25 15662311;-19585889 -26 15662247;-1435873 -26 15662245;-6876907 -26 15662\
    152;-1316541 -25 15662151;-7151 -17 15662149;-1404307 -26 15662147;-1188725 -25 15662146;-\
    900803 -26 15662087;59987 -22 15662085;-30613 -19 15662082;-1208563 -26 15662080;432571197\
    198916653679290844053462881 1539597148193990998540987950618902528 15660396;140743235651112\
    3520737655778333 -103 15660395;-717395 -25 15660264;-209861 -26 15660263;71691233772055862\
    12304389697180371 15333501660360662840504121972228096 15660203;-2644277 -23 15660199;-2246\
    038606326743491569052715715392123 24288266630011289939358529204009304064 15660197;58410485\
    88026781339809899064507 17747108403195211620953844875264 15660108;11273703 -26 15660107;-4\
    012537 -25 15660104;-3088171 -26 15660103;566600150137187379633773908125432227 13856374333\
    745918986868891555570122752 15660101;-154145 -20 15660099;-1726347373516202215028587851011\
    255425 16192177753340859959572352802672869376 15660098;-246027 -26 15660039;438735 -26 156\
    60037;-1390371 -25 15660034;-560679 -26 15660032;3574323605447384595963421862775283231 138\
    56374333745918986868891555570122752 15659240;9386139 -26 15659239;616672769068090320367975\
    6824351443 15333501660360662840504121972228096 15659175;-105972173858026845209370132135169\
    1047 12144133315005644969679264602004652032 15659173;53459512113131284326316976561 2772985\
    68799925181577403826176 15659080;11277743 -26 15659079;17543370039237805419398049309900292\
    19 13856374333745918986868891555570122752 15659077;-6083281 -25 15659075;-2126480448205234\
    380189606916483640449 16192177753340859959572352802672869376 15659074;11115 -24 15645993;-\
    3995565 -26 15645929;-1591255 -26 15645928;-74523 -26 15645927;-8754805 -25 15645865;37841\
    1 -26 15645863;-357557 -26 15645861;222215 -23 15645769;8481 -23 15645768;-1353297 -24 156\
    45767;-316387 -25 15645765;-1233077 -26 15645763;820087 -25 15645762;253175 -25 15645705;2\
    1919 -25 15645703;-140607 -26 15645701;-12325 -26 15645698;-567775 -24 15645696;-408027 -2\
    1 15644077;-133449 -19 15644013;-10491417 -26 15644012;-998213 -24 15644011;71021 -25 1564\
    3945;-283497 -23 15643881;-374739 -26 15643880;-98901 -25 15643879;-6043129 -23 15643821;-\
    45736445 -26 15643819;-3930117 -24 15643817;77627 -25 15643815;-6169851 -24 15643813;-1103\
    7559 -25 15643725;-821393 -22 15643724;-4044741 -25 15643723;598307 -26 15643721;-311975 -\
    24 15643720;-3622929 -25 15643719;-1227313 -22 15643717;-12103079 -26 15643715;-1417353 -2\
    5 15643714;198119 -24 15643657;-649093 -26 15643655;-46349 -26 15643653;24207 -25 15643650\
    \x3b-845791 -25 15643648;-7219469 -26 15642921;-17693717 -26 15642857;-2425915 -25 1564285\
    6;-1000257 -26 15642855;-13063537 -24 15642793;-24145729 -26 15642791;-12987455 -26 156427\
    89;-28436271 -26 15642697;-1751645 -25 15642696;-2120571 -25 15642695;-7401321 -26 1564269\
    3;-3131923 -25 15642691;-1226139 -26 15642690;-2033351 -26 8387948;-443067 -25 8387947;217\
    9311 -26 8387723;-319641 -22 8387722;-2780685 -25 8387721;-5492751 -26 8387717;-4621141 -2\
    6 8387716;245285 -26 8387660;697265 -24 8387659;-63109 -19 8387657;67205 -22 8387656;-4271\
    451 -26 8387655;-5013031 -26 8387652;-3602775 -26 8387651;1395919 -26 8387650;47037 -22 83\
    87627;-3214419 -26 8387620;182297 -23 8387618;-1294905 -25 8387617;1264929 -26 8387588;102\
    9411 -25 8387586;-230985 -23 8387584;-16823 -21 8386924;-537659 -25 8386923;1101185 -25 83\
    86699;-954230931449842610167159063071 -102 8386698;-49672138040991179549611270514881145 32\
    9913674612998071115925989418336256 8386697;-3992745899074703681712247043743148069 13856374\
    333745918986868891555570122752 8386693;-9502629168591158006354491404642315139 485765332600\
    22579878717058408018608128 8386692;369 -15 8386636;2582065 -26 8386635;-391452133501969330\
    3972739105291 -103 8386633;-97597609220322863304102853007 -104 8386632;-214926651323953226\
    410874597015039401 1539597148193990998540987950618902528 8386631;-209529005142057225648393\
    1948475047171 3464093583436479746717222888892530688 8386628;-48247740550705547256473135824\
    6181707 4618791444581972995622963851856707584 8386627;-14501540721994778783633620216292980\
    139 48576533260022579878717058408018608128 8386626;131883 -26 8386603"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 1613).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.rows).drop 77).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 77 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 1613).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice023



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-142285 -24 8386596;338053 -23 838659\
    4;-756463 -25 8386593;-2137215066291301360729301483697004129 69281871668729594934344457777\
    85061376 8322412;-1411456315958825948046207673059 -103 8322411;-20155896609516029440831461\
    60534307 15333501660360662840504121972228096 8322347;-208173573971259339661470473261174447\
    3 13856374333745918986868891555570122752 8322346;-3935710514625652496988653083070869039 24\
    288266630011289939358529204009304064 8322345;13857508838814311089379403044505 141976867225\
    561692967630759002112 8322284;330892395489211497584728104218719897 69281871668729594934344\
    45777785061376 8322283;-270123372152431157213014661082105785 17320467917182398733586114444\
    46265344 8322281;-354106701629958611000887239463578089 46187914445819729956229638518567075\
    84 8322280;-6688077 -26 8322279;2188747 -25 8322187;-764197 -22 8322186;-4774257 -25 83221\
    85;-377351 -21 8322183;-2043919 -26 8322181;-3761655 -26 8322180;1061837 -26 8322124;31955\
    69 -26 8322123;-377351 -21 8322121;9495 -22 8322120;-1742169 -24 8322119;1323987 -25 83221\
    16;-2274115 -26 8322115;4345703 -26 8322114;358409 -26 8322091;-3292553 -26 8322084;24537 \
    -24 8322082;-1277255 -25 8322081;-326787 -25 8322057;140319 -26 8322055;1837209 -26 832205\
    2;1315551 -25 8322050;-371817 -24 8322048;-1423118050504717672244890969639782559 692818716\
    6872959493434445777785061376 8321388;350761733380549825443715269277 -104 8321387;-84170240\
    796376343267949603609073 3833375415090165710126030493057024 8321323;-402791490599907094103\
    0256388715462039 13856374333745918986868891555570122752 8321322;-1559377569335740059980487\
    694179363631 4048044438335214989893088200668217344 8321321;3347551169477747700356802151144\
    3 141976867225561692967630759002112 8321260;289492809390963924775626121704219697 346409358\
    3436479746717222888892530688 8321259;-393550942030879780757819612842581293 577348930572746\
    624452870481482088448 8321257;-843237398969689816783486927534436665 6928187166872959493434\
    445777785061376 8321256;-1683242983566264705111034092483348553 346975237571589856276550417\
    2001329152 8321255;4400553 -26 8321163;-8608323529480111291118679550801 -104 8321162;-1921\
    1904909103879178841267532591717 82478418653249517778981497354584064 8321161;-1222249353225\
    265928438536537881 -101 8321159;-817173279852039782214224032567559345 46187914445819729956\
    22963851856707584 8321157;-4083924785662152185507487905990990083 4857653326002257987871705\
    8408018608128 8321156;196533 -23 8321100;1494287 -25 8321099;-1222249353225265928438536537\
    881 -101 8321097;-1169671296322016136389612752247 -104 8321096;-16243445295096392751520716\
    4916450083 769798574096995499270493975309451264 8321095;-870711714370167635338908532072448\
    753 3464093583436479746717222888892530688 8321092;-343970934006209391086103315752056783 13\
    856374333745918986868891555570122752 8321091;-7569780920330646129536652752282854187 485765\
    33260022579878717058408018608128 8321090;-65575 -24 8321067;-323637 -25 8321060;336049 -2\
    4 8321058;-738813 -25 8321057;-4609275857366274477905372332281 -104 8320364;-1225106596610\
    056385739771011811 -103 8320363;-2129514721266003779936543792295605 7666750830180331420252\
    060986114048 8320139;-111139 -20 8320138;-498393 -23 8320137;-1050325608076305845235011389\
    969612243 13856374333745918986868891555570122752 8320133;-29200395152208624959811717035149\
    67599 24288266630011289939358529204009304064 8320132;13463053100399468265733296603845 1419\
    76867225561692967630759002112 8320076;172509984695252233090538046947 -103 8320075;-251133 \
    -20 8320073;-28855 -21 8320072;-2697225 -26 8320071;-230976003459732919271122408036815593\
    9 13856374333745918986868891555570122752 8320068;-345522527948609422912916050687994345 461\
    8791444581972995622963851856707584 8320067;-6463939 -26 8320066;-40647 -25 8320004;712599 \
    -26 8320002;90153 -24 8320000;-4914417 -25 8319340;780638527642582451503491891869 -104 831\
    9339;-2580120744765909988861739838493195 15333501660360662840504121972228096 8319115;-4791\
    399803680740850450043298517 -104 8319114;-27175481595424337165753799615485723 329913674612\
    998071115925989418336256 8319113;-2167379983704920721264557844282740351 138563743337459189\
    86868891555570122752 8319109;-990385050006421814170797568021140559 40480444383352149898930\
    88200668217344 8319108;33081055956362634179921915070783 141976867225561692967630759002112 \
    8319052;365947214556941210551453197798595381 6928187166872959493434445777785061376 8319051\
    \x3b-5863473490782434123535553197757 -103 8319049;-134009210887711659135688737405 -101 831\
    9048;-109942254577974628619539732817860765 1539597148193990998540987950618902528 8319047;-\
    6277496503487543999650756692770902859 13856374333745918986868891555570122752 8319044;-1521\
    57415379558405664505989515 -101 8319043;-1329042283814868709828708947122629513 34697523757\
    15898562765504172001329152 8319042;2075775 -26 8125836;-3477941 -25 8125804;-690771 -24 81\
    25803;1367765 -26 8125740;384587 -23 8125739;-7718737 -26 8125738;-1312439 -24 8125737;585\
    1803 -26 8125676;-69923 -26 8125675;-906601 -23 8125673;-1625855 -25 8125671;-885853 -26 8\
    125644;517295 -25 8125643;-273017 -26 8125641;1637087 -25 8125639;309 -26 8125638;224149 -\
    25 8125580;942801 -26 8125579;-3253463 -26 8125578;-1401 -20 8125577;119097 -23 8125575;-4\
    440223 -25 8125573;-978991 -22 8125572;646381 -24 8125548;-137991 -26 8125547;-1165741 -2\
    2 8125545;-2561739 -26 8125543;-14140343 -26 8125540;675787 -25 8125539;-94699 -26 8125516\
    \x3b998307 -25 8125515;-5044203 -26 8125513;108377 -26 8125511;-8232297 -26 8125508;-12155\
    281 -26 8125507;-1296165 -24 8125506;1251367 -26 8125484;321061 -26 8125483;-3721875 -25 8\
    125476;513781 -26 8125475;1967617 -26 8125474;-2459093 -25 8125473;-383683 -23 8125449;-79\
    0673 -25 8125447;-1629793 -24 8125444;-148329 -24 8125443;-634721 -24 8125442;-1288797 -2\
    5 8125440;2185281 -25 8124812;-753239 -24 8124780;-2045843 -26 8124779;2287 -26 8124716;22\
    67201 -26 8124715;-282157361903903511178894041460485787 1539597148193990998540987950618902\
    528 8124714;-838896056294710256309826360291 -102 8124713;8050497 -26 8124652;327595 -25 81\
    24651;-590816383257853941647426055281404103 13856374333745918986868891555570122752 8124649\
    \x3b-1409105941949837473855700341731 -103 8124647;-760209 -26 8124620;2140199 -26 8124619;\
    26237 -24 8124617;4141147 -26 8124615;380843 -24 8124614;471357 -26 8124556;241465 -24 812\
    4555;1582627018244621627712006252187 -104 8124554;183305665524941528351144560721775151 769\
    798574096995499270493975309451264 8124553;4277216889156413778079285765787 -104 8124551;-23\
    71604446014686739882351007278555751 6928187166872959493434445777785061376 8124549;-4614159\
    916816594694017938775866580907 24288266630011289939358529204009304064 8124548;2378529 -26 \
    8124524;93109 -24 8124523;275294421475569357079661027938901 383337541509016571012603049305\
    7024 8124521;1101711719912547848680368146322047 5111167220120220946834707324076032 8124519\
    \x3b104124095894138961662996081479058833 3464093583436479746717222888892530688 8124516;-13\
    407959244878260452309885399986470789 48576533260022579878717058408018608128 8124515;25983 \
    -22 8124492;1789619 -26 8124491;10336263782046846921524664250429 1419768672255616929676307\
    59002112 8124489;167724407926047112607136584644545071 153959714819399099854098795061890252\
    8 8124487;-957943285824853548380760869640331879 3464093583436479746717222888892530688 8124\
    484;-88173992990672473268001276854007341 1979482047677988426695555936510017536 8124483;-32\
    71103245438061971449579345197413015 24288266630011289939358529204009304064 8124482;315329 \
    -25 8124460;-2341 -19 8124459;-269149 -23 8124452;1759829 -26 8124451;3213665 -26 8124450;\
    -1382209 -25 8124449;-475308112357388373284362684515 -104 8123788;-20357036370321115064294\
    80503425687137 3464093583436479746717222888892530688 8123756;-8703364345117669227596713090\
    27 -103 8123755;2846497 -26 8123692;1301715 -25 8123691;-2237695 -26 8123690;-827815 -26 8\
    123689;1423207 -24 8123628;13691 -25 8123627;-7231299 -26 8123625;-564901 -26 8123623;2156\
    1 -24 8123596;612917 -24 8123595;-1993337 -26 8123593;3400903 -26 8123591;131115 -25 81235\
    90;261679751501071471098224679329 -103 8123532;-168615844332975083101524590392099 15333501\
    660360662840504121972228096 8123531;-2200815 -25 8123530;-499921 -25 8123529;-195391 -26 8\
    123527;-1455648167816921057224029551586382553 6928187166872959493434445777785061376 812352\
    5;-2386889104010362475543649956074663471 12144133315005644969679264602004652032 8123524;19\
    97883296305863358828111256783520769 13856374333745918986868891555570122752 8123500;1436060\
    445004193200392441843371 -103 8123499;-10894255 -25 8123497;-2065033 -25 8123495;-33290138\
    8098339255707463205659068345 1732046791718239873358611444446265344 8123492;-5914873 -26 81\
    23491;9850041848299596452775074928281 141976867225561692967630759002112 8123468;2704210269\
    31485123250620074748868249 6928187166872959493434445777785061376 8123467;-3096185 -25 8123\
    465;-43339 -23 8123463;-239369923324779607153996820164888505 17320467917182398733586114444\
    46265344 8123460;-347422826270930109490366672443554467 23093957222909864978114819259283537\
    92 8123459;-8076853 -26 8123458;-219989 -23 8123401;-463285 -25 8123399;-265233 -22 812339\
    6;-2156487 -26 8123395;-700581 -25 8123394;-316971 -25 8123392;2900325 -24 8122764;-142676\
    1475572972397134326465719208095 3464093583436479746717222888892530688 8122732;176412899835\
    0208939884452692637 -104 8122731;1481019 -26 8122668;1793935 -26 8122667;-1738080525584661\
    581058813666035933117 13856374333745918986868891555570122752 8122666;-2544533 -24 8122665;\
    3945761 -25 8122604;752495 -26 8122603;-415703940816340105560233894870349257 4618791444581\
    972995622963851856707584 8122601;-4095 -15 8122599;13243 -22 8122572;3557277 -26 8122571;-\
    403843 -24 8122569;1066969 -24 8122567;1785293 -26 8122566;6915228273452392117706211537478\
    21 5111167220120220946834707324076032 8122508;377573213358280621977455788926479 3833375415\
    090165710126030493057024 8122507;-1182675624939811678488693821645 -104 8122506;18339835033\
    7467988695252093093661231 769798574096995499270493975309451264 8122505;1511914245971980471\
    878585691955 -104 8122503;-10324815016774736307427768009128263 360843081607966640283044050\
    92630528 8122501;-85917212091709016570148142741973165 31543203415599077843322765200012083\
    2 8122500;277118860321255118084573281684773307 1539597148193990998540987950618902528 81224\
    76;1418673181643638239988671581219 -102 8122475;-225903421786772147232655408475563 3833375\
    415090165710126030493057024 8122473;767579824404320179138823855379071 51111672201202209468\
    34707324076032 8122471;12663144014771648120532750225576481 5498561243549967851932099823638\
    9376 8122468;-19530540981804232201521982472179553911 4857653326002257987871705840801860812\
    8 8122467;29468044704262762366963693395219 141976867225561692967630759002112 8122444;25925\
    7125112100737608572106969293873 3464093583436479746717222888892530688 8122443;-90208547202\
    44186221880236266395 141976867225561692967630759002112 8122441;167817092738573572951244117\
    016431151 1539597148193990998540987950618902528 8122439;-980633402741334978293124050574078\
    425 3464093583436479746717222888892530688 8122436;1194966605532739827713841053989749881 13\
    856374333745918986868891555570122752 8122435;-5030661056450822791542141341355225751 242882\
    66630011289939358529204009304064 8122434;-830447 -24 8121708;-961525 -26 8121707;71911 -2\
    2 8121484;701259 -26 8121483;175817 -23 8121482;474295 -24 8121481;-5646745 -26 8121477;15\
    0559 -24 8121476;-159457 -24 8121452;2224597 -25 8121451;5579411 -26 8121449;197335 -25 81\
    21447;-1275755 -26 8121444;-2242477 -25 8121443;-181773 -26 8121388;272299 -25 8121387;381\
    41 -24 8121380;1779993 -25 8121379;-229893 -24 8121377;1694043 -26 8121348;-70549 -26 8121\
    347;-118099 -23 8121344;-592223 -24 8120684;2428871 -26 8120683;341081 -26 8120460;-66421\
    9 -26 8120459;186609 -23 8120458;1107815 -25 8120457;-2772477 -24 8120453;524491 -26 81204\
    52;87285 -26 8120428;415493 -22 8120427;-558517 -26 8120425;4340699 -24 8120423;3333415 -2\
    6 8120420;-4507121 -24 8120419;230959 -24 8120364;335121 -25 8120363;530529 -26 8120356;44\
    26959 -26 8120355;603491 -26 8120353;605725 -25 8117644;-3362717 -26 8117612;-1217811 -25 \
    8117611;864485 -25 8117388;2490291 -26 8117387;-1136121 -24 8117381;-2463439 -26 8117380;1\
    248247 -24 8117324;-235329 -26 8117323;-1698213 -25 8117316;-1821259 -26 8117314;109855 -2\
    5 8117292;297561 -25 8117291;285237 -24 8117284;1079441 -25 8117282;805507 -26 8117281;369\
    5421 -26 8116620;-2409821 -26 8116588;-1529197 -26 8116587;90873 -24 8116364;420199 -24 81\
    16363;-7518337 -26 8116357;-28975 -23 8116356;3595841 -25 8116300;61223 -23 8116299;-38516\
    7 -23 8116292;-42047 -22 8116290;172677 -25 8116268;1700731 -26 8116267;1518913 -26 811626\
    0;3025855 -26 8116258;1164285 -25 8116257;-11291113 -26 8060300;803049 -25 8060268;-332026\
    1 -25 8060267;15764725 -26 8060204;-5578227 -26 8060203;-40379671 -26 8060202;-10406583 -2\
    6 8060201;935473 -24 8060140;1556963 -25 8060139;-905903 -25 8060137;-12396987 -26 8060135\
    \x3b2646481 -26 8060044;392623 -23 8060043;-955915 -25 8060042;1067495 -25 8060041;229440\
    9 -26 8060039;-1021109 -25 8060037;-807911 -22 8060036;2992033 -26 8060012;678561 -26 8060\
    011;-2407207 -23 8060009;-2864639 -26 8060007;-650473 -23 8060004;2519373 -25 8060003;7218\
    53 -26 8059980;2403123 -26 8059979;-1851285 -25 8059977;38147 -21 8059975;-172541 -24 8059\
    972;-1107523 -23 8059971;-862861 -25 8059970;26787 -21 8059948;-36561 -25 8059947;-380000\
    9 -25 8059940;-846447 -26 8059939;607389 -26 8059938;-2423793 -25 8059937;-955527 -24 8059\
    913;-489417 -24 8059911;-1325999 -24 8059908;287895 -25 8059907;-60353 -21 8059906;-358614\
    9 -26 8059904;-2099171 -25 8059276;37303 -20 8059244;49603 -24 8059243;684197 -22 8059180;\
    107475 -23 8059179;-549260744756504071442918481393856155 153959714819399099854098795061890\
    2528 8059178;-591172950977292266519728100323 -102 8059177;1484427 -25 8059116;5072679 -26 \
    8059115;3556811679195146221743989893697804089 13856374333745918986868891555570122752 80591\
    13;-1560688012536582463898115249123 -103 8059111;667385 -24 8059020;3164043 -26 8059019;66\
    7187532456941323950767372013 -101 8059018;279831475712887313812601699022795219 76979857409\
    6995499270493975309451264 8059017;1004011266320915342746677311213 -101 8059015;-11620569 -\
    26 8059013;-1084926764461860050057106588675717223 6072066657502822484839632301002326016 80\
    59012;1392519 -25 8058988;297247 -24 8058987;1501983280624439038060245922596497 3833375415\
    090165710126030493057024 8058985;1919504292678460969334091409427111 5111167220120220946834\
    707324076032 8058983;415476990763860150227830684938905429 69281871668729594934344457777850\
    61376 8058980;637452612510428875355281624768535105 6939504751431797125531008344002658304 8\
    058979;154035 -23 8058956;68629 -21 8058955;4577547058990401208597949164731 17747108403195\
    211620953844875264 8058953;264250218113992898068593722945565139 15395971481939909985409879\
    50618902528 8058951;-497255 -24 8058948;-81527907628752534381004466353685473 1732046791718\
    239873358611444446265344 8058947;-4754698213171842615859682303872313119 485765332600225798\
    78717058408018608128 8058946;236475 -26 8058924;-693831 -26 8058923;-577365 -24 8058916;39\
    9601 -26 8058915;1853437 -26 8058914;-1346909 -25 8058913;-500112139084498910261075905955\
    5 -104 8058252;-4054854165125995687809543913721 -103 8058220;-1224341044334785421814888325\
    859 -103 8058219;6687075 -26 8058156;-8762667 -26 8058155;-27871175 -26 8058154;-4497317 -\
    26 8058153;-1609431 -26 8058092;682875 -26 8058091;399453 -26 8058089;-10017027 -26 805808\
    7;-615926665770261517163141902970485 5111167220120220946834707324076032 8057996;-120602781\
    2956689849445733007224501 7666750830180331420252060986114048 8057995;-3059997 -26 8057994;\
    306203 -24 8057993;573121 -25 8057991;-430374091954879084199704729550536147 69281871668729\
    59493434445777785061376 8057989;-1186943369933610685438022725348666927 1214413331500564496\
    9679264602004652032 8057988;1571806487855890080828513165563832743 138563743337459189868688\
    91555570122752 8057964;1407885035117418712989148526181 -103 8057963;-11197155 -25 8057961;\
    -2216483 -25 8057959;-2548612788348656015342640624162323747 138563743337459189868688915555\
    70122752 8057956;-4953347 -26 8057955;9455586109884753629128968487621 14197686722556169296\
    7630759002112 8057932;83994400687525958690960737763 -103 8057931;-4850737 -26 8057929;7656\
    15 -26 8057927;-2088276667073099105660555435455560995 138563743337459189868688915555701227\
    52 8057924;-316891038104919424292047832599509667 2309395722290986497811481925928353792 805\
    7923;-7343561 -26 8057922;-628139 -24 8057865;-325723 -24 8057863;-378569 -23 8057860;-987\
    381 -26 8057859;-396787 -25 8057858;-1642497 -26 8057856;89039 -22 8057228;-18197549 -26 8\
    057196;2906287960567706470872662327965 -104 8057195;934751 -25 8057132;-72645 -21 8057131;\
    -2691009904734572895871000661955354557 13856374333745918986868891555570122752 8057130;-541\
    2219 -26 8057129;-2382469 -26 8057068;660407 -24 8057067;111754906961092635538750055528756\
    2807 4618791444581972995622963851856707584 8057065;-9696495 -26 8057063;-739085 -26 805697\
    2;-733146928147282127880118268350987 15333501660360662840504121972228096 8056971;265959 -2\
    1 8056970;279924160525413774156709231394681299 769798574096995499270493975309451264 805696\
    9;8713169 -25 8056967"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-491135869101557487807546719052447187 692818716687295949343444577778\
    5061376 8056965;-821994437178271108873769425786811647 404804443833521498989308820066821734\
    4 8056964;2067992934441322784761561443943271737 13856374333745918986868891555570122752 805\
    6940;9294767 -25 8056939;1000785437362097533747929486182033 383337541509016571012603049305\
    7024 8056937;1585372397170233299792547118484135 5111167220120220946834707324076032 8056935\
    \x3b1874982646725572034134750450647503239 13856374333745918986868891555570122752 8056932;-\
    3633363454497558341869541127773396779 48576533260022579878717058408018608128 8056931;29073\
    588965847919543317586954559 141976867225561692967630759002112 8056908;30547584599921483621\
    7345168328743733 6928187166872959493434445777785061376 8056907;337173007219378447761302593\
    77 277298568799925181577403826176 8056905;264342902926519358412701255317451219 15395971481\
    93990998540987950618902528 8056903;-2232032738411602520824037409775435043 1385637433374591\
    8986868891555570122752 8056900;23671191207547617058052509978572221 49487051191949710667388\
    8984127504384 8056899;-10246763840341952976189221725147997983 4857653326002257987871705840\
    8018608128 8056898;-5460087 -25 8056204;-623091 -24 8056172;-7864235 -26 8056171;7207171 -\
    25 8056108;-5238901 -25 8056107;-42989255 -26 8056106;-3151865 -25 8056105;1851077 -26 805\
    6044;-935289 -25 8056043;-201227 -21 8056041;-15743677 -26 8056039;338655 -25 8055948;2179\
    991 -26 8055947;374331 -24 8055946;980845 -25 8055945;2678127 -25 8055943;994869 -26 80559\
    41;157307 -23 8055940;-540523 -26 8055916;4290219 -26 8055915;2199999 -25 8055913;1289241 \
    -25 8055911;361455 -26 8055908;-440223 -23 8055907;1235305 -26 8055852;1516695 -26 8055851"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 2125).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.rows).drop 77).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 77 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 2125).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-391939 -24 8055844;3686715 -26 80558\
    43;-657651 -26 8055841;877391 -25 8055817;23709 -26 8055815;125139 -23 8055812;215577 -26 \
    8055811;-655033 -25 8055808;-1365897 -25 8055180;-937051 -24 8055148;823927 -25 8055147;95\
    96769 -26 8055084;-4039775 -26 8055083;-27205293 -26 8055082;-1884853 -26 8055081;1078039 \
    -26 8055020;88175 -26 8055019;15624899 -26 8055017;-13404391 -26 8055015;-132185 -26 80549\
    24;814513 -26 8054923;6312371 -25 8054922;517475 -22 8054921;21032199 -26 8054919;-25223 -\
    26 8054917;4296585 -26 8054916;92295 -25 8054892;6488913 -26 8054891;-3459835 -25 8054889;\
    7704119 -24 8054887;2630791 -26 8054884;-11325501 -26 8054883;1170457 -25 8054828;1642339 \
    -26 8054827;-1189791 -26 8054820;569211 -23 8054819;216353 -24 8054817;-981775 -25 8054124\
    \x3b-9294937 -25 8054123;-6831121 -25 8053900;1334173 -24 8053899;22697 -24 8053898;32255 \
    -25 8053897;-29320187 -26 8053893;-4160185 -26 8053892;-4301629 -26 8053868;-1750123 -25 8\
    053867;4176841 -26 8053865;545953 -24 8053863;-163269 -22 8053860;-3771839 -24 8053859;106\
    1851 -26 8053764;309835 -26 8053763;-182637 -25 8053760;-2086143 -25 8053100;-4279801 -26 \
    8053099;-7224215 -26 8052876;519119 -26 8052875;5565935 -25 8052874;3031985 -25 8052873;-4\
    556577 -25 8052869;1687283 -25 8052868;-585719 -24 8052844;-1068321 -24 8052843;7335523 -2\
    5 8052841;840855 -22 8052839;17112025 -26 8052836;-7008257 -26 8052835;-1257645 -24 805210\
    8;2258637 -25 8052076;-3683569 -25 8052075;6433065 -25 8052012;-2404667 -26 8052011;-13111\
    433 -25 8052010;-3865557 -26 8052009;3648517 -25 8051948;1670549 -25 8051947;-662953 -24 8\
    051945;-1172403 -24 8051943;1603851 -25 8051852;2017025 -26 8051851;440307 -25 8051845;-42\
    0985 -24 8051844;4834013 -26 8051788;-17253 -23 8051787;-3486805 -26 8051780;-955671 -26 8\
    051778;1191807 -26 8051756;251525 -23 8051755;-144843 -24 8051748;2285611 -26 8051746;2668\
    57 -24 8051745;2367673 -25 8051084;1630717 -25 8051052;567405 -26 8051051;8048557 -26 8050\
    988;252085 -22 8050987;-6287875 -25 8050986;-386037 -26 8050985;1630999 -24 8050924;529985\
    1 -26 8050923;1757679 -25 8050921;1007319 -26 8050919;115139 -22 8050828;603765 -25 805082\
    7;-2093239 -26 8050821;547699 -26 8050820;7032707 -26 8050764;587089 -26 8050763;-3171715 \
    -26 8050756;48209 -24 8050754;1317451 -26 8050732;3117809 -26 8050731;-201407 -26 8050724;\
    394073 -23 8050722;2590491 -26 8050721;-8196827 -26 8050060;5087017 -26 8050028;-3743709 -\
    26 8050027;59195 -20 8049804;-5589107 -26 8049803;-6885157 -25 8049797;-1598733 -26 804979\
    6;1945711 -26 8049740;910047 -26 8049739;-552441 -26 8049732;-4130873 -26 8049730;-114359 \
    -23 8049036;2878281 -26 8049004;3284409 -26 8049003;-1029093 -26 8048780;106115 -23 804877\
    9;-61599 -25 8048773;1880787 -26 8048772;1172673 -26 8048716;44825 -20 8048715;5614729 -2\
    6 8048708;783029 -25 8048706;-200672390460200706506217676200445 38333754150901657101260304\
    93057024 7994667;-5264246727446898562123424723143 -104 7994666;-11649471265044409789910260\
    32376609277 12144133315005644969679264602004652032 7994665;1028443552193190305694144606513\
    177119 13856374333745918986868891555570122752 7994569;-16187933708466264591630034285117392\
    79 48576533260022579878717058408018608128 7994566;-477975 -26 7994444;896539 -25 7994443;-\
    197053 -24 7994441;-2792401 -26 7994436;-2992609 -25 7994435;-592921 -26 7994434;204959 -2\
    4 7994377;511511 -25 7994372;-4229331 -26 7994370;-291047 -23 7994368;-2987982760120600353\
    665011547510544811 6928187166872959493434445777785061376 7992684;-313949436373587661355974\
    90111473539 337337036527934582491090683389018112 7992683;-17475427822853502393239847763013\
    5 1916687707545082855063015246528512 7992619;-1630693357096113625045701360469 -103 7992618\
    \x3b-80842948021549318259262128871634517 3469752375715898562765504172001329152 7992617;174\
    0842823173531444710989398137855567 13856374333745918986868891555570122752 7992523;74418072\
    3390579554059502967880196639 13856374333745918986868891555570122752 7992521;-1952264565218\
    5325657076080568285263 2313168250477265708510336114667552768 7992518;148322328101074598232\
    9455876513 -103 7992459;8113 -24 7992458;1586083 -26 7992457;-1136311146188447746937539596\
    120167129 13856374333745918986868891555570122752 7992453;-42389284733376428137584153122614\
    831 24288266630011289939358529204009304064 7992452;1149812802824570726349275549355 -103 79\
    92396;1876940559190410610159895197843817473 13856374333745918986868891555570122752 7992395\
    \x3b-765153 -26 7992393;-70377030730341896204958749781379001 17320467917182398733586114444\
    46265344 7992388;-99928714518433275369705026168854815 153959714819399099854098795061890252\
    8 7992387;-112137 -23 7992386;199127 -26 7992329;1134535 -25 7992324;-396013 -24 7992322;-\
    312873 -24 7992320;-148836165996869341358579279059825 3833375415090165710126030493057024 7\
    991595;-1898421621914033986159450216451049631 6928187166872959493434445777785061376 799159\
    4;491569378015152824951992201434282425 3469752375715898562765504172001329152 7991593;14565\
    79994370920693076347759504875087 13856374333745918986868891555570122752 7991497;3022044530\
    37683655091101434144437189 12144133315005644969679264602004652032 7991494;1275549360553827\
    002967088434211 -102 7991372;263680778419538146010327052913695163 153959714819399099854098\
    7950618902528 7991371;1307180766218115165431161677128557 511116722012022094683470732407603\
    2 7991369;208525653550215319027412843222546503 1732046791718239873358611444446265344 79913\
    64;329457479920349487394477430971853041 4618791444581972995622963851856707584 7991363;6076\
    24375026488031921045951737188817 24288266630011289939358529204009304064 7991362;-1741173 -\
    26 7929130;445353 -25 7929129;338577 -26 7928908;2199587 -26 7928907;1409971 -26 7928905;-\
    151891 -24 7928900;-1972905 -25 7928899;-1103993 -26 7928898;425653 -26 7928841;-168603 -2\
    5 7928836;-4307465 -26 7928834;-573269 -24 7928832;-4254145435373739855431210189049 -104 7\
    927148;-249895128578048557598879549539 -104 7927147;-123079 -25 7927082;350761 -25 7927081\
    \x3b-268726897385563502601379589749 5111167220120220946834707324076032 7926923;212251 -24 \
    7926922;124537 -22 7926921;-395913339525587075830304756304395731 1385637433374591898686889\
    1555570122752 7926917;477244736070568630587647491602600401 2428826663001128993935852920400\
    9304064 7926916;1121637392937796238945982232165 -103 7926860;14508637507404373321602971066\
    24129447 13856374333745918986868891555570122752 7926859;716515 -25 7926857;-13913703849725\
    32247588880171603344675 13856374333745918986868891555570122752 7926852;-807614952879612762\
    08267331662813471 1539597148193990998540987950618902528 7926851;-2066907 -25 7926850;-1219\
    1 -22 7926793;454421 -25 7926788;-831093 -25 7926786;-19003 -20 7926784;-4326903 -25 79260\
    58;4931579 -25 7926057;8347653 -25 7925836;1947050197325870036093345385003568441 138563743\
    33745918986868891555570122752 7925835;1836103 -24 7925833;38873453736280014022310783402454\
    2941 13856374333745918986868891555570122752 7925828;1480186275610862339332495141862182873 \
    13856374333745918986868891555570122752 7925827;140783393258138730574069881982374353 242882\
    66630011289939358529204009304064 7925826;-3731 -16 7339372;-1236895 -25 7339371;-1097375 -\
    25 7339305;-4820671 -26 7339241;-160825 -23 7339240;-5333335 -26 7339239;-157583 -24 73392\
    09;-636007 -24 7339207;-2992511 -26 7339206;-1216131 -26 7339179;-26624053 -26 7339177;-49\
    00869 -24 7339175;1438733 -26 7339174;-15584433 -26 7339173;-662885 -26 7339147;-5840927 -\
    25 7339145;-6532659 -26 7339143;-3952911 -26 7339142;-24790261 -26 7339141;-15408093 -26 7\
    339140;-179217 -25 7339084;1097993 -25 7339083;-8695143 -26 7339081;-4738349 -26 7339080;-\
    459937 -22 7339079;-2341375 -26 7339078;-14315769 -26 7339077;-6795639 -26 7339076;-799329\
    3 -26 7339075;-17765491 -26 7339074;73131 -26 7339051;-264411 -25 7339049;-1022447 -25 733\
    9047;-124843 -22 7339046;-3695433 -26 7339045;-3807765 -26 7339044;-980985 -25 7339042;-90\
    37973 -26 7339041;46247 -23 7339019;-765261 -25 7339017;-2080907 -26 7339015;-47291 -25 73\
    39014;1223905 -26 7339013;-2559697 -24 7339012;-6846403 -26 7339010;-62583 -21 7339009;-86\
    24783 -26 7339008;-415257 -25 7338348;-2456817 -25 7338347;-1352315 -25 7338283;-220812430\
    6222283370867190010851 -103 7338281;-1266855 -25 7338219;-10590266759754845990127106439527\
    1947 1979482047677988426695555936510017536 7338217;248757071071470981367983256191852385 15\
    39597148193990998540987950618902528 7338216;-58097941954722516990597403619 -102 7338215;-6\
    09569 -26 7338187;-12454549 -26 7338185;-1835685 -23 7338183;-1325259 -24 7338182;56625 -2\
    4 7338155;-605939706919806886431409688507 -103 7338153;3428495483019881250575431216474715 \
    7666750830180331420252060986114048 7338151;1287961 -26 7338150;-11494134770100784810059159\
    558884531401 24288266630011289939358529204009304064 7338149;-332509 -25 7338123;-193885215\
    7190437782913103173321 -104 7338121;1668998421195533905441595319963 -104 7338119;-1929625 \
    -26 7338118;-243532610300795880146025631162250257 4618791444581972995622963851856707584 73\
    38117;-14926636271557331881519361625888177679 48576533260022579878717058408018608128 73381\
    16;165605 -24 7338060;478587 -26 7338059;-13991013652432410825462093795267 141976867225561\
    692967630759002112 7338057;17360520530602495639566025142333 141976867225561692967630759002\
    112 7338056;486341590772795113134533110071 -103 7338055;-2739777 -26 7338054;1926288554253\
    9410292732152361716183 433011697929559968339652861111566336 7338053;-185295994784561548619\
    9836091132404327 3464093583436479746717222888892530688 7338052;-93338476426019620614506277\
    2474896999 6928187166872959493434445777785061376 7338051;-46178640363361292792832568910362\
    1039 1734876187857949281382752086000664576 7338050;-586713 -25 7338027;-2914015 -25 733802\
    5;-425129 -23 7338023;-2127759 -26 7338022;336227 -23 7338021;-1648269 -24 7338020;-404147\
    5 -24 7338018;-1356033 -25 7338017;-1534405709484677195057363253254217313 3464093583436479\
    746717222888892530688 7337324;-2382604711858279235353946284771 -102 7337323;-2987503 -26 7\
    337259;-3527891 -26 7337257;-2676875 -26 7337195;-7129781 -26 7337193;-19229 -20 7337192;-\
    36157 -24 7337191;-3811405 -26 7337163;-1323331 -25 7337161;-174267 -25 7337159;-652121 -2\
    4 7337158;-3928021798495914852622548829270819 15333501660360662840504121972228096 7337131;\
    -24179669 -26 7337129;-23690773 -26 7337127;-316619 -26 7337126;-6105959 -24 7337125;-5515\
    424352512887456021838730949411 15333501660360662840504121972228096 7337099;-1852467 -24 73\
    37097;-799825 -23 7337095;-2506797 -26 7337094;-874028595795424450235482645066699431 15395\
    97148193990998540987950618902528 7337093;-3558998225455524221998621998289825327 2428826663\
    0011289939358529204009304064 7337092;-3802954339731845540336781814119 70988433612780846483\
    815379501056 7337036;-48589162972800947127204693197166529 65982734922599614223185197883667\
    2512 7337035;-3639057 -24 7337033;-1471629 -24 7337032;-3293401 -25 7337031;-655311 -23 73\
    37030;-3645717335005182593758371215916007589 13856374333745918986868891555570122752 733702\
    9;-520445148787671164382976111325464505 1732046791718239873358611444446265344 7337028;-155\
    9279735149199924288860954791650449 6928187166872959493434445777785061376 7337027;-4837895 \
    -24 7337026;-183991 -22 7336971;-2368127 -26 7336969;-1395267 -26 7336967;-93747 -23 73369\
    66;460465 -26 7336965;-3089325 -26 7336964;-8959421 -26 7336962;-466001 -26 7336960;-97465\
    1102731907244458262464518457503 3464093583436479746717222888892530688 7336300;-16108780226\
    47918267795707608419 -103 7336299;-2654557 -24 7336235;-613687 -23 7336233;-6028539 -25 73\
    36171;1656745265555726074709371673695280671 13856374333745918986868891555570122752 7336169\
    \x3b1919996470300373545161653572020788767 13856374333745918986868891555570122752 7336168;-\
    3365249 -26 7336167;1446351 -26 7336139;748205 -24 7336137;-9098601 -25 7336135;-1202783 -\
    26 7336134;-513953164688598987505225934723569 3833375415090165710126030493057024 7336107;-\
    1228764084306883365347228766139 -103 7336105;1722249082195875331787539728902747 7666750830\
    180331420252060986114048 7336103;-4775587 -24 7336102;-13829028542126432352920990148521944\
    55 1734876187857949281382752086000664576 7336101;-429847849967456280940630598113777 383337\
    5415090165710126030493057024 7336075;241419264347969315484935383351 -104 7336073;-36603376\
    60168684191690459173069 -104 7336071;-10727349 -26 7336070;-440893040047858302971732272807\
    94405 329913674612998071115925989418336256 7336069;-1092139751435551636654866159639333071 \
    16192177753340859959572352802672869376 7336068;15815048516231320373851836652819 7098843361\
    2780846483815379501056 7336012;-735942370119035999485570923411680177 138563743337459189868\
    68891555570122752 7336011;-45609257592246704376208151499675 141976867225561692967630759002\
    112 7336009;-1996597971688537503838875374491 141976867225561692967630759002112 7336008;139\
    734246924271078170696345911 -103 7336007;-11509757 -26 7336006;973231919218059235999121896\
    979249723 13856374333745918986868891555570122752 7336005;-20877265891266643642136709848062\
    65305 3464093583436479746717222888892530688 7336004;-524139565769159665072616081319621223 \
    2309395722290986497811481925928353792 7336003;-949305205356190790557518272231644079 173487\
    6187857949281382752086000664576 7336002;-1228015 -26 7331212;-334523 -23 7331180;-1275895 \
    -24 7331179;-2378541 -26 7331116;-1045639 -25 7331113;-5358401 -26 7331084;-2833599 -25 73\
    31081;-2414215 -25 7331080;-2665529 -26 7331049;-1465089 -26 7331048;-545039 -25 7331047;-\
    1517211 -25 7331020;-719723 -24 7331017;-12175 -22 7331016;-651757 -25 7331015;-3442697 -2\
    6 7331014;-1848665 -24 7330988;238871 -26 7330987;-4962099 -25 7330985;-22873137 -26 73309\
    84;2576499 -26 7330983;319291 -25 7330982;-7159497 -25 7330981;-1965585 -26 7330956;115859\
    3 -26 7330955;-9647225 -26 7330953;591907 -26 7330952;-41189 -25 7330951;-1644707 -25 7330\
    950;-20556461 -26 7330949;-7076727 -26 7330948;1518377 -24 7330892;-436139 -25 7330891;129\
    8225 -25 7330889;3120069 -26 7330888;-1505379 -26 7330887;-806633 -25 7330886;-149149 -22 \
    7330885;-1074483 -23 7330884;-7331519 -26 7330882;-5859263 -26 7330860;-783081 -26 7330859\
    \x3b-1385825 -24 7330857;-2915643 -25 7330856;-1316785 -26 7330855;-2262221 -26 7330854;-4\
    330013 -26 7330853;-325205 -22 7330852;868835 -25 7330850;-7841063 -26 7330849;-3757871 -2\
    6 7330828;-68335 -25 7330827;-504349 -25 7330825;-201747 -25 7330824;-388397 -25 7330823;-\
    1581687 -26 7330822;-1788665 -26 7330821;-504723 -25 7330820;178595 -24 7330818;-7450405 -\
    26 7330817;-2192909 -24 7330816;1097391 -24 7330188;-96299 -23 7330156;-632525 -23 7330155\
    \x3b-4003547 -24 7330092;-681657 -24 7330091;-2430463 -23 7330089;-1804431 -25 7330060;-19\
    636955 -26 7330057;-38062949 -26 7330056;-1549819 -26 7330027;-15899327 -25 7330025;-88706\
    03 -25 7330024;-7259139 -25 7330023;-13691849 -26 7329996;187161 -25 7329995;-10563081 -2\
    6 7329993;-14173989 -26 7329992;-2638455 -25 7329991;-1449325 -23 7329990;-8276027 -26 732\
    9964;658641 -24 7329963;-33669571 -26 7329961;-45899501 -26 7329960;-13602501 -25 7329959;\
    -3789991 -25 7329958;-29025927 -25 7329957;2307231 -26 7329932;1581045 -25 7329931;196577\
    1 -26 7329929;-31729209 -26 7329928;-9226177 -25 7329927;-9621051 -25 7329926;-6782907 -2\
    4 7329925;-3411445 -24 7329924;654431 -22 7329868;-27969 -25 7329867;-20980763 -26 7329865\
    \x3b-7695469 -24 7329864;-6444719 -24 7329863;-1396631 -26 7329862;-1108473 -23 7329861;-4\
    245223 -23 7329860;-6869037 -25 7329858;-6983341 -26 7329836;2092521 -26 7329835;-2164915\
    7 -26 7329833;-6060829 -25 7329832;-1028943 -25 7329831;-206675 -21 7329830;-3305781 -25 7\
    329829;-1808411 -24 7329828;-2114473 -24 7329826;97205 -26 7329825;-6719227 -24 7329164;14\
    12235 -23 7329132;-15984639 -26 7329131;-46637 -20 7329068;-1486127 -26 7329067;-3350545 -\
    25 7329065;-478561 -24 7329036;-1928369 -26 7329033;-1565027 -26 7329032;-1489053 -26 7329\
    003"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 2637).take 429) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.rows.drop 77).take 429 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 77 429 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 10493).take 254) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows.drop 253).take 254 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 253 254
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 683
    (certificateNumeral% "292030953728348540150695091425914946067252366412355800236759897015455\
    5355148805923227189923232110316362255983841426750230150520210056536028508383854782939614\
    1497925008380810986815649486029135002013843177473259789018516622592917522901567755161634\
    110698227119620675488025261673429205461228207604506173275897856")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 2637).take 429)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 10493).take 254) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1802257 -26 7329001;65625 -24 732900\
    0;-193263 -26 7328999;-1738671 -26 7328972;-1550357 -26 7328971;-1161437 -25 7328969;-1383\
    405 -23 7328968;58899 -23 7328967;226429 -23 7328966;8475251 -25 7328940;-7837587 -26 7328\
    939;-3888229 -25 7328937;-8259649 -25 7328936;407013 -24 7328935;205177 -25 7328934;-35227\
    9 -21 7328933;-3265531 -25 7328908;-7513047 -26 7328907;-12152597 -26 7328905;-5358621 -2\
    6 7328904;-323163 -24 7328903;-325919 -22 7328902;-43280369 -25 7328901;-13255013 -26 7328\
    900;4100963 -25 7328844;3373839 -25 7328843;-2187951 -26 7328841;121291 -22 7328840;-83660\
    3 -25 7328839;-1854113 -25 7328838;-839969 -26 7328837;-1896475 -24 7328836;-10951305 -25 \
    7328834;-359773 -22 7328780;-234073 -26 7328779;-1202439 -24 7328777;-322563 -26 7328776;-\
    1888085 -26 7328775;-71249 -21 7328774;-3751023 -25 7328773;-2985123 -26 7328772;-66797 -2\
    2 7328770;-6950437 -26 7328768;-5445303 -25 7328140;860051 -23 7328108;-1639661 -26 732810\
    7;-1334509 -25 7328044;-7058495 -26 7328043;-7887205 -26 7328041;-1015419 -25 7328012;-153\
    9509 -22 7328009;-758925 -21 7328008;-2505413 -25 7327979;-2917599 -24 7327977;-18353451 -\
    26 7327976;-13140521 -26 7327975;95239 -25 7327948;2458957 -26 7327947;-1056063 -24 732794\
    5;-15431267 -24 7327944;-10590181 -26 7327943;-199951 -21 7327942;16459551 -26 7327916;-46\
    0311 -24 7327915;15264607 -26 7327913;-5919139 -25 7327912;-7036355 -26 7327911;696653 -2\
    3 7327910;-10623753 -24 7327909;3381631 -26 7327884;3698113 -25 7327883;5404377 -25 732788\
    1;-34699843 -26 7327880;-4216511 -26 7327879;-8253293 -26 7327878;-37594323 -26 7327877;-2\
    99157 -22 7327876;3327925 -25 7327820;11014113 -26 7327819;-13091935 -26 7327817;-3714302\
    9 -26 7327816;-21076197 -26 7327815;-8669985 -26 7327814;2409657 -26 7327813;-11947759 -2\
    6 7327812;-27021801 -26 7327810;-3161756081985222186539513147591 -103 7327084;-80625833875\
    6241464684546259207700473 3036033328751411242419816150501163008 7327083;-877165 -26 732701\
    9;-1782045 -25 7327017;-3097353 -26 7326955;-3298737 -26 7326953;-3493455 -26 7326952;-344\
    5201 -26 7326951;-230825 -23 7326923;-698661 -25 7326921;312463 -25 7326919;-976357 -26 73\
    26918;-405423240617677306405242015438985 3833375415090165710126030493057024 7326891;182296\
    5 -26 7326889;-33895 -25 7326887;-287399 -25 7326886;-212572701987436285756095355335101240\
    5 24288266630011289939358529204009304064 7326885;-204810575275044347055252752685565 191668\
    7707545082855063015246528512 7326859;-1761783 -26 7326857;383525 -26 7326855;-513255 -26 7\
    326854;-6142305266268658721891791532231 -103 7326853;-201625478673911207892270655476236134\
    1 12144133315005644969679264602004652032 7326852;291000516232263057319433166286130311 6928\
    187166872959493434445777785061376 7326763;-3770213 -26 7326761;-67141 -20 7326759;-141129 \
    -25 7326758;11915007669185792524603293399 -98 7326757;18093385144970857930560133910012447 \
    13856374333745918986868891555570122752 7326756;-54150085567681949808030157976696095 276003\
    029886491931129074195500105728 7326753;-131011 -23 7326731;524949 -25 7326729;638827 -26 7\
    326727;-1281553 -26 7326726;1747199 -26 7326725;-193941 -24 7326724;-1451579 -25 7326721;-\
    328837 -26 7326720;-805368313641671041706664786773 -102 7326060;-3770418630764892933386853\
    10147707583 4048044438335214989893088200668217344 7326059;-12454455 -26 7325995;-6314063 -\
    25 7325993;-81133 -21 7325931;-8734399 -26 7325929;-14398791 -25 7325928;-115745 -21 73259\
    27;-6645597 -26 7325899;-1980935 -25 7325897;-820871 -23 7325895;-5167007 -26 7325894;-399\
    488622374070952703401969965565 3833375415090165710126030493057024 7325867;-752603 -26 7325\
    865;-2845295 -26 7325863;-2064521 -25 7325862;-699851747743609933352218362846273521 809608\
    8876670429979786176401336434688 7325861;-40552222093081804518150360652471 1916687707545082\
    855063015246528512 7325835;-152501 -25 7325833;-9937779 -26 7325831;-4231957 -26 7325830;-\
    3885504022757695980136738191901 -103 7325829;-76967522736930377131020355895461787 33733703\
    6527934582491090683389018112 7325828;254741770207098833581618458621807751 6928187166872959\
    493434445777785061376 7325739;-5887887 -25 7325737;-4640943 -25 7325735;-1329767 -26 73257\
    34;-13205250552033131883182939463728461 866023395859119936679305722223132672 7325733;88398\
    5519379358138354379507911319119 13856374333745918986868891555570122752 7325732;-8536311303\
    16777329937860990192748037 24288266630011289939358529204009304064 7325729;-188337 -25 7325\
    035;-21335 -20 7324971;-1173325 -26 7324969;-554307 -25 7324907;-898685 -26 7324905;193164\
    3 -26 7324904;-32357 -21 7324903;-933041 -26 7324875;802979 -26 7324873;3027401 -25 732487\
    1;2981955 -26 7324870;-2273757 -25 7324843;82701 -22 7324841;3013495 -26 7324839;-446029 -\
    26 7324838;2218853 -26 7324837;-1597345 -24 7324811;-5767287 -26 7324809;-3841927 -26 7324\
    807;-844489 -25 7324806;-2591271 -25 7324805;-1592085 -26 7324804;-1842309 -25 7324683;637\
    413 -26 7324681;-352787 -26 7324679;-309965 -26 7324678;10925 -23 7324677;-290561 -26 7324\
    676;1191683 -26 7324672;-216491 -25 7324011;-1063611 -25 7323947;-10996047 -26 7323945;-15\
    86381 -26 7323883;-11223039 -26 7323881;-8172515 -25 7323880;2381661 -26 7323879;634935 -2\
    6 7323851;-7422139 -26 7323849;-17397489 -25 7323847;-3479531 -26 7323846;-213185 -23 7323\
    819;413307 -22 7323817;13450151 -26 7323815;8169213 -26 7323814;-19194021 -26 7323813;4733\
    51 -25 7323787;-8807935 -26 7323785;-3754873 -24 7323783;-351717 -23 7323782;2428509 -25 7\
    323781;-10375221 -25 7323780;-120361 -24 7322987;-182435 -23 7322795;-1093927 -22 7322793;\
    -2933629 -26 7322789;-25249 -26 7322699;-771475 -24 7322697;161601 -24 7322696;-826723 -2\
    5 7322695;-5729169 -26 7322693;-1731233 -26 7322691;752671 -26 7322690;313323 -25 7322667;\
    -2440015 -26 7322665;342381 -25 7322663;36063 -23 7322662;-661515 -26 7322661;-839369 -25 \
    7322658;354415 -25 7322657;-64441 -23 7322635;-1721507 -25 7322629;177625 -26 7322626;-493\
    975 -26 7322625;-1638459 -25 7322624;-76923 -24 7321963;313381 -25 7321771;-12017909 -24 7\
    321769;-20846571 -25 7321765;-1489967 -26 7321675;-14368887 -24 7321673;-8478289 -25 73216\
    72;-16309247 -26 7321671;-575049 -20 7321669;-2344595 -23 7321667;-11239201 -26 7321666;-1\
    411969 -26 7321643;-563401 -25 7321641;-7454995 -25 7321639;-4186243 -26 7321638;-809341 -\
    24 7321637;-11838101 -25 7321634;953183 -26 7321633;-694521 -24 7273836;-1781657 -26 72738\
    35;997723 -25 7273771;-4583699 -26 7273769;-191293 -24 7273707;-2714577 -26 7273705;-15297\
    3 -25 7273704;-555641 -24 7273703;-1558663 -26 7273643;-6282483 -24 7273641;-3584691 -23 7\
    273639;-8784309 -26 7273637;757803 -24 7273611;-179953 -26 7273609;-7610289 -26 7273607;-8\
    318555 -26 7273605;-1238997 -25 7273604;637335 -25 7273548;1397199 -25 7273547;-5873945 -2\
    6 7273545;-849179 -24 7273544;-1520555 -26 7273543;-5075793 -26 7273541;1080767 -26 727354\
    0;-5395409 -26 7273539;-3279059 -25 7273538;188907 -25 7273515;555293 -25 7273513;-825285\
    9 -26 7273511;-1889661 -25 7273509;-932347 -25 7273508;-1520011 -26 7273506;-2311877 -26 7\
    273505;1326117 -26 7273483;-981075 -25 7273481;-2413445 -26 7273479;1485931 -26 7273477;-3\
    637631 -26 7273476;-2178873 -25 7273474;-773805 -24 7273473;-543021 -23 7273472;105973 -2\
    5 7272812;-443809 -25 7272811;441227 -25 7272747;-715694652691374574858490221539 -103 7272\
    745;3191055 -26 7272683;601902070270950314286169881297924341 19794820476779884266955559365\
    10017536 7272681;372137074629590454683959690525630305 153959714819399099854098795061890252\
    8 7272680;983843638784088936501466491933 -102 7272679;-3139821 -26 7272619;-3764565 -25 72\
    72617;4386278086749226314579817167590099 7666750830180331420252060986114048 7272615;-35387\
    24836576716306211851445834473763 24288266630011289939358529204009304064 7272613;-371389 -2\
    6 7272587;10730361 -26 7272585;514423887997250485718724015853 -101 7272583;-129559 -22 727\
    2581;-3607845 -26 7272580;573881 -24 7272524;157399 -24 7272523;26010270506165471373758467\
    71899 17747108403195211620953844875264 7272521;5455579152559857298353119276219 17747108403\
    195211620953844875264 7272520;12410573 -26 7272519;230456079851479297312227088365140387 69\
    28187166872959493434445777785061376 7272517;-2097611 -24 7272516;-964905 -25 7272515;-1365\
    389126346380855818569934558391425 8096088876670429979786176401336434688 7272514;-1606647 -\
    26 7272491;-984103 -25 7272489;-891591 -26 7272487;-1968253 -26 7272485;-3752301 -26 72724\
    84;-992019 -25 7272482;-1958355 -25 7272481;-3301549668449275022924453069049 -103 7271788;\
    -3107276404960337215550708703971 -102 7271787;-3809173 -24 7271723;49341 -26 7271721;-5440\
    27 -23 7271659;-2020477 -26 7271657;-125001 -25 7271656;-178397 -25 7271655;-3851279843521\
    814386102180486704821 7666750830180331420252060986114048 7271595;-24557665 -25 7271593;-19\
    707093 -25 7271591;-16462329 -26 7271589;-3610130800649134114042496405335733 7666750830180\
    331420252060986114048 7271563;-2965951 -26 7271561;-1377005 -25 7271559;-45197896340287061\
    61742366024638086611 13856374333745918986868891555570122752 7271557;-865175754270426350961\
    778856427040303 24288266630011289939358529204009304064 7271556;-41974100781466883639828882\
    54779 70988433612780846483815379501056 7271500;-3987767222264293332522767240818403209 1385\
    6374333745918986868891555570122752 7271499;-9691323 -25 7271497;-4544883 -26 7271496;-5152\
    905 -25 7271495;-17819663 -26 7271493;-4086890256228053058840535113239641379 1385637433374\
    5918986868891555570122752 7271492;-1539663269879397938380315909071185041 69281871668729594\
    93434445777785061376 7271491;-1793779 -23 7271490;-1609337 -26 7271435;-2061915 -26 727143\
    3;-778107 -26 7271431;114575 -22 7271429;-3615111 -26 7271428;-1766983 -25 7271426;-102983\
    9 -26 7271424;-5501931 -25 7270764;-1318519411565871295103048432995 -103 7270763;-2738665 \
    -25 7270699;-1344647 -25 7270697;-224111 -21 7270635;172020134890733517863214750212953654\
    3 13856374333745918986868891555570122752 7270633;3030416502323448805005441481024790047 138\
    56374333745918986868891555570122752 7270632;6762345 -26 7270631;-2907829338132660802618730\
    859221515 15333501660360662840504121972228096 7270571;-7154161 -25 7270569;302865003677119\
    5499490494227944147 7666750830180331420252060986114048 7270567;-28585895856535220224181249\
    70399300391 6072066657502822484839632301002326016 7270565;-6102849146252952703690440970359\
    307 15333501660360662840504121972228096 7270539;-8816947 -25 7270537;1328871 -24 7270535;-\
    2498065798065622965390526450296372691 13856374333745918986868891555570122752 7270533;-7422\
    835367507870982332267021589851695 24288266630011289939358529204009304064 7270532;154205927\
    77816477550205730212159 70988433612780846483815379501056 7270476;-908507171342247319913517\
    63685942033 659827349225996142231851978836672512 7270475;-120044974313744092307374265935 2\
    77298568799925181577403826176 7270473;47436552183960596178554792369 2772985687999251815774\
    03826176 7270472;-527227 -25 7270471;-398076581635639846671094772148061789 692818716687295\
    9493434445777785061376 7270469;-9059868613429690833603733439376014627 13856374333745918986\
    868891555570122752 7270468;-543423846890263549557521640787032679 3464093583436479746717222\
    888892530688 7270467;-3893727200703664115558870544288246913 809608887667042997978617640133\
    6434688 7270466;-10120837 -26 7265676;-910683 -25 7265644;-1319847 -25 7265643;-442975 -2\
    4 7265580;877233 -25 7265579;-1777407 -25 7265577;-293151 -21 7265548;-4716957 -26 7265545\
    \x3b-3117229 -26 7265544;-213077 -26 7265515;-126477 -22 7265513;-422613 -24 7265512;15058\
    53 -26 7265511;-9979317 -26 7265452;-779985 -26 7265451;-3772649 -25 7265449;-16545751 -2\
    5 7265448;-6252323 -26 7265447;-6210589 -26 7265445;3359359 -26 7265420;2143921 -26 726541\
    9;127517 -25 7265417;1940151 -26 7265416;-2881291 -26 7265415;-745567 -25 7265413;-180697 \
    -24 7265412;2877779 -25 7265356;-320883 -26 7265355;1328541 -26 7265353;181057 -22 7265352\
    \x3b-239963 -26 7265351;-125327 -23 7265349;-5138829 -26 7265348;-2649977 -26 7265346;-904\
    829 -24 7265324;1381959 -26 7265323;-4298903 -26 7265321;-11383821 -26 7265320;-5867029 -2\
    6 7265319;-627601 -25 7265317;-5456631 -26 7265316;844427 -24 7265314;136587 -25 7265313;2\
    149653 -25 7265292;23557 -23 7265291;172587 -24 7265289;1292681 -25 7265288;-729093 -26 72\
    65287;176833 -25 7265285;-1668015 -26 7265284;2667267 -26 7265282;-1236639 -24 7265281;-16\
    28143 -25 7265280;9146155 -26 7264652;42213 -25 7264620;252091 -25 7264619;-3432509 -23 72\
    64556;1007463 -26 7264555;-21024035 -26 7264553;-6247187 -26 7264524;-2483777 -25 7264521;\
    -19004375 -25 7264520;2305575 -26 7264491;-5753109 -25 7264489;-795457 -23 7264488;-714710\
    7 -26 7264487;-4967975 -24 7264428;-2756129 -26 7264427;-69427653 -26 7264425;-26554487 -2\
    4 7264424;-45545965 -26 7264423;-33670877 -25 7264421;-5684921 -25 7264396;920579 -25 7264\
    395;7024163 -26 7264393;-12644915 -26 7264392;-8930999 -26 7264391;-4633911 -23 7264389;-6\
    522727 -26 7264388;5076473 -25 7264332;-1283359 -26 7264331;-3879605 -25 7264329;-1148895 \
    -23 7264328;-21927695 -26 7264327;-3317891 -24 7264325;-12752573 -26 7264324;-9204093 -26 \
    7264322;-2305161 -23 7264300;3495801 -26 7264299;-4201671 -24 7264297;-3817811 -25 7264296\
    \x3b-1559069 -25 7264295;-11660793 -26 7264293;-9921199 -24 7264292;1515635 -26 7264290;-6\
    000859 -26 7264289;-1286995 -22 7263628;3283375 -25 7263596;-9976135 -25 7263595;87679 -2\
    6 7263532;-2746307 -24 7263531;603541 -26 7263529;-511467 -23 7263500;-646159 -25 7263497;\
    -148563 -23 7263496;-2955003 -26 7263467;753219 -26 7263465;37137 -26 7263464;-372329 -26 \
    7263463;8693323 -25 7263404;-3530689 -24 7263403;-16067973 -25 7263401;-8222015 -25 726340\
    0;-8427225 -26 7263399;-10107025 -26 7263397;-922377 -25 7263372;-2541425 -24 7263371;-557\
    4811 -26 7263369;-918845 -25 7263368;17097 -23 7263367;-62490225 -26 7263365;-2288593 -26 \
    7263364;-156295 -22 7263308;-5426007 -26 7263307;-9575709 -26 7263305;1717499 -26 7263304;\
    -2010437 -24 7263303;1203489 -25 7263301;-1468005 -25 7263300;-17368145 -26 7263298;-20832\
    45 -26 7263244;-1583615 -26 7263243;-8206637 -26 7263241"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 3066).take 378) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows).drop 506).take 378 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 506 378 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 10747).take 463) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows).drop 507).take 463 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 507 463 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 841
    (certificateNumeral% "105796159529951766525567301660647566719081132924836110653209595782159\
    6226272427774531178166757315285456967774958740779504529666956421087071950436186632093153\
    3965278115650668539375026891762721409142393087958054431931302017413176276467419227216608\
    0324547630306527088807513273509224961588076391974196633169122658")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 3066).take 378)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 10747).take 463) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-487857 -23 7263240;-216319 -24 72632\
    39;-1051975 -26 7263237;-522743 -23 7263236;966955 -26 7263234;-6472589 -26 7263232;-12662\
    771 -26 7262604;1074639 -25 7262572;3020671 -26 7262571;-1977913 -26 7262508;-2605669 -24 \
    7262507;1645459 -24 7262505;-4043749 -25 7262476;-8369905 -26 7262473;-1229785 -25 7262472\
    \x3b-3301323 -26 7262443;-6773353 -26 7262441;-6975901 -26 7262440;-1344485 -24 7262439;-3\
    97301 -26 7262380;-4713437 -26 7262379;-6084079 -24 7262377;-2210501 -22 7262376;-5212939 \
    -24 7262375;-2146611 -23 7262373;-521571 -25 7262348;-4030787 -25 7262347;-2172689 -26 726\
    2345;-282331 -23 7262344;2768825 -25 7262343;-26220813 -26 7262341;-3835833 -25 7262340;-1\
    011699 -24 7262284;2542247 -26 7262283;-1556741 -22 7262281;-15552313 -26 7262280;-562854\
    1 -24 7262279;4769411 -26 7262277;-2636595 -25 7262276;-6402471 -25 7262274;-1884059477424\
    051510348233439773 -103 7261548;-2323005465638576833651618789288417217 6072066657502822484\
    839632301002326016 7261547;-1646891 -26 7261483;-913637 -25 7261481;-2931371 -25 7261419;-\
    2200859 -25 7261417;-1616827 -24 7261416;-1517023 -25 7261415;-670072386189801791229186911\
    885821 3833375415090165710126030493057024 7261355;5796473 -26 7261353;-910627 -22 7261351;\
    592509264867003485194769623606567865 12144133315005644969679264602004652032 7261349;-15062\
    2825771747220307532209576631 1916687707545082855063015246528512 7261323;319857 -24 7261321\
    \x3b-22671 -19 7261319;-1943072384213888664186082163541 -102 7261317;-19437815601698512993\
    2084996425840213 3469752375715898562765504172001329152 7261316;341658983073158612468472861\
    493499965 2309395722290986497811481925928353792 7261227;-1477097 -26 7261225;-222697 -21 7\
    261223;16871513804642597617639554775 -98 7261221;-288128792865471510731758611932077537 138\
    56374333745918986868891555570122752 7261220;-736372661440632029764355567701624325 24288266\
    630011289939358529204009304064 7261217;4243349 -26 7261195;1951337 -25 7261193;901759 -25 \
    7261191;941131 -25 7261189;-1106825 -25 7261188;-2256359 -26 7261185;400783 -26 7261184;-1\
    101937 -25 7260524;-54637517035301170580754792564258779 1214413331500564496967926460200465\
    2032 7260523;-2159643 -22 7260459;-846951 -22 7260457;-10171155 -26 7260395;-5776381 -26 7\
    260393;-7575233 -25 7260392;-2217067 -23 7260391;-682071482512128904463820832496497 383337\
    5415090165710126030493057024 7260331;-82179 -19 7260329;-5310913 -23 7260327;-311488636124\
    878683982466943265634827 6072066657502822484839632301002326016 7260325;-509589089054371624\
    497736451742577 1916687707545082855063015246528512 7260299;-4224853 -25 7260297;-13749575 \
    -26 7260295;-27196975 -26 7260293;-616126120335591563725194914662794823 346975237571589856\
    2765504172001329152 7260292;-308613956514164631258891743204272067 230939572229098649781148\
    1925928353792 7260203;-14950687 -26 7260201;-2301655 -24 7260199;7932279215244750901793462\
    8209050291 866023395859119936679305722223132672 7260197;-433140689078600930362847805141343\
    4801 13856374333745918986868891555570122752 7260196;28477581198693472718380177036489669 40\
    48044438335214989893088200668217344 7260193;1386859 -25 7259499;2396497 -26 7259435;22705\
    3 -26 7259433;875589 -26 7259371;-25333 -24 7259369;-521105 -25 7259368;2236619 -26 725936\
    7;4498649 -26 7259307;556555 -26 7259305;2894397 -26 7259303;286737 -24 7259301;6165 -19 7\
    259275;54677 -23 7259273;-1799679 -26 7259271;-6606753 -26 7259269;283283 -26 7259268;9891\
    19 -25 7259147;479367 -25 7259145;-188967 -25 7259143;468773 -22 7259141;-328279 -25 72591\
    40;-11887 -26 7259136;-253851 -23 7258475;-1652873 -26 7258411;408309 -25 7258409;-584151 \
    -23 7258347;-1179369 -25 7258345;-1348957 -25 7258344;2386017 -26 7258343;-2479619 -25 725\
    8283;-1204455 -25 7258281;1669347 -26 7258279;1762475 -26 7258277;2683939 -26 7258251;1881\
    553 -26 7258249;1190595 -26 7258247;3326435 -26 7258245;-1917507 -24 7258244;-680849 -25 7\
    257451;-934441 -26 7257387;-3765543 -25 7257385;-1477197 -26 7257323;-6471285 -26 7257321;\
    -903205 -25 7257320;-61765 -25 7257319;-4977855 -25 7257259;-26699751 -26 7257257;-1451213\
    9 -26 7257255;-5754847 -26 7257253;8369 -24 7257163;-159617 -26 7257161;-5735 -24 7257160;\
    -6623161 -26 7257159;-3528123 -26 7257157;-514717 -26 7257155;-426659 -25 7257154;113987 -\
    24 7257131;-1690673 -26 7257129;487675 -26 7257127;863317 -25 7257125;-975427 -25 7257122;\
    1148121 -26 7257121;-4230095 -26 7257099;-3986983 -26 7257097;-1573121 -25 7257095;4497 -2\
    0 7257093;-1905859 -26 7257090;203627 -26 7257089;-1417029 -25 7257088;-253507 -23 7256427\
    \x3b-6026873 -26 7256363;-26075287 -26 7256361;-517059 -25 7256299;-26907521 -26 7256297;-\
    14225781 -26 7256296;-11238575 -26 7256295;-933419 -25 7256235;-69572629 -26 7256233;-3127\
    2751 -25 7256231;-12800367 -25 7256229;-2557675 -26 7256139;-4225771 -23 7256137;-1213707\
    9 -25 7256136;-24425323 -26 7256135;-42225687 -26 7256133;-13117173 -26 7256131;-6532147 -\
    25 7256130;79465 -25 7256107;1770841 -26 7256105;472695 -26 7256103;-7260705 -26 7256101;-\
    689803 -24 7256098;-959471 -26 7256097;-1743017 -24 7255403;-9950703 -25 7255211;-1111951\
    5 -25 7255209;-834819 -24 7255205;-3363157 -26 7255115;-4850961 -24 7255113;-20917 -21 725\
    5112;-1686163 -24 7255111;-399527 -23 7255109;-294947 -25 7255107;113597 -25 7255106;-4794\
    637 -26 7255051;710457 -26 7255045;-1660413 -26 7255042;-51305 -25 7255040;-10888735 -26 7\
    254379;-132773 -23 7254187;-46959519 -26 7254185;-4824785 -24 7254181;-75539 -22 7254091;-\
    2162315 -22 7254089;-1829395 -24 7254088;-1442831 -23 7254087;-8292905 -24 7254085;-429309\
    7 -25 7254083;-10766831 -26 7254082;333195 -24 7077164;-964091 -25 7077161;-1037447 -23 70\
    77097;-3019711 -26 7077095;-299089 -24 7077065;-158925 -23 7077063;-1028219 -26 7077062;-1\
    2344871 -26 7077033;-259749 -26 7077031;-38669 -24 7077030;-12430581 -26 7077029;1092329 -\
    26 7076972;-3542475 -26 7076971;344537 -24 7076969;-616707 -26 7076967;-7201307 -26 707696\
    6;-1428631 -22 7076965;445235 -26 7076964;-3751105 -26 7076963;-566961 -26 7076937;207209 \
    -26 7076935;-782911 -25 7076934;-1805931 -25 7076933;-530739 -22 7076931;-1378039 -24 7076\
    930;75793 -22 7076876;-181359 -26 7076875;79607 -24 7076873;-1602351 -26 7076871;652725 -2\
    6 7076870;-3708595 -25 7076869;-1587853 -24 7076868;-3560795 -25 7076867;395481 -25 707686\
    6;274653 -25 7076865;-15614747 -26 7076864;-6002439286151562720116524484707 -103 7075212;-\
    1764880670987299995800820575544073825 1732046791718239873358611444446265344 7075180;-17996\
    35294197893140097959387875 -102 7075179;3318667 -26 7075116;-344001 -24 7075115;-1708751 -\
    24 7075113;-494381 -25 7075052;-4317235 -26 7075051;-3644559 -26 7075049;-1093797 -25 7075\
    047;-3852139 -26 7075020;-4563887 -25 7075019;212193 -24 7075017;-182489 -23 7075015;-4660\
    449 -25 7075014;-557277426314278504891693950559 -103 7074988;-1301455433147598262634613382\
    640419 15333501660360662840504121972228096 7074987;-6841727 -26 7074985;-1204319 -26 70749\
    83;-5200137 -26 7074982;-14070051 -26 7074981;-1975893393845521983723065075295 -103 707495\
    6;-3251756545767763869693774516777763 15333501660360662840504121972228096 7074955;1674475 \
    -26 7074953;-952889 -25 7074951;1666379 -25 7074950;-568056907667548952183841644819272359 \
    769798574096995499270493975309451264 7074949;-1341240534242231349752084048785223215 121441\
    33315005644969679264602004652032 7074948;1707876852748916393259116313005767369 13856374333\
    745918986868891555570122752 7074924;129133129380367837553033105067 -102 7074923;-2290641 -\
    26 7074921;-830667 -24 7074919;-5914627 -26 7074918;-308835501246592654709321185126527811\
    7 13856374333745918986868891555570122752 7074917;-296462207799680218900623070107781049 173\
    2046791718239873358611444446265344 7074916;-3179455 -26 7074915;-9053770254764623754596516\
    424039 70988433612780846483815379501056 7074892;-47239655059946620245648620194600897 65982\
    7349225996142231851978836672512 7074891;-537489 -24 7074889;-613243 -26 7074887;-2648871 -\
    26 7074886;-1125804946214306640844565928987459749 13856374333745918986868891555570122752 7\
    074885;-297119472741579648111866318079379385 1732046791718239873358611444446265344 7074884\
    \x3b-976319374788402881902406460093159103 3464093583436479746717222888892530688 7074883;-6\
    849181 -25 7074882;3759807 -25 7074828;-4128531 -26 7074827;2746651 -26 7074825;-2234119 -\
    26 7074823;4158805 -26 7074822;-41681 -26 7074821;305767 -25 7074820;-35775 -24 7074819;-3\
    986825 -25 7074818;-213409 -23 7074816;779711 -24 7074092;-5374871 -25 7074089;-1139965 -2\
    4 7074028;-2207327 -24 7074027;-911611946179616580002950055063750815 173204679171823987335\
    8611444446265344 7074025;-774354699326385374411367726435 -103 7074023;728611 -25 7073993;-\
    10930717 -26 7073991;-657639 -22 7073990;-147253485192576273367947224308883 51111672201202\
    20946834707324076032 7073961;-326097281835640511859869971012081 38333754150901657101260304\
    93057024 7073959;-30793377 -26 7073958;-6694717 -24 7073957;177368798001902867639027286849\
    4410221 13856374333745918986868891555570122752 7073900;375934389884654664470212381731 -10\
    1 7073899;-275491345691512767031545187294355 5111167220120220946834707324076032 7073897;-3\
    23745922325415877729695633398257 3833375415090165710126030493057024 7073895;-6585047 -26 7\
    073894;-3473771231790282551291735956761596003 13856374333745918986868891555570122752 70738\
    93;-356111982275278087380591999888639929 1732046791718239873358611444446265344 7073892;-82\
    7934200785606048781279223821676079 12144133315005644969679264602004652032 7073891;68378606\
    59904524995659695660307 70988433612780846483815379501056 7073865;-167752217279008834158634\
    0702806223793 13856374333745918986868891555570122752 7073863;-2168677 -24 7073862;87410386\
    7312134037990680816895524699 13856374333745918986868891555570122752 7073861;-1153409939204\
    5117983046184523780415 192449643524248874817623493827362816 7073859;-15132015 -26 7073858;\
    606145 -25 7073068;-3061941 -25 7073065;-383521 -25 7073004;-1214193 -24 7073003;-7151413 \
    -26 7073001;-2272547 -25 7072999;-267791 -24 7072969;-2965213 -26 7072967;61281 -26 707296\
    6;-5182761 -26 7072937;-5366049 -26 7072935;-69887 -23 7072934;-3238701 -25 7072933;-43190\
    1 -24 7072876;102311 -22 7072875;2967199 -26 7072873;-808381 -26 7072871;-144699 -22 70728\
    70;-3183757 -24 7072869;-1169245 -26 7072868;-3818007 -25 7072867;-2595625 -26 7072780;-14\
    67747 -24 7072779;-1270543 -25 7072777;-2445325 -26 7072775;65981 -23 7072774;-2371333 -2\
    6 7072773;2654607 -26 7072772;-998033 -26 7072771;-1759529 -26 7072769;-599701 -23 7072768\
    \x3b-18143713 -25 7071116;-4083285 -26 7071084;-23426713 -26 7071083;860919 -24 7071020;-1\
    295019 -25 7071019;-9028067 -26 7071017;-2488955 -24 7070956;-1297441 -24 7070955;-102423\
    1 -24 7070953;650417 -24 7070951;5154017 -26 7070924;-18851 -17 7070923;90751 -24 7070921;\
    -28569935 -26 7070919;-505695 -22 7070918;-2821775 -24 7070892;1482057 -25 7070891;-90494\
    5 -25 7070889;-5502387 -26 7070887;-7759195 -25 7070886;-4606977 -26 7070885;-3689653 -24 \
    7070860;-5805325 -26 7070859;-2808765 -26 7070857;2214479 -26 7070855;35559 -26 7070854;-2\
    0796563 -24 7070853;-8489891 -25 7070852;-119403 -22 7070828;-2364079 -25 7070827;299781 -\
    23 7070825;-2292651 -25 7070823;-18906075 -26 7070822;-14747953 -25 7070821;-11741041 -26 \
    7070820;-28071527 -26 7070819;-10047 -20 7070732;-12785089 -26 7070731;897721 -25 7070729;\
    -6345493 -26 7070727;-94121 -22 7070726;-4492207 -25 7070725;-538899 -26 7070724;251073 -2\
    6 7070723;-514431 -24 7070720;-53533 -23 7069996;-12764363 -26 7069993;-28971 -22 7069932;\
    -2553293 -26 7069931;-425407 -23 7069929;-4949385 -25 7069927;-1443307 -24 7069897;-336491\
    67 -26 7069895;-7982397 -25 7069894;15504123 -26 7069865;11034111 -25 7069863;459881 -26 7\
    069862;1949473 -26 7069861;1045551 -26 7069804;-1072769 -26 7069803;-6322529 -26 7069801;1\
    44469 -25 7069799;683903 -26 7069798;-49499391 -26 7069797;-173111 -20 7069796;-10556973 -\
    25 7069795;-367655 -25 7060876;-147877 -25 7060844;-563387 -25 7060843;-4916513 -26 706078\
    0;50091 -25 7060779;-16938373 -26 7060777;-234843 -26 7060715;-5246873 -26 7060713;-233039\
    5 -25 7060711;-300497 -25 7060684;193083 -25 7060683;-1188573 -25 7060681;-376859 -25 7060\
    679;-726547 -26 7060678;-12702999 -26 7060652;-1957221 -26 7060651;-4465549 -24 7060649;-1\
    0033 -22 7060647;-5652657 -25 7060646;-8064371 -26 7060645;-581609 -24 7060588;-967757 -2\
    6 7060587;1664467 -26 7060585;463719 -24 7060583;-4525 -19 7060582;-410455 -21 7060581;-40\
    21541 -26 7060579;382753 -25 7060556;-873455 -26 7060555;3164293 -26 7060553;-393311 -25 7\
    060551;-678863 -26 7060550;-2241591 -26 7060549;-2838687 -26 7060547;-3269421 -25 7060546;\
    -712027 -26 7060524;-89081 -23 7060523;-1227103 -26 7060521;370093 -25 7060519;354887 -26 \
    7060518;100653 -24 7060517;-353143 -24 7060515;-375765 -26 7060514;-889855 -25 7060513;-25\
    58769 -25 7060492;-141191 -23 7060491;-7140757 -26 7060489;-1877037 -26 7060487;-2287613 -\
    25 7060486;-3762901 -26 7060485;540071 -26 7060483;901235 -25 7060482;-325151 -24 7060481;\
    -3877787 -26 7060480;-630049 -24 7059852;-769559 -26 7059820;-561725 -25 7059819;-787487 -\
    24 7059756;752665 -25 7059755;-28656105 -26 7059753;31343 -24 7059692;-2060041 -26 7059691\
    \x3b13665605 -26 7059689;-13872501 -26 7059687;-2367409 -26 7059660;-1416957 -26 7059659;-\
    4841107 -25 7059657;-9337631 -25 7059655;-1857589 -25 7059654;-5266715 -25 7059628;-220645\
    5 -26 7059627;-10706581 -26 7059625;-9852687 -26 7059623;-1806531 -24 7059622;-7493567 -2\
    5 7059621;-2255849 -26 7059564;-764333 -25 7059563;1971337 -25 7059561;-2515777 -26 705955\
    9;-2434039 -26 7059558;-16472043 -24 7059557;-1575001 -24 7059555;-297039 -25 7059532;-115\
    379 -24 7059531;2690529 -24 7059529"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 3444).take 335) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows).drop 372).take 335 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 372
    335 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 11210).take 483) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows).drop 458).take 483 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 458 483 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 818
    (certificateNumeral% "105756974236968900575018362907460089264075386794473585336893788829332\
    7706803216457164107519939320178841534976503368157317094803958794371394179268758957134219\
    3900840282621242825636255935478269615027215942785952940806072510795416629533629648796172\
    2571758357198144832120738904072568553102732901389192208468814506")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 3444).take 335)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 11210).take 483) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "549775 -26 7059527;-7365403 -26 70595\
    26;-2780649 -25 7059525;-365343 -23 7059523;-9273891 -26 7059522;-3391339 -26 7059500;-933\
    687 -26 7059499;-2581879 -26 7059497;-7008287 -26 7059495;-998319 -23 7059494;-8573137 -2\
    6 7059493;-4645731 -26 7059491;-3409935 -25 7059490;-3516339 -26 7059489;-2620629 -23 7058\
    828;-5752049 -26 7058796;-1938489 -26 7058795;-424747 -22 7058732;-2101215 -25 7058731;-33\
    08187 -24 7058729;-126345 -23 7058668;-717175 -25 7058667;-3849773 -26 7058665;-3299695 -2\
    6 7058663;-7782683 -25 7058636;3171237 -26 7058635;-5266447 -26 7058633;-250135 -26 705863\
    1;-3347857 -24 7058630;-3953123 -26 7058604;858065 -24 7058603;1636361 -25 7058601;197637\
    9 -26 7058599;-14673321 -26 7058598;-1480527 -23 7058597;-25170499 -26 7058540;-138993 -2\
    4 7058539;-12317661 -26 7058537;1154545 -26 7058535;-6402015 -24 7058534;-13499871 -25 705\
    8533;-22740277 -26 7058531;-789031 -26 7058508;-253669 -23 7058507;1745963 -26 7058505;-33\
    2291 -24 7058503;861017 -25 7058502;-685611 -25 7058501;-1231467 -24 7058499;-37895 -24 70\
    58498;-1556703 -22 7058444;-2737819 -26 7058443;-760729 -23 7058441;712643 -25 7058439;-21\
    721545 -26 7058438;-2313019 -24 7058437;-20665501 -26 7058435;-182515 -23 7058434;-1108746\
    3 -26 7058432;-2442679 -25 7057804;-116531 -25 7057772;-3676085 -26 7057771;4711449 -26 70\
    57708;1193487 -26 7057707;-6062513 -26 7057705;-1000127 -26 7057644;-302775 -25 7057643;75\
    10303 -26 7057641;-2112803 -26 7057639;3562975 -26 7057612;-253753 -22 7057611;-1342135 -2\
    4 7057609;29191 -20 7057607;144661 -23 7057606;-1308673 -25 7057580;-5666413 -26 7057579;-\
    1377097 -25 7057577;335879 -24 7057575;4578837 -26 7057574;-11762385 -26 7057573;2259431 -\
    25 7057516;2220521 -26 7057515;578195 -24 7057513;4343759 -26 7057511;-678641 -24 7057510;\
    -620425 -21 7057509;-2109009 -25 7057507;-266401 -26 7057484;-32007 -24 7057483;2765981 -2\
    4 7057481;2688189 -25 7057479;-3414885 -26 7057478;634621 -25 7057477;-790655 -26 7057475;\
    -5171801 -26 7057474;-721857 -25 7056748;-513649 -24 7056747;-2618583 -26 7056556;-407537 \
    -25 7056555;-59427786415520427051856164831 -102 7056553;-600938621725211583277218093888662\
    825 1734876187857949281382752086000664576 7056549;-3383285 -26 7056492;57737 -22 7056491;-\
    108773567890647140905659238307977 3833375415090165710126030493057024 7056489;-104775262558\
    264056267677168163325 3833375415090165710126030493057024 7056487;-396443718925964550629306\
    8853447 -102 7056485;-877660708707475903633848759287660537 3036033328751411242419816150501\
    163008 7056483;-366473 -25 7056428;-122729 -25 7056427;-4356393 -26 7056425;356009 -25 705\
    6423;-224183 -25 7056422;-109083 -23 7056421;-601165 -26 7056419;-19573 -22 7056417;-57889\
    75 -26 7056395;5421671019954437748281295962073901 866023395859119936679305722223132672 705\
    6389;-126328911417819820797225217502311289 6928187166872959493434445777785061376 7056387;-\
    2136567 -26 7056385;-785959013848215215197377461633315251 40480444383352149898930882006682\
    17344 7056384;92087 -25 7055724;-578009 -25 7055723;-447027 -23 7055532;-7421 -25 7055531;\
    -2204145 -26 7055529;-1379841 -25 7055525;-735529 -24 7055468;-13993 -18 7055467;-616833 -\
    26 7055465;-1078315 -24 7055463;-5034701 -26 7055461;-1383901 -26 7055459;-272189 -25 7055\
    404;-56853 -25 7055403;-4277541 -26 7055401;-122821 -22 7055399;-2315059 -26 7055398;-2003\
    459 -25 7055397;-4045811 -26 7055395;-2815709 -26 7055393;-9025289 -26 7052457;-1356875 -2\
    4 7052453;-367451 -26 7052361;-656091 -26 7052359;-392985 -26 7052357;-32763 -25 7052354;-\
    1948437 -26 7052300;-219915 -25 7052299;99595 -23 7052293;183863 -25 7052290;87445 -25 705\
    2289;-241907 -26 7052288;-740611 -24 7011628;-1430103 -24 7011625;195789 -24 7011564;-1483\
    25 -26 7011563;-1668197 -24 7011561;-236067 -24 7011559;-4062801 -25 7011497;-8851643 -26 \
    7011495;-5915267 -25 7011493;199995 -23 7011436;-5482117 -26 7011435;666033 -26 7011433;48\
    5333 -24 7011431;-3222819 -26 7011429;652959 -24 7011428;-1242571 -25 7011427;1918487 -26 \
    7011401;788713 -25 7011399;-133541 -23 7011397;-8000213 -26 7011395;-416981 -24 7011394;-1\
    0447 -25 7011340;-4887321 -26 7011339;-75559 -22 7011337;-46939 -22 7011335;-6495007 -26 7\
    011333;-6547289 -25 7011332;-2823895 -25 7011331;-1493305 -26 7011330;-877749 -25 7011329;\
    -10125015 -26 7011328;-5057877284645619453961630419043 -103 7009676;-376535489028092849085\
    8035101945 -102 7009644;-1405780031446416634499345081059 -102 7009643;-1206095 -25 7009580\
    \x3b-6544551 -25 7009579;-206069 -26 7009577;-1939041 -26 7009516;-398387 -23 7009515;-763\
    25 -26 7009513;261781 -24 7009511;-2733439272350741823043305583226485 51111672201202209468\
    34707324076032 7009452;-3981744880857395969765183206846133 7666750830180331420252060986114\
    048 7009451;-35506295 -26 7009449;-4200295 -24 7009447;-32151547 -26 7009445;-146838363623\
    0018501528625883459189 5111167220120220946834707324076032 7009420;-26467616042405145013920\
    44619067061 7666750830180331420252060986114048 7009419;509145 -23 7009417;1121719 -26 7009\
    415;-3192748436157146894728836706992340435 6928187166872959493434445777785061376 7009413;4\
    64132795036886939632961528280863185 12144133315005644969679264602004652032 7009412;-168393\
    76821729005635874416545403391 659827349225996142231851978836672512 7009388;-26236657503069\
    8051127610558875 -102 7009387;216979 -23 7009385;-307551 -23 7009383;-20491735 -26 7009381\
    \x3b-3201850001599178553963970104224660771 13856374333745918986868891555570122752 7009380;\
    -7951775 -25 7009379;-13391989544323953041457690066235 70988433612780846483815379501056 70\
    09356;-4079737031110753760025236406293047177 13856374333745918986868891555570122752 700935\
    5;-6172193 -26 7009353;-483889 -22 7009351;-4100565 -25 7009349;-3588454551547451500969888\
    597127478563 13856374333745918986868891555570122752 7009348;-95689405473809776133346981359\
    0382271 3464093583436479746717222888892530688 7009347;-13572127 -26 7009346;3189301 -26 70\
    09292;-1968093 -25 7009291;-84431 -26 7009289;-406959 -23 7009287;-1518163 -24 7009285;-14\
    180847 -26 7009284;-8014777 -26 7009283;-618701 -26 7009282;-1873961 -25 7009280;712439 -2\
    5 7008556;-1015057 -24 7008553;3795463 -26 7008492;-900961 -24 7008491;-24788651 -26 70084\
    89;141377897043480377985661321885 -103 7008487;-6604671 -24 7008425;-261837677678572642474\
    5847281439243 15333501660360662840504121972228096 7008423;-22251455 -26 7008421;2435063403\
    070730012961828492300733753 13856374333745918986868891555570122752 7008364;11823869 -25 70\
    08363;-3774853 -24 7008361;-2894651580053494973367572104237579 153335016603606628405041219\
    72228096 7008359;-347636241038900798813974149894192595 69281871668729594934344457777850613\
    76 7008357;-1775938874419094593337571092607024419 13856374333745918986868891555570122752 7\
    008356;-99630723985513904425649551165664815 12144133315005644969679264602004652032 7008355\
    \x3b-2562094164143758399506408355521 70988433612780846483815379501056 7008329;-14917054115\
    9243736330072919120093969 659827349225996142231851978836672512 7008327;-2944635 -26 700832\
    5;-3113999141862103337175782675777116435 13856374333745918986868891555570122752 7008323;-4\
    89843 -21 7008322;-256049 -23 7007532;-691733 -24 7007529;-2394081 -26 7007468;-5526263 -2\
    5 7007467;-4608849 -26 7007465;-8986257 -26 7007463;-390059 -23 7007401;-30998637 -26 7007\
    399;-3511263 -26 7007397;-1575 -21 7007340;50733 -21 7007339;1206621 -26 7007337;1112149 -\
    24 7007335;1191833 -26 7007333;-1224977 -25 7007332;-1983969 -26 7007331;-1039847 -24 7007\
    244;-12416445 -26 7007243;-375091 -25 7007241;-1204207 -25 7007239;1488527 -24 7007237;362\
    0499 -26 7007236;-4878897 -26 7007235;-661953 -24 7007233;-75439 -23 7007232;-8347997 -24 \
    7005580;-2269201 -26 7005548;-8673625 -24 7005547;-910871 -25 7005484;-459939 -25 7005483;\
    -402645 -26 7005481;-105593 -18 7005420;-8404223 -26 7005419;-1766059 -26 7005417;3623299 \
    -26 7005415;-44615149 -26 7005356;-56668757 -26 7005355;-12619683 -26 7005353;-26961675 -2\
    6 7005351;-21137373 -25 7005349;-13578737 -26 7005324;-1867417 -26 7005323;1235499 -26 700\
    5321;2569963 -25 7005319;-17754885 -24 7005317;-3814261 -26 7005316;-20759067 -26 7005292;\
    -7708675 -25 7005291;-90205 -22 7005289;-4576301 -25 7005287;-29861427 -26 7005285;-134552\
    5 -23 7005284;-17320281 -25 7005283;-12057099 -26 7005196;-8467407 -25 7005195;-2184219 -2\
    6 7005193;-19791483 -26 7005191;-22551605 -26 7005189;-550865 -22 7005188;-30018701 -26 70\
    05187;-2574963 -24 7005184;4713275 -25 7004460;2583429 -25 7004457;-4461095 -26 7004396;-6\
    438901 -26 7004395;-1007835 -23 7004393;-10786141 -26 7004391;-56969 -25 7004329;4495 -23 \
    7004327;-202285 -25 7004325;5914757 -25 7004268;-523581 -23 7004267;-3421313 -26 7004265;-\
    1435351 -25 7004263;-9010901 -25 7004261;-1284779 -26 7004260;-1691573 -24 7004259;-183065\
    9 -26 6995340;-106421 -26 6995308;-90041 -24 6995307;-936763 -25 6995244;-1208491 -25 6995\
    243;18217 -24 6995241;16943 -21 6995180;-471555 -25 6995179;-5686551 -26 6995177;-814619 -\
    24 6995175;-3938975 -25 6995116;-8272785 -25 6995115;-429193 -22 6995113;-12129145 -26 699\
    5111;-14301187 -26 6995109;-3078329 -26 6995052;-3604405 -26 6995051;31439 -26 6995049;852\
    073 -25 6995047;-1510555 -24 6995045;-3556305 -26 6995043;46531 -24 6995020;395677 -25 699\
    5019;1923185 -25 6995017;-1519131 -26 6995015;-1067727 -25 6995013;-3680655 -26 6995011;-1\
    157855 -24 6995010;-1228241 -26 6994988;-380921 -26 6994987;-2883605 -26 6994985;-45591 -2\
    3 6994983;-4319029 -26 6994981;-11541059 -26 6994979;-2188813 -26 6994978;21513 -22 699497\
    7;-457377 -25 6994956;-1863611 -24 6994955;-4829717 -25 6994953;-352583 -24 6994951;-59528\
    65 -26 6994949;-623411 -26 6994947;701043 -26 6994946;-228351 -23 6994945;46377 -22 699494\
    4;853773 -26 6994316;271589 -26 6994284;-621 -16 6994283;-2089093 -25 6994219;-26876057 -2\
    6 6994217;-4418819 -25 6994156;-3024343 -26 6994155;287549 -21 6994153;-10498967 -26 69941\
    51;-23047565 -26 6994092;-5408567 -26 6994091;12758103 -26 6994089;-13186639 -26 6994087;-\
    1954769 -26 6994085;-140867 -24 6994028;153973 -25 6994027;-5669915 -26 6994025;-6643041 -\
    26 6994023;-6308835 -24 6994021;-1577691 -26 6994019;-3076689 -25 6993996;-7454287 -26 699\
    3995;1656495 -26 6993993;-145999 -20 6993991;-3179851 -26 6993989;-1425895 -26 6993987;-97\
    03979 -26 6993986;-1642457 -26 6993964;444627 -26 6993963;11407 -24 6993961;-425011 -25 69\
    93959;-2037135 -25 6993957;-3487 -18 6993955;-146847 -22 6993954;-209989 -26 6993953;-5634\
    251 -26 6993292;-4970377 -26 6993260;-2663845 -25 6993259;-9728169 -25 6993196;-1971117 -2\
    3 6993195;317535 -22 6993193;-113377 -22 6993132;-1879733 -25 6993131;-726299 -24 6993129;\
    2308757 -26 6993127;-6628799 -25 6993068;-24618169 -26 6993067;-33681171 -26 6993065;-5249\
    401 -24 6993063;-7064499 -26 6993061;-591269 -24 6993004;-1152773 -26 6993003;-126781 -21 \
    6993001;100561 -24 6992999;-324411 -23 6992997;-3384423 -25 6992995;-2479795 -25 6992972;-\
    681941 -23 6992971;-2506953 -25 6992969;-8700865 -26 6992967;-80951 -23 6992965;-2764545 -\
    26 6992963;1129457 -26 6992962;-10896151 -26 6992908;-15283551 -26 6992907;-633243 -22 699\
    2905;401745 -26 6992903;-11341571 -26 6992901;-4629519 -25 6992899;8387 -22 6992898;438074\
    7 -26 6992896;-123247 -25 6992268;827209 -26 6992236;-7065595 -25 6992235;-10789 -23 69921\
    71;-13089789 -26 6992169;-1149883 -26 6992108;1729459 -26 6992107;2090363 -25 6992105;2556\
    23 -22 6992103;-19988265 -26 6992044;-2604677 -26 6992043;-565361 -23 6992041;616659 -24 6\
    992039;-5786429 -25 6992037;-5344423 -26 6991980;1425341 -23 6991979;-163867 -20 6991977;1\
    069541 -26 6991975;657535 -26 6991973;-75255 -26 6991971;-5158577 -25 6991948;-349389 -26 \
    6991947;2197309 -25 6991945;-5615205 -26 6991943;1924361 -26 6991941;6340131 -26 6991939;8\
    01593 -23 6991938;290375 -25 6991244;-6239019 -26 6991212;-14222475 -26 6991211;-1134727 -\
    23 6991148;-245215 -26 6991147;41791771216463137988236159340921573 17348761878579492813827\
    52086000664576 6991145;-5245123 -26 6991084;-16743763 -25 6991083;-38494117690866924038688\
    55564829 -102 6991081;-3540528279921700032523342872580560833 60720666575028224848396323010\
    02326016 6991079;-132187 -22 6991020;-3057249 -23 6991019;436646990087651433784864147489 -\
    102 6991017;-1762307896535592554639247205849597 3833375415090165710126030493057024 6991015\
    \x3b-4804748166752409916764228719145695 18740946473774143471727260188278784 6991013;-36086\
    15 -26 6990956;-4974759 -25 6990955;-376855044874937057068004571994621 3833375415090165710\
    126030493057024 6990953;-144095980947209100956109117446839 1916687707545082855063015246528\
    512 6990951;-1269582001284626802472650668885 -101 6990949;-3783453904363388654597629316675\
    18143 4048044438335214989893088200668217344 6990947;-343939 -23 6990892;-11873431 -26 6990\
    891;-1528567 -23 6990889;-22832977 -26 6990887;-4964579 -26 6990885;-17655809 -26 6990883;\
    -170775 -20 6990881;-10454839 -26 6990860;-32993911 -26 6990859;-6122451204941699400041985\
    0466868557 866023395859119936679305722223132672 6990857;-552766778855069222416690068529145\
    795 2309395722290986497811481925928353792 6990855;15100159255934185487564428751104813 8660\
    23395859119936679305722223132672 6990853;-229592444966877917123059671888130937 69281871668\
    72959493434445777785061376 6990851;-7166599 -25 6990849;-136458092488638013500564836729074\
    0111 12144133315005644969679264602004652032 6990848;-846411 -26 6990220;71379 -21 6990188;\
    -1596443 -26 6990187;201517 -25 6990124;61237 -24 6990123;-1444629 -26 6990121;-836719 -2\
    5 6990060"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 3779).take 294) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows.drop 195).take 294 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 195
    294 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 11693).take 495) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows).drop 429).take 495 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 429
    495 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 789
    (certificateNumeral% "731393917127934425122575992816592873472994264788752763313147127435015\
    4722378497246936137760401836462565140136933355698917350400913758312597573969811676027254\
    9517624859114899041062899238866506321710738200833030489741410758273823604161217825204075\
    62709548039811532495195163243650954007436585621450982250150")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 3779).take 294)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 11693).take 495) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "1448907 -26 6990059;-639051 -26 69900\
    57;-227015 -23 6990055;-1558899 -25 6989996;1210919 -24 6989995;-5679109 -25 6989993;16579\
    31 -26 6989991;-327689 -26 6989989;-685591 -25 6989932;-91093 -25 6989931;-820341 -24 6989\
    929;82577 -22 6989927;-3244191 -26 6989925;-363563 -26 6989923;-1123261 -23 6989868;-20383\
    69 -26 6989867;5283595 -26 6989865;497255 -26 6989863;1408909 -26 6989861;-931967 -26 6989\
    859;-3528707 -25 6989857;-3845165 -26 6989164;-7631427 -25 6989163;-9324475 -26 6988972;-2\
    962891 -22 6988971;-4141401 -26 6988969;-603254704001050435788549081559038475 607206665750\
    2822484839632301002326016 6988965;-17212725 -26 6988908;-22416011 -25 6988907;-65548393782\
    5701519991316553522033 3833375415090165710126030493057024 6988905;-70561740852203210960089\
    7963252593 3833375415090165710126030493057024 6988903;-13998089 -26 6988901;-2183460319906\
    679489485074606123251675 12144133315005644969679264602004652032 6988899;-33665469 -26 6988\
    811;-139744792477167894773212551543504205 866023395859119936679305722223132672 6988805;-10\
    64293788882005645596395336786831299 2309395722290986497811481925928353792 6988803;51764786\
    831508196880014784620213189 6072066657502822484839632301002326016 6988800;-556397 -25 6988\
    140;-435559 -24 6988139;-593039 -25 6987948;187233 -26 6987947;-20133 -26 6987941;-438059 \
    -26 6987884;-690085 -26 6987883;-343307 -23 6987881;1103381 -25 6987879;889949 -25 6987877\
    \x3b-859073 -25 6987875;-14661933 -25 6987052;-3262419 -25 6987049;-3179611 -26 6986988;-1\
    394441 -26 6986987;-3149011 -26 6986985;91217 -26 6986983;-3448123 -25 6986921;-2462579 -2\
    4 6986919;-8272109 -26 6986917;-772065 -25 6986825;-1003341 -26 6986823;-122557 -23 698682\
    1;-1054227 -26 6986818;-6507405 -25 6986764;-267505 -24 6986763;-5054439 -24 6986761;-7638\
    59 -26 6986759;-2089973 -24 6986757;-355101 -24 6986754;-2491731 -26 6986753;-1168555 -23 \
    6986752;-9165389 -26 6985100;2415763 -26 6985068;-1166281 -26 6985067;2768701 -26 6984876;\
    -10581145 -26 6984875;-2288605 -24 6984873;1217015 -24 6984869;-380477 -25 6984780;-289158\
    5 -26 6984779;-4675917 -25 6984777;-635999 -24 6984775;-56329 -25 6984773;116977 -25 69847\
    70;-45909 -25 6984716;-3254569 -26 6984715;356465 -25 6984709;-184791 -26 6984706;300537 -\
    25 6984704;-1226061 -26 6983849;-5350115 -25 6983845;446695 -23 6983753;-1122943 -25 69837\
    51;3933543 -26 6983749;-1124399 -25 6983746;-1787117 -26 6814955;-1787193 -26 6814952;-268\
    2759 -25 6814951;-756805 -24 6814919;-1629623 -26 6814918;953391 -26 6814855;381049 -26 68\
    14854;-2402583 -25 6814853;-11674021 -26 6814852;-603719 -26 6814792;477393 -26 6814791;-2\
    36039 -26 6814790;209657 -26 6814788;-716463 -26 6814787;-2747269 -25 6814786;-107061 -25 \
    6814731;1719613 -26 6814727;-164495 -25 6814726;-2700315 -26 6814724;-835393 -24 6814722;-\
    1152901 -26 6814721;-4733009 -25 6814720;-1087704751517275019228250965803851361 6928187166\
    872959493434445777785061376 6813036;-3372213707254702813816741880547 -103 6813035;-534135 \
    -26 6812907;-146089 -25 6812904;-971911 -24 6812903;-4048011 -24 6812875;-47383 -21 681287\
    1;132735 -24 6812870;-3807499486334483503775560236856099 153335016603606628405041219722280\
    96 6812811;-94825 -21 6812807;246651 -26 6812806;-3258540476513959395541352267807451779 69\
    28187166872959493434445777785061376 6812805;-15317493 -26 6812804;-21463417518278002170052\
    966672743 141976867225561692967630759002112 6812748;-185824144911176704328031200202335027\
    9 13856374333745918986868891555570122752 6812747;-23323 -24 6812744;-26711 -25 6812743;-22\
    93875 -25 6812742;-1846547032024230919029374559395643557 138563743337459189868688915555701\
    22752 6812740;-1215991615913012700592059221590952807 1385637433374591898686889155557012275\
    2 6812739;-5030485 -25 6812738;-539519 -24 6812683;-6869 -23 6812679;-641857 -26 6812678;1\
    611145 -26 6812676;-3403501 -25 6812674;-1414431 -26 6812672;-1167267 -23 6811883;-5279501\
    44764505068629150177068091551 6928187166872959493434445777785061376 6811880;-4395524857987\
    445344760314805603 -104 6811879;391895 -26 6811847;-625889 -25 6811846;-102694847618448713\
    7823109524380145 3833375415090165710126030493057024 6811783;-3014691 -26 6811782;-15678132\
    62473573908390414206721059459 6928187166872959493434445777785061376 6811781;-2020847 -25 6\
    811780;-1845414662314836255864348205805 141976867225561692967630759002112 6811720;-2260201\
    6089608397773190274452194017 659827349225996142231851978836672512 6811719;-199705 -25 6811\
    718;-952875871297394255836881172634402981 13856374333745918986868891555570122752 6811716;-\
    49205623444777463307688387492394915 1154697861145493248905740962964176896 6811715;-252191\
    1 -25 6811714;-1918101 -26 6806796;-924641 -25 6806792;-39923 -25 6806763;-2007 -23 680676\
    0;-617973 -23 6806759;-2051875 -26 6806728;193661 -25 6806727;-340211 -24 6806726;1415497 \
    -26 6806664;1524073 -25 6806663;-863005 -26 6806662;-952095 -24 6806661;-123759 -26 680666\
    0;221705 -26 6806600;-199575 -25 6806599;-7143 -22 6806598;-1616289 -26 6806596;-3701267 -\
    26 6806594;78025 -23 6806540;7345 -24 6806539;-380897 -23 6806536;-85859 -26 6806535;-1008\
    463 -26 6806534;-69585 -21 6806532;-414481 -25 6806530;-1701375 -26 6806529;-1433765 -25 6\
    806528;-15720131 -26 6804876;804811 -23 6804844;-6802217 -26 6804843;319813 -25 6804748;-2\
    56453 -24 6804744;823971 -26 6804715;117105 -23 6804712;-3312599 -26 6804711;-270163 -25 6\
    804684;-3670963 -25 6804683;-4292539 -24 6804680;-79075 -25 6804679;-1973045 -26 6804678;1\
    7307569 -26 6804620;-601865 -26 6804619;-1060263 -23 6804616;-791819 -26 6804615;-483929 -\
    22 6804614;-61142475 -26 6804613;-5427867 -24 6804612;2230017 -25 6804556;148129 -22 68045\
    55;2420399 -26 6804552;79561 -25 6804551;-141013 -22 6804550;210893 -23 6804548;-12301431 \
    -26 6804546;-206085 -25 6804492;86733 -25 6804491;-569129 -24 6804488;22873 -26 6804487;-4\
    51085 -26 6804486;-1016303 -24 6804484;-3430843 -26 6804482;-10406151 -26 6804480;-617045 \
    -23 6803720;-1716147 -25 6803691;528719 -23 6803688;-318477 -23 6803687;19109 -20 6803655;\
    -294337 -25 6803654;3331657 -24 6803592;1326045 -26 6803591;-1157089 -25 6803590;-1244397\
    3 -25 6803589;1087801 -26 6803588;921749 -24 6803528;691197 -23 6803527;-486311 -25 680352\
    6;5526565 -26 6803524;-140607 -21 6803522;1253479 -25 6802667;-174303478679194478314129574\
    7271 -104 6802664;-438260949606071045800032810392049485 4048044438335214989893088200668217\
    344 6802663;-693769 -26 6802631;-101185 -25 6802630;-101293189777211445576804404418697 383\
    3375415090165710126030493057024 6802567;-94233 -23 6802566;-511068806314508365338036521799\
    1 -104 6802565;-1518149961740905212841346407138783285 242882666300112899393585292040093040\
    64 6802564;1477871 -25 6802443;-2119974466667138045905589759976111 21994244974199871407728\
    3992945557504 6802439;-261247 -25 6802438;16705574568801041154475491031 -98 6802436;36419 \
    -25 6802433;-511268641661289946499345105564889523 8096088876670429979786176401336434688 68\
    02432;-271951 -23 6800747;1470707 -26 6800619;-96007666045032340007556086613 -103 6800616;\
    -122346496902969220567753167598797269 2208024239091935449032593564000845824 6800615;29075\
    5 -26 6800587;-669809 -23 6800583;-2359577 -26 6800582;282197 -25 6800523;-299651693477595\
    057852423787895293 3833375415090165710126030493057024 6800519;-1918709 -25 6800518;-473568\
    3069906140821021265361437 -104 6800517;-840585531927335848046431996008095729 8096088876670\
    429979786176401336434688 6800516;-779297 -25 6800395;-14668659068888242971584160031908527 \
    219942449741998714077283992945557504 6800391;-2906365 -26 6800390;361223723566327440958914\
    79174070963 866023395859119936679305722223132672 6800388;-88134869858042450725787371338240\
    44431 48576533260022579878717058408018608128 6800384;-1265963 -26 6749416;-533773 -26 6749\
    415;184029 -22 6749319;-256439 -26 6749317;-1672773 -26 6749316;212833 -26 6749195;878221 \
    -25 6749191;1417025 -26 6749188;-405347 -25 6749186;-756845 -26 6749185;-2298385 -26 67491\
    84;-1993823479532275567943533805817 -104 6741260;-2650109168130596498672468026083 -103 674\
    1256;57263 -24 6741227;411353 -26 6741224;-818467 -25 6741223;-277769035590181767624804984\
    8020661 7666750830180331420252060986114048 6741128;6289543 -26 6741127;-10693331 -26 67411\
    25;-9616541 -26 6741124;31365 -25 6741064;-29523 -25 6741063;-532011 -25 6741060;-2390287 \
    -26 6741058;-21857873256692844993699073113403 141976867225561692967630759002112 6741004;18\
    0815 -24 6741003;-2260910891692464991990095579916024417 1385637433374591898686889155557012\
    2752 6741000;386551 -24 6740999;-7648781 -25 6740996;397861 -26 6740994;-14812514198423920\
    16600604158090562407 13856374333745918986868891555570122752 6740993;-2767729 -24 6740992;-\
    5876229 -25 6739340;4072923 -26 6739212;-270399 -25 6739208;1364249 -26 6739176;-59 -19 67\
    39175;9066551 -26 6739084;-4406711 -26 6739080;2512525 -26 6739079;-25104127 -26 6739077;-\
    3193741 -26 6739076;-891289 -26 6738956;141339 -22 6738955;262565 -26 6738952;1194571 -25 \
    6738951;-95371 -24 6738948;103685 -23 6738946;-10303273 -26 6738944;-293757 -24 6737131;-4\
    65338182230774106950016039453 -104 6737128;-1342403232642255225442878707771637035 60720666\
    57502822484839632301002326016 6737127;-5060912823680653695390154150623743 1533350166036066\
    2840504121972228096 6737031;-2889201758044962297065982786389 -103 6737029;-907775868501548\
    921167782031752485959 12144133315005644969679264602004652032 6737028;-22398704007296790795\
    10454646465 141976867225561692967630759002112 6736907;-1541611487783153302573035442042250\
    5 288674465286373312226435240741044224 6736903;-25661825797770479848399372585 -98 6736900;\
    -70615780725711884556301592799426467 1154697861145493248905740962964176896 6736897;-642234\
    9720273612788192922425075756431 48576533260022579878717058408018608128 6736896;-4470503 -2\
    6 6735211;1864187 -26 6735083;1796109 -25 6735080;129943727923893945106574585425930601 809\
    6088876670429979786176401336434688 6735079;2124489 -25 6734987;-50243177340753029090751581\
    641585 3833375415090165710126030493057024 6734983;-9642773 -25 6734981;2899127424792518416\
    56712254366320117 6072066657502822484839632301002326016 6734980;-1664327 -26 6734859;11731\
    94628470288965195982106980725535 13856374333745918986868891555570122752 6734855;2002675036\
    95295816719161764996465331 866023395859119936679305722223132672 6734852;-37471513339194210\
    9689164580076309563 12144133315005644969679264602004652032 6734848;-928443 -26 4193643;856\
    5 -21 4193387;-97363 -21 4193385;-1783899 -25 4193384;-3862555 -26 4193380;-626505 -24 419\
    3379;106115 -25 4193323;24015 -19 4193320;-759293 -26 4193318;-1608937 -26 4193315;-43190\
    5 -26 4193314;33883 -26 4193313;163197 -23 4193283;699823 -26 4193281;-338031 -24 4193280;\
    -1431 -19 4192619;807529 -26 4192363;-2842447647918000030887229206051 -104 4192361;-721687\
    94486558021933468741414276567 659827349225996142231851978836672512 4192360;-19433602554722\
    1527471791897391482647 769798574096995499270493975309451264 4192356;-457871818514524316920\
    991635523859451 6072066657502822484839632301002326016 4192355;577885 -26 4192299;438439234\
    330523773238652096613 -103 4192296;-227275791401944659536173596868359071 69281871668729594\
    93434445777785061376 4192294;-969581623295614165259313941925786797 69281871668729594934344\
    45777785061376 4192291;-27703 -25 4192290;-1370911554265646125200811768041293 316253471744\
    93867108539751567720448 4192289;-2508924125544414525222968438803 -104 4062571;988381543393\
    652697343682029010195 3833375415090165710126030493057024 4062475;-205298836509535537836290\
    991658504757 1732046791718239873358611444446265344 4062473;-621846929132043770011430224080\
    6649519 48576533260022579878717058408018608128 4062472;4887256597329375855472198912249088\
    5 6928187166872959493434445777785061376 4062411;1058394124847163615782801521667932519 1385\
    6374333745918986868891555570122752 4062408;-2273130596804820774236609873921267057 48576533\
    260022579878717058408018608128 4062406;262399 -25 4062315;-1250223 -23 4062313;-2262871 -2\
    5 4062312;67205 -22 4062310;-2922347 -25 4062308;-4785665 -25 4062307;8215 -22 4062283;-19\
    793 -26 4062280;-2800789 -25 4062275;-51963 -26 4062274;98235 -26 4062251;67205 -22 406224\
    8;-248461 -24 4062246;3189943 -26 4062243;-33201 -20 4062242;-359247 -26 4062241;-520297 -\
    24 4062216;30161 -25 4062214;-107291 -25 4062211;-344017 -26 4062210;890583 -26 4062209;-1\
    904225 -26 4062208;-1232749829290391128564238538605 -104 4061547;1136655606766750255941040\
    368817523 3833375415090165710126030493057024 4061451;-684889187606120779457240100751323930\
    1 13856374333745918986868891555570122752 4061449;-4576444115386337012985031891891614607 12\
    144133315005644969679264602004652032 4061448;-223511517081810704547382615858868303 6928187\
    166872959493434445777785061376 4061387;-140637196294784637959561792593641049 2309395722290\
    986497811481925928353792 4061384;-7361596641034437412425292725773570417 485765332600225798\
    78717058408018608128 4061382;99481 -22 4061291;-6491756931030603872433014581853 -104 40612\
    89;-419805751933738537587190114365694993 4618791444581972995622963851856707584 4061288;-97\
    597609220322863304102853007 -104 4061286;-323798461593508237025606046363894281 17320467917\
    18239873358611444446265344 4061284;-638470268008166226740077717370121475 48576533260022579\
    878717058408018608128 4061283;497095 -26 4061259;-293402474173497038220001378938283 766675\
    0830180331420252060986114048 4061256;-250606072465482116817184021435054703 692818716687295\
    9493434445777785061376 4061251;-255159833198158325606626814906388811 539739258444695331985\
    7450934224289792 4061250;231945 -25 4061227;-97597609220322863304102853007 -104 4061224;-7\
    4268746921230355596336224360237547 1732046791718239873358611444446265344 4061222;563444607\
    5985753674446919532605787 109971224870999357038641996472778752 4061219;-685933 -25 4061218\
    \x3b-2061015477572124624440200379535095 126501388697975468434159006270881792 4061217;-2830\
    704361190201784391556684800931687 24288266630011289939358529204009304064 4060523;846383225\
    895042127106947164650771 3833375415090165710126030493057024 4060267;-921439 -26 4060265;58\
    0539 -26 4060264;-186673722559600039628153151347178389 17320467917182398733586114444462653\
    44 4060260;-373871108447830071311210182822382747 5397392584446953319857450934224289792 406\
    0259;80326677292470517411438446741288001 6928187166872959493434445777785061376 4060235;-19\
    8515 -23 4060232;152902267800089816391471299112168863 138563743337459189868688915555701227\
    52 4060227;-738287047799391747518373483262657573 12144133315005644969679264602004652032 40\
    60226;-1768201 -26 4060163;-432537 -25 4060162;-24421 -26 4060160;-18419454250834132163444\
    20612076862695 24288266630011289939358529204009304064 4059499;9946572892681396857043055044\
    58099 3833375415090165710126030493057024 4059243;-1623212122616296297296442151117 -104 405\
    9241;91960745025905785713230089986099759 1539597148193990998540987950618902528 4059240;-15\
    46591335279522680902985082018551663 4618791444581972995622963851856707584 4059236;-4066840\
    606242446523843326328189 -104 4059235;-192057405762633945690666158240071187 69281871668729\
    59493434445777785061376 4059211;-794600317435838542532317815352747 76667508301803314202520\
    60986114048 4059208;637169832246335403513729465269 -102 4059203;-1846756716099729327339827\
    829823211675 12144133315005644969679264602004652032 4059202;-20220389169862995723753871375\
    31 -104 4058475;3412588427147440124955553803603509 15333501660360662840504121972228096 405\
    8219;-111139 -20 4058217;-498393 -24 4058216;-163414299452643872390814037839017971 6928187\
    166872959493434445777785061376 4058212;-1085456449286654240385702694908051793 161921777533\
    40859959572352802672869376 4058211;104382936819327711397928629067 -102 4058155;-28855 -21 \
    4058152;-234551 -26 4058150;370962752740977897896651445456046483 4618791444581972995622963\
    851856707584 4058147;84735428369254331563112819937073 63250694348987734217079503135440896 \
    4058145;-40647 -26 4058115;125541 -25 4058113;30051 -24 4058112;-1196355715838922554806229\
    896533 -104 4057451;4005684680639830359344987162832821 1533350166036066284050412197222809\
    6 4057195;-4791399803680740850450043298517 -104 4057193;-271754815954243371657537996154857\
    23 659827349225996142231851978836672512 4057192;-688722602233455023964366524121014635 3464\
    093583436479746717222888892530688 4057188;-236882493319243594853200421857 -101 4057187;-18\
    9939112887584620856553269495 -103 4057131;-134009210887711659135688737405 -101 4057128;-69\
    799196282976762849171300572591117 6928187166872959493434445777785061376 4057126;1589864150\
    10200137542557449427 -101 4057123;-1429862930532152569976567630621 -104 4057121;-857331 -2\
    6 3997035;-500065 -26 3996937;-1841853 -26 3996936;125359 -25 3996779;1568361 -26 3996777;\
    2147955 -26 3996776;-2041575 -26 3996772;-1639039 -24 3996771;17445 -26 3996715;-322693 -2\
    6 3996712;-164921 -26 3996707;-1692959 -26 3996706;-199297 -26 3996705;-1844583 -26 399668\
    0;-742425 -25 3996675;45685 -26 3996673;-504245 -25 3996672;-14007 -23 3996011;-3505586631\
    3789227363267752160374427 1539597148193990998540987950618902528 3995913;-98962243407475926\
    6639519552483 -103 3995912;784167 -26 3995755;612120470247380746599798830829 -101 3995753;\
    188393870401325110830579695915233747 1539597148193990998540987950618902528 3995752;409365 \
    -25 3995748;-529936810962955754607408927666714727 12144133315005644969679264602004652032 3\
    995747;95775 -24 3995691"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "933286384975372642760583515719313 7666750830180331420252060986114\
    048 3995688;-94036567890757955523636608734615723 13856374333745918986868891555570122752 39\
    95683;-329115 -24 3995682;2663974282109954970630398365597813793 48576533260022579878717058\
    408018608128 3995681;-2893970731562897123091195698303806823 242882666300112899393585292040\
    09304064 3992939;-444121 -26 3992841;-2579 -23 3992840;2844595157152997844008614346165813 \
    15333501660360662840504121972228096 3992683;210097 -25 3992681;846433 -25 3992680;-1008254\
    47987521551653329974318210419 6928187166872959493434445777785061376 3992676;-1352475469380\
    221601308825652928362167 48576533260022579878717058408018608128 3992675;254807150680420540\
    301721751437 -103 3992619;-472755 -24 3992616;339082088083828876960710020223142129 1385637\
    4333745918986868891555570122752 3992611;-62431735580792347766680459806676997 6939504751431\
    797125531008344002658304 3992609;-1189807 -26 3992584;-43391 -23 3992579;-118843 -24 39925\
    77;-180303 -25 3992576"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 4073).take 448) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows).drop 489).take 448 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 489 448
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 12188).take 86) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows.drop 412).take 86 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 412
    86 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 534 7981747608786846350519699755861473254365779908187477
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 4073).take 448)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 12188).take 86) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice029



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-190521179545610855504405962557973783\
    1 24288266630011289939358529204009304064 3991915;-634319966166968333419605503149252541 138\
    56374333745918986868891555570122752 3991817;-6476239 -26 3991816;3437691410645388078398047\
    705395125 15333501660360662840504121972228096 3991659;7053075 -26 3991657;1884865552138515\
    71174687228287119827 1539597148193990998540987950618902528 3991656;-73069 -20 3991652;-116\
    9777307177485415148154955908539573 48576533260022579878717058408018608128 3991651;-238059 \
    -24 3991595;432088541713031138448267079304849 7666750830180331420252060986114048 3991592;1\
    212002194107842200448081252443989845 13856374333745918986868891555570122752 3991587;280227\
    42290944821331167412626821039 6939504751431797125531008344002658304 3991585;-2673273 -26 3\
    145067;-1110693 -25 3144969;-896945 -24 3144968;-2155341 -26 3144904;-1256571 -26 3144903;\
    -1450961 -25 3144902;-654333 -26 3144875;-2153081 -23 3144872;25871 -24 3144870;-879041 -2\
    4 3144869;-43565 -22 3144811;-3673657 -26 3144809;-3367187 -25 3144808;-2084711 -26 314480\
    6;-9119283 -25 3144805;-1658397 -26 3144804;-2218895 -23 3144803;-277851 -25 3144747;-2990\
    229 -25 3144744;-751831 -25 3144743;-3301027 -26 3144742;-6332273 -26 3144741;-3512447 -2\
    5 3144739;-117177 -22 3144738;-5540319 -25 3144737;-6605 -22 3144715;-342471 -24 3144712;-\
    376391 -25 3144710;278783 -24 3144709;-8324235 -26 3144707;-1380197 -25 3144705;-927759 -2\
    4 3144704;-860005 -25 3144043;-846935 -26 3143947;-123847879778137090867805896773812699 69\
    28187166872959493434445777785061376 3143945;-583788000934585126463065166819 -102 3143944;-\
    1047657 -26 3143883;-91638917398442304603180337201827595 197948204767798842669555593651001\
    7536 3143880;-4569013 -25 3143879;-879252795794404436991485023203 -103 3143878;304421 -26 \
    3143851;-320461243792914220200650198971 -102 3143848;2114915153028353687610781175982683 15\
    333501660360662840504121972228096 3143846;-7529992817299681645624755750816163451 242882666\
    30011289939358529204009304064 3143845;37835 -23 3143787;-549034100549991038885684320613 -1\
    04 3143785;-916265932170838897994025670345 -103 3143784;1396494149964745439513782511259 -1\
    04 3143782;21080579410499702001462176648842223 2309395722290986497811481925928353792 31437\
    81;-949724041386488338777599703279723111 6928187166872959493434445777785061376 3143780;-32\
    51820941906563877674807080222768655 24288266630011289939358529204009304064 3143779;-25871\
    9 -26 3143723;-15405479226509189830508051779523 141976867225561692967630759002112 3143720;\
    -3258937 -26 3143719;-901279483247986147429780559561 -104 3143718;-26795982479498951155907\
    611317827113 866023395859119936679305722223132672 3143717;-9319670479616595044025986394708\
    95719 3464093583436479746717222888892530688 3143715;-1960663 -24 3143714;-9060262329287508\
    5528095386039753647 3469752375715898562765504172001329152 3143713;-57691633867064114974332\
    38489935353049 24288266630011289939358529204009304064 3140971;-3112875 -26 3140875;-154581\
    3 -25 3140873;-311701 -25 3140872;-2762677 -26 3140843;-1918371 -26 3140840;-3746399 -26 3\
    140839;-1008703 -25 3140811;-1995323 -25 3140808;-254151 -26 3140807;-1777 -24 3140806;509\
    259335465435504232843580856029 5111167220120220946834707324076032 3140779;-4555987 -24 314\
    0776;-428045 -23 3140775;-361233 -23 3140774;-5234542797383757455908745628809895371 242882\
    66630011289939358529204009304064 3140773;467272116584683841412296360574227 191668770754508\
    2855063015246528512 3140715;-524885 -24 3140713;-3916729 -26 3140712;1521641 -26 3140711;-\
    1389743 -26 3140710;-216584663502550970527611969178833461 86602339585911993667930572222313\
    2672 3140709;-184604540357825829345058076679344693 1732046791718239873358611444446265344 3\
    140708;-5209540924413749743146342218654006959 24288266630011289939358529204009304064 31407\
    07;35401034948640256980052794460766725 2309395722290986497811481925928353792 3140651;-1048\
    1959 -26 3140648;-4951865 -26 3140647;-2822711 -26 3140646;-162374150791387447073629589393\
    440409 13856374333745918986868891555570122752 3140645;20102496688163440429317599907774499\
    9 6928187166872959493434445777785061376 3140643;-371612714114048981010940373881925875 1799\
    130861482317773285816978074763264 3140641;-3010349 -26 3140619;-795845 -26 3140616;-43308\
    5 -26 3140615;-176475 -23 3140614;-512609 -26 3140613;-8125 -18 3140611;-4566927 -26 31406\
    09;-447403 -25 3140608;-3016624047418742686903195426248844633 2428826663001128993935852920\
    4009304064 3139947;-9618101 -26 3139851;-2294981 -24 3139849;-114743 -20 3139848;-479435 -\
    25 3139819;-5029763 -26 3139816;-6862457 -25 3139815;-5137011 -25 3139787;6170527845537399\
    15185863233686527519 13856374333745918986868891555570122752 3139784;-13480891 -26 3139783;\
    -954811 -23 3139782;911984937387782431670259143800669 5111167220120220946834707324076032 3\
    139755;-1532058033890254466239692656571 -102 3139752;6331153 -26 3139751;17632262720655083\
    9405633622321755 15333501660360662840504121972228096 3139750;-4193610821689531166760234935\
    20225909 506005554791901873736636025083527168 3139749;868148047015690848197721821058419 19\
    16687707545082855063015246528512 3139691;-5776352256542934520194515062989 -104 3139689;-82\
    9462036007959486677185468105 -103 3139688;-991825 -22 3139687;-477198545031929280791014066\
    1965 -104 3139686;-253819268409581811282959328490418933 6928187166872959493434445777785061\
    376 3139685;-351553286628280115836122098075386297 866023395859119936679305722223132672 313\
    9684;-43938143959585237846391850954926275 253002777395950936868318012541763584 3139683;-31\
    5185583374241775540968068510249039 2309395722290986497811481925928353792 3139627;-48129409\
    743257572261013314818971 141976867225561692967630759002112 3139624;-5674821 -26 3139623;-1\
    584747810987301076950972896969 -104 3139622;350780367593434632715948182260566771 692818716\
    6872959493434445777785061376 3139621;-23076718909193189105275978809964939 8660233958591199\
    36679305722223132672 3139619;-426505028196915764954361595092219335 15180166643757056212099\
    08075250581504 3139617;-707357 -25 3138923;-1007029 -26 3138827;72583 -24 3138825;-150964\
    5 -26 3138824;-298177 -24 3138763;96285 -25 3138760;-5041713 -26 3138759;-876351 -26 31387\
    58;-1204721 -24 3138731;-907965 -26 3138728;20503 -23 3138726;-3468665 -26 3138725;-213103\
    3 -25 3138667;175817 -23 3138665;-195953 -23 3138664;-1627931 -26 3138662;-235677 -26 3138\
    661;-483719 -24 3138660;-1626879 -26 3138659;-2164819 -26 3138571;-277533 -24 3138568;-293\
    673 -25 3138566;-2134621 -25 3138565;-151553 -26 3138563;-2580363 -26 3138560;-550355 -26 \
    3137899;-1373639 -26 3137803;-796615 -26 3137801;-998121 -25 3137800;38999 -25 3137739;-74\
    58693 -25 3137736;-3458623 -23 3137735;-5292737 -26 3137734;-761027 -25 3137707;12508111 -\
    25 3137704;4512965 -23 3137702;-1587741 -23 3137701;1344241 -26 3137643;186609 -23 3137641\
    \x3b679733 -26 3137640;-18753507 -26 3137638;8602817 -25 3137637;-3317239 -26 3137636;-722\
    7683 -26 3137635;-166159 -25 3128683;-1826003 -26 3128491;-7139391 -25 3128489;-960629 -2\
    4 3128485;-10021 -20 3128427;-62663 -22 3128425;-130419 -22 3128424;-5113801 -26 3128421;-\
    328699 -25 3128419;306123 -25 3128363;-1249391 -26 3128361;572595 -26 3128360;-249641 -26 \
    3128359;-660053 -25 3128358;-698141 -24 3128357;-900757 -24 3128355;-2127067 -26 3128354;-\
    788781 -25 3128353;-580383 -26 3128331;-380245 -23 3128325;551 -17 3128323;-825225 -26 312\
    8321;-1947787 -25 3128320;-1060451 -26 3127659;77349 -22 3127467;-1898611 -22 3127465;-564\
    82115 -26 3127461;-36841 -24 3127403;-30124739 -26 3127401;-151807 -24 3127400;-10659061 -\
    25 3127397;-10679601 -26 3127395;-504331 -25 3127339;-20203201 -25 3127337;-16878139 -25 3\
    127336;-9751001 -26 3127335;-24052747 -26 3127334;-23610871 -26 3127333;-37623677 -26 3127\
    331;-21699659 -26 3127330;-9558921 -25 3127329;-1336617 -24 3013995;726635 -25 3013899;-13\
    79845 -24 3013897;-5413299 -26 3013896;-584471 -25 3013835;-59645 -24 3013832;-230209 -25 \
    3013830;-2136681 -26 3013803;-20770317 -26 3013800;-2427621 -26 3013798;-1014147 -24 30137\
    97;-133713 -25 3013739;-2068489 -25 3013737;3180405 -26 3013736;-525693 -26 3013734;-17352\
    079 -26 3013733;-3855225 -26 3013732;-11897927 -26 3013731;1078235 -26 3013707;72067 -24 3\
    013704;-4401879 -26 3013702;-635341 -23 3013701;-2237037 -26 3013699;-2230073 -26 3013698;\
    -1321205 -26 3013675;-1289939 -25 3013672;510551 -25 3013670;-394037 -26 3013669;221241 -2\
    2 3013667;-4944989 -26 3013666;-8510531 -26 3013665;1114289 -26 3013643;-596195 -26 301364\
    0;-14635 -20 3013638;-2108349 -26 3013637;-60349 -20 3013635;-1294949 -24 3013634;-168719 \
    -25 3013633;-1679371 -24 3013632;-2094439 -26 3012971;1348243 -25 3012875;-239483412208246\
    9987955720149064154781 6928187166872959493434445777785061376 3012873;-16463627982724997216\
    60710039593 -103 3012872;500947 -23 3012811;593109168949736462834154264864338165 197948204\
    7677988426695555936510017536 3012808;-26834213565123495560814662627 -103 3012806;-798945 -\
    26 3012779;3142007927528363085066833205665 -103 3012776;342509848106905706330041393611233\
    9 15333501660360662840504121972228096 3012774;23287374172133994824065344601969505 22080242\
    39091935449032593564000845824 3012773;-1066883 -26 3012715;689810932429360448335945874565 \
    -102 3012713;4191203127709591903157819161284688585 13856374333745918986868891555570122752 \
    3012712;502907358408146624543179306733 -101 3012710;570366835250235305544972055373283163 1\
    3856374333745918986868891555570122752 3012709;-362334230237738444828888877248776429 692818\
    7166872959493434445777785061376 3012708;-113543 -25 3012707;2116979 -26 3012683;-489029483\
    672391488606065682015 -103 3012680;571573 -23 3012678;-41853030054875486694036076858496272\
    7 1539597148193990998540987950618902528 3012677;-199541644854020599853684078878640057 1732\
    046791718239873358611444446265344 3012675;1184730742196568908539131755966714321 2428826663\
    0011289939358529204009304064 3012674;1304611 -26 3012651;3527133703897049063421161483451 1\
    7747108403195211620953844875264 3012648;599929 -23 3012646;-404354589706298165961900262197\
    675613 13856374333745918986868891555570122752 3012645;9136733 -26 3012643;-842189 -24 3012\
    642;-268140959875584272714251494490565761 16192177753340859959572352802672869376 3012641;-\
    4157249908658840754982066782964472231 12144133315005644969679264602004652032 3011947;12429\
    3 -24 3011851;-2289979 -26 3011849;-2271127 -26 3011848;-461599 -24 3011787;-62201 -26 301\
    1784;-2848625 -26 3011782;1180450501668461440194349577328349 51111672201202209468347073240\
    76032 3011755;-775855 -26 3011752;-1432599 -25 3011750;-1882386897517903262473245770302183\
    9 8096088876670429979786176401336434688 3011749;408796529130197684000635696168211 19166877\
    07545082855063015246528512 3011691;155609 -24 3011689;4527827 -26 3011688;3306387 -25 3011\
    686;-101363554080326475751369248408288149 866023395859119936679305722223132672 3011685;-13\
    9526925685477321980281933991721877 1732046791718239873358611444446265344 3011684;-22542751\
    1863742601268388723796003995 2698696292223476659928725467112144896 3011683;162691529192492\
    996979180829598544961 2309395722290986497811481925928353792 3011659;-1094915 -24 3011656;-\
    139505 -21 3011654;-431491488545367274325378488202728033 138563743337459189868688915555701\
    22752 3011653;82349602008181212903650176471100831 6928187166872959493434445777785061376 30\
    11651;-700508151362472363091460931422599639 8096088876670429979786176401336434688 3011650;\
    2797265 -25 3011595;1475561 -25 3011592;3979997 -26 3011590;-237315 -25 3011589;4740837 -2\
    6 3011587;-659369 -25 3011586;-22841 -25 3011584;-1893430838622192719835631480983912935 12\
    144133315005644969679264602004652032 3010923;208311 -21 3010827;-9516892605973004122643593\
    99651575967 3464093583436479746717222888892530688 3010825;4094341 -26 3010824;1717765 -26 \
    3010763;9595427 -26 3010760;-3506099 -24 3010758;484632105810944098806446358394717 5111167\
    220120220946834707324076032 3010731;-227746173233825136546571262385299 5111167220120220946\
    834707324076032 3010728;-6959827 -25 3010726;-5688195966373787898146085427466608303 121441\
    33315005644969679264602004652032 3010725;528058629594817908014057694729587 191668770754508\
    2855063015246528512 3010667;701217642316723707250053745699 -101 3010665;354892915210810866\
    3511128870912066029 13856374333745918986868891555570122752 3010664;10945041 -26 3010662;-1\
    18661731669018420416584682697517857 1539597148193990998540987950618902528 3010661;-6286380\
    5008618834488944875782464345 2309395722290986497811481925928353792 3010660;-91425100787067\
    1342074299645853564373 24288266630011289939358529204009304064 3010659;-2246953186425967692\
    47921580840615443 2309395722290986497811481925928353792 3010635;55979939796781891734365621\
    7650029 5111167220120220946834707324076032 3010632;3331089 -25 3010630;-252150441995811842\
    214046827752882993 13856374333745918986868891555570122752 3010629;-26989732555956252963885\
    9312722566427 3464093583436479746717222888892530688 3010627;-62951004279279587919082676163\
    94920725 48576533260022579878717058408018608128 3010626;-956091007526121735077305488419032\
    0345 24288266630011289939358529204009304064 3009899;-3199527 -25 3009803;-296197 -24 30098\
    01;-50277 -22 3009800;-1246687 -25 3009739;38755 -25 3009736;-373989 -26 3009734;392592318\
    32299188225365869185 -99 3009707;-26067765 -26 3009704;-5792119 -25 3009702;-2096785752739\
    90915866021572205833797 2698696292223476659928725467112144896 3009701;17051634904810730495\
    41149903883829 7666750830180331420252060986114048 3009643;-3480191 -26 3009641;-2402483 -2\
    6 3009640;418235 -26 3009638;-380256136598278595014734735342663667 34640935834364797467172\
    22888892530688 3009637;-47648020587686573354412586068703219 692818716687295949343444577778\
    5061376 3009636;-931336084547294061767471010928902481 809608887667042997978617640133643468\
    8 3009635;-46797669768441267255111984671 -102 3009579;-9749077 -26 3009576;-2927139 -26 30\
    09574;-135536117677290691028629115826370157 4618791444581972995622963851856707584 3009573;\
    143481427518988130520652718331365779 2309395722290986497811481925928353792 3009571;-174907\
    707802587020494454391271450637 8096088876670429979786176401336434688 3009569;-936501 -26 3\
    009547;-209729 -25 3009544;-254299 -26 3009542;2036377 -26 3009541;-2722439 -26 3009539;-3\
    57967 -26 3009537;-301609 -26 3009536;-3422894234829759882100890654655235929 2428826663001\
    1289939358529204009304064 3008875;-4327447 -26 3008779;1317119 -25 3008777;-152675 -22 300\
    8776;-7437937 -26 3008715;461588281331046118226179384089042463 138563743337459189868688915\
    55570122752 3008712;-2745937 -25 3008710;16830515 -26 3008683;5679943 -26 3008680;-1234948\
    75030456626960204909505837 15333501660360662840504121972228096 3008678;-114487630478184934\
    1876830175932157755 6072066657502822484839632301002326016 3008677;187190201127528397212814\
    4260886453 7666750830180331420252060986114048 3008619;1457613 -26 3008617;-12289471 -26 30\
    08616;-7544857 -26 3008614;-20949712525417257625361357997 -97 3008613;-4745596127616325659\
    4461662381 -98 3008612;-6896158550420456272248655260994375765 2428826663001128993935852920\
    4009304064 3008611;-906032000587233286004488092389 -103 3008555;-8343672477573585030945497\
    6591 277298568799925181577403826176 3008552;-846529 -22 3008550;-7116812667465269181598095\
    90693081749 13856374333745918986868891555570122752 3008549;-116205951159295013445898715495\
    566727 866023395859119936679305722223132672 3008547;-529367557761179663196482219625069703 \
    2698696292223476659928725467112144896 3008545;-199285 -24 3007851;-1301261 -26 3007755;215\
    155 -26 3007753;84201 -24 3007752;-2347911 -25 3007691;-268275 -26 3007688;-2378489 -26 30\
    07686;-2935425 -26 3007659;-393647 -23 3007656;-530749 -26 3007654;-872247 -24 3007653;-59\
    5137 -25 3007595;22697 -24 3007593;-752245 -26 3007592;-114513 -24 3007590;-799405 -24 300\
    7589;-89795 -23 3007588;1505913 -26 3007587;-484179 -24 3007499;-3433683 -26 3007496;-2421\
    127 -26 3007494;-882043 -25 3007493;-2856093 -26 3007491;-2352921 -26 3007488;-790317 -24 \
    3006827;1079071 -25 3006731;933591 -24 3006729;3191721 -26 3006728;-5062887 -26 3006667;34\
    60705 -26 3006664;6260733 -26 3006662;-5679109 -25 3006635;11529411 -26 3006632;16698899 -\
    26 3006630;1204715 -26 3006629;4338989 -26 3006571;5565935 -25 3006569;10319667 -26 300656\
    8;1794835 -24 3006566;18821413 -26 3006565;580587 -24 3006564;-2158007 -26 3006563;-205130\
    7 -26 2997611;-1665931 -24 2997547;-9662905 -26 2997545;-152855 -24 2997515;-10655271 -26 \
    2997513;-5039421 -26 2997512;-2078233 -26 2997451;-287275 -22 2997449;-4641169 -26 2997448\
    \x3b-195965 -25 2997446;-850385 -23 2997419;-29528093 -26 2997417;-2285611 -26 2997416;-87\
    56811 -26 2997414;-3092547 -25 2997413;-1758129 -26 2997355;685677 -26 2997353;-2948143 -2\
    6 2997352;-1698739 -26 2997350;-2020059 -25 2997349;-2575077 -26 2997347;615665 -26 299732\
    3;366831 -26 2997321;269665 -23 2997320;-1271155 -24 2997318;-2251261 -25 2997317;-50901 -\
    25 2997315;-2835893 -26 2997314;-1499389 -26 2997291;249197 -26 2997289;550451 -26 2997288\
    \x3b-1204723 -26 2997286;-59327 -26 2997285;-99995 -24 2997283;-942495 -26 2997282;-26603\
    7 -26 2997281;-646235 -24 2997259;-966981 -26 2997257;-503683 -24 2997256;-4094705 -26 299\
    7254;1831003 -26 2997253;21757 -26 2997251;1614137 -26 2997250;-293299 -25 2997249;-264451\
    9 -25 2997248;-3217799 -26 2996587;-1662005 -24 2996523;-38180565 -26 2996521;4523761 -25 \
    2996491;-1328287 -25 2996489;-1122451 -22 2996488;966503 -25 2996427;-25135805 -26 2996425\
    \x3b-12031139 -26 2996424;-22296877 -26 2996422;-1615391 -24 2996395;-11269649 -24 2996393\
    \x3b-44898607 -26 2996392;-28157055 -25 2996390;-5788657 -23 2996389;-5205859 -26 2996331;\
    279011 -23 2996329;5201851 -25 2996328;-12955461 -25 2996326"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 4521).take 421) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows).drop 425).take 421 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 425 421 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 12274).take 456) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows).drop 498).take 456 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 498 456
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 877
    (certificateNumeral% "119143296620609558804957661592677320736632994844344945374797484896768\
    0503830231224411097090395011869088781029710351774434945665782562932074873727238484854412\
    4056590023726149095952378459926367582357565783937796844557353678230807343775229207754114\
    0824660169196895269507769657350501241129237041956237518009532416")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 4521).take 421)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 12274).take 456) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice030



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3960345 -23 2996325;-6083845 -25 299\
    6323;-438485 -26 2996299;-2646293 -26 2996297;-9486795 -26 2996296;-1786487 -26 2996294;-3\
    2853333 -25 2996293;-2235733 -25 2996291;-3135215 -25 2996290;-5475003 -26 2996267;-222180\
    03 -26 2996265;-7271907 -25 2996264;-34783111 -26 2996262;-33815925 -26 2996261;-3811423 -\
    24 2996259;-10605213 -26 2996258;-20770581 -26 2996257;-1577069 -23 2995563;8403417 -26 29\
    95371;-8693 -26 2995369;-865779 -24 2995365;-566781 -25 2995307;6592281 -26 2995305;83544\
    3 -26 2995304;-3011389 -26 2995301;-4815945 -26 2995299;-3391089 -26 2995275;-1072117 -23 \
    2995273;1856201 -26 2995272;-8445395 -26 2995270;-17823211 -26 2995269;-3698685 -26 299526\
    7;-83455 -19 2995266;2644263 -26 2995211;-490541 -24 2995205;2397599 -25 2995203;-3727049 \
    -25 2995202;-4432505 -26 2995200;131863 -24 2994539;1916335 -25 2994347;9390609 -26 299434\
    5;771 -18 2994341;-1656005 -25 2994283;6558947 -25 2994281;3331821 -26 2994280;-586137 -2\
    6 2994277;-12293447 -26 2994275;-2276283 -26 2994251;-1186749 -24 2994249;-2442585 -26 299\
    4248;1321247 -24 2994246;-12692665 -25 2994245;-5658439 -25 2994243;-3695515 -25 2994242;-\
    13097351 -26 2993515;-7845229 -26 2993323;-6542305 -25 2993321;-2924389 -25 2993317;-24966\
    89 -26 2993259;-2821407 -26 2993257;-3056799 -26 2993256;-2934585 -25 2993253;38033 -25 29\
    93251;-2771705 -25 2993195;-7631267 -26 2993193;-3105733 -26 2993192;-2074605 -26 2993190;\
    -4316625 -26 2993189;-1522319 -26 2993187;-284885 -25 2993185;-680677 -26 2993163;1863087 \
    -26 2993157;342979 -26 2993155;1124215 -26 2993153;-121449 -25 2993152;-6483113 -26 299249\
    1;-52005 -23 2992299;-22866729 -25 2992297;-587787 -22 2992293;-3807587 -24 2992235;-18364\
    23 -23 2992233;-14604919 -26 2992232;-22535755 -26 2992229;-3462669 -26 2992227;-3510299 -\
    25 2992171;-18314283 -25 2992169;-8850485 -24 2992168;-22801575 -26 2992166;-8532877 -24 2\
    992165;-24831251 -26 2992163;-23189759 -26 2992161;-4845953 -26 2948459;-242281 -23 294836\
    3;-809047 -24 2948361;38855 -25 2948360;-902203 -26 2948267;-1680839 -26 2948264;-2115939 \
    -24 2948261;-925605 -26 2948203;-85925 -25 2948201;1057751 -26 2948200;-7965979 -26 294819\
    7;-309765 -22 2948196;-6957631 -26 2948195;-2227409 -26 2948139;-509773 -26 2948136;374533\
    1 -26 2948133;2611625 -25 2948131;-9107055 -26 2948130;-13063223 -26 2948129;120879 -26 29\
    48107;-61969 -26 2948104;-1956479 -25 2948101;-1913447 -24 2948099;-1296383 -25 2948097;-6\
    073165 -26 2948096;-732225 -26 2947435;-652217 -26 2947339;-294641924645674040045029092581\
    7 -103 2947337;-1945449707246426962170885736547 -103 2947336;-1558047 -25 2947243;-3979382\
    05615871016613041120816757 5111167220120220946834707324076032 2947240;-10080007 -26 294723\
    7;560311 -25 2947179;-139824262672643520319459543451 -102 2947177;162468693422494970586639\
    60248151553 659827349225996142231851978836672512 2947176;-2707437 -24 2947173;-41202496712\
    0628112120811063722608877 6928187166872959493434445777785061376 2947172;-12350043 -26 2947\
    171;1205933 -26 2947115;-567760924944891431793096145317493 5111167220120220946834707324076\
    032 2947112;-2614972341013401154341037958431456723 13856374333745918986868891555570122752 \
    2947109;-2431634185253317031357267294448008483 13856374333745918986868891555570122752 2947\
    107;-6261925 -26 2947106;1266378122397553042785387342690996689 242882666300112899393585292\
    04009304064 2947105;-3523629557238840195040059142547360423 1214413331500564496967926460200\
    4652032 2944363;-424551 -24 2944267;-123079 -25 2944265;427363 -25 2944264;372026412290094\
    57734801261185 -99 2944171;-585037 -24 2944168;-1151640362603383185699426292756027855 2428\
    8266630011289939358529204009304064 2944165;781708684592436075720758853963317 7666750830180\
    331420252060986114048 2944107;212251 -24 2944105;1275399 -26 2944104;-33879071598167591795\
    6394585152691571 3464093583436479746717222888892530688 2944101;-27780455096863162894988186\
    6134363507 6928187166872959493434445777785061376 2944100;-15203652089660816331467884180887\
    77399 24288266630011289939358529204009304064 2944099;727021216191298741784573963943 -103 2\
    944043;744257 -25 2944040;-201548859276934607928065424571299599 13856374333745918986868891\
    555570122752 2944037;105232455924323327938854504183564529 69281871668729594934344457777850\
    61376 2944035;-143943046912624843191961313677465237 1799130861482317773285816978074763264 \
    2944033;-596305 -25 2944011;-187863 -26 2944008;-597533 -25 2944005;-2224399 -25 2944003;-\
    634317 -25 2944001;-450875 -24 2944000;-2267764375418534451076483956395864807 121441333150\
    05644969679264602004652032 2943339;-3288397 -25 2943243;-4326903 -25 2943241;12293105 -26 \
    2943240;93385 -21 2943147;3300849 -25 2943144;-909605 -26 2943141;143655857111829558575206\
    1669568437 7666750830180331420252060986114048 2943083;8347653 -25 2943081;3091962675854600\
    003555390830613056825 13856374333745918986868891555570122752 2943080;1421479 -25 2943077;3\
    38681385688167222026592835891325 494870511919497106673888984127504384 2943076;256353937749\
    178862621062031139984461 8096088876670429979786176401336434688 2943075;-1773797 -26 294301\
    9;-10702005 -26 2943016;-565330875962366391617660000915373523 1385637433374591898686889155\
    5570122752 2943013;-264737852128615652107985585231904035 138563743337459189868688915555701\
    22752 2943011;2409200871959741083312910571853282079 2428826663001128993935852920400930406\
    4 2943009;-882193 -26 2932075;-2149479 -26 2932011;753791 -26 2932009;-128891 -22 2931979;\
    -5098719 -26 2931977;-542481 -25 2931976;-512277 -25 2931883;612195 -26 2931881;-321321 -2\
    5 2931880;-6382943 -26 2931877;-227717 -26 2931819;-289075 -25 2931817;-3427399 -26 293181\
    6;-1950619 -26 2931813;-220769 -24 2931811;-170731 -23 2931755;2752489 -26 2931753;-32020\
    7 -25 2931752;1620565 -26 2931749;-16249 -21 2931747;1088535 -26 2931746;-285237 -25 29317\
    45;-8333 -23 2931723;-624265 -26 2931721;-78151 -25 2931720;-3507265 -26 2931717;319363 -2\
    4 2931715;-582599 -26 2931713;-421225 -24 2931712;25353 -24 2931051;393971 -25 2930987;-50\
    28969 -24 2930985;257081 -25 2930955;2563631 -25 2930953;-11675893 -25 2930952;-1400453 -2\
    5 2930859;111531 -19 2930857;-172875 -20 2930856;-8714265 -26 2930853;-1597337 -26 2930795\
    \x3b3569603 -26 2930793;-5416333 -25 2930792;-4946421 -25 2930789;-16066215 -26 2930787;14\
    23509 -26 2930731;1794361 -25 2930729;-254127 -21 2930728;-4442545 -23 2930725;-7423191 -2\
    5 2930723;-17483071 -26 2930722;14095 -18 2930721;-4786457 -26 2927979;-6545341 -24 292791\
    5;165443 -26 2927913;-608869 -24 2927883;-1681281 -25 2927881;580719 -25 2927880;-5969345 \
    -26 2927787;-2356563 -24 2927785;-1426153 -26 2927784;82809 -25 2927781;-683497 -24 292772\
    3;3674353 -26 2927721;-278055 -25 2927720;-1887625 -26 2927717;1504909 -26 2927715;-896726\
    5 -26 2927659;-406131 -22 2927657;-116321 -22 2927656;-3814129 -26 2927653;-1067321 -26 29\
    27651;-4041977 -26 2927649;-1235967 -23 2927627;-2061445 -25 2927625;856403 -26 2927624;-7\
    005827 -26 2927621;-275043 -24 2927619;-1310979 -25 2927617;-2575619 -26 2927616;1095927 -\
    25 2926955;-1106391 -25 2926891;111413 -22 2926889;9903727 -26 2926859;1546537 -26 2926857\
    \x3b63459 -25 2926856;-2480115 -26 2926763;9458395 -26 2926761;1043127 -24 2926760;-106319\
    9 -26 2926757;771159 -23 2926699;-76427 -22 2926697;6486179 -26 2926696;8401305 -26 292669\
    3;544559 -23 2926691;128243 -26 2926635;-7976281 -26 2926633;-2138563 -26 2926632;-754577\
    3 -26 2926629;-734163 -24 2926627;8886413 -26 2926625;-3977601 -26 2620779;-1556349 -26 26\
    20680;-873597 -24 2620619;-927017 -24 2620616;-261743 -23 2620615;-4310857 -26 2620614;351\
    15 -25 2620555;-1026789 -25 2620552;409347 -25 2620550;-8014989 -26 2620549;-13673617 -26 \
    2620548;-20611 -22 2620523;-686625 -26 2620520;-2436727 -26 2620518;-2436227 -26 2620516;-\
    4362263 -26 2620515;-104845 -24 2620459;-154721 -23 2620456;-1085899 -26 2620455;-233709 -\
    24 2620454;-3432795 -26 2620452;-708655 -25 2620451;-267161 -23 2620450;-793593 -22 262044\
    9;101703 -25 2620427;77881 -23 2620424;187713 -24 2620422;-1087879 -24 2620420;-2664179 -2\
    6 2620419;-803229 -25 2620417;-7303741 -26 2620416;-356403 -24 2619755;10999 -26 2619659;-\
    6242769810082037252503294478435 -104 2619656;-831101 -25 2619595;-131239335027548791924074\
    6221848813153 3464093583436479746717222888892530688 2619592;-7026893 -25 2619591;-28643450\
    28244689260323205210851 -103 2619590;-1432211 -26 2619531;-770372967149019767573389534815 \
    -103 2619528;-2314523518016765037228181551903523 15333501660360662840504121972228096 26195\
    26;-1620637325299936225690321659441965699 3464093583436479746717222888892530688 2619525;-7\
    387141 -26 2619524;-1215419 -26 2619499;-564593796422453344903414680527 -103 2619496;-1093\
    778073020609448846407872853 -103 2619494;-150319914973596442355186236400992421 13856374333\
    745918986868891555570122752 2619492;-862351 -26 2619491;-157377 -24 2619435;-2628829244817\
    0230635359827454311 141976867225561692967630759002112 2619432;-3096965 -25 2619431;-157184\
    7580816391347362550419209150471 13856374333745918986868891555570122752 2619430;-1479773682\
    455969776947062127807561893 13856374333745918986868891555570122752 2619428;-10905290019467\
    37154863372592406396309 6928187166872959493434445777785061376 2619427;-5553067 -26 2619426\
    \x3b-781357 -24 2619425;-2230894102780409002324236314682904825 121441333150056449696792646\
    02004652032 2616683;-23459 -20 2616587;-2517293 -25 2616584;-537763 -22 2616555;-2385911 -\
    26 2616552;-4145641 -26 2616551;-300219 -23 2616523;-392319 -24 2616520;-3015777 -26 26165\
    19;-143053 -22 2616518;470925617872450632277969519040221 255558361006011047341735366203801\
    6 2616459;-1654245 -26 2616456;-1251921 -26 2616455;-127721 -23 2616454;-32753153285675352\
    1405077911103214133 1732046791718239873358611444446265344 2616453;-19748880531580541630500\
    11532089040331 12144133315005644969679264602004652032 2616452;5033618730733891681752135314\
    5619 3833375415090165710126030493057024 2616427;-2505113 -26 2616424;-750419 -24 2616423;-\
    187387 -24 2616422;-97532330927935131576780111764918837 8660233958591199366793057222231326\
    72 2616420;-7137135053979720639512508748611436207 48576533260022579878717058408018608128 2\
    616419;78023889564614237056058034004328965 2309395722290986497811481925928353792 2616363;-\
    985803 -25 2616360;-1801385 -25 2616359;-967535 -26 2616358;415984516576836182113202481762\
    861415 6928187166872959493434445777785061376 2616356;936227191127447389287377038248968551 \
    13856374333745918986868891555570122752 2616355;-420922844793041662204908449496040435 23131\
    68250477265708510336114667552768 2616353;-2348617 -26 2616331;-1950175 -26 2616328;-44149\
    5 -25 2616327;-374337 -25 2616326;-393347 -25 2616324;489949 -26 2616323;-4535069 -26 2616\
    321;-1353079 -25 2616320;-826418839622976231674888524877789497 121441333150056449696792646\
    02004652032 2615659;-3559733 -26 2615563;-5326697 -24 2615560;-642223 -26 2615531;-148981 \
    -24 2615528;-6481841 -25 2615527;-11145115 -25 2615499;-4504951905118233498966418522146428\
    47 3464093583436479746717222888892530688 2615496;-4208295 -25 2615495;-3872842153099601577\
    188575493475 -104 2615494;495143763565063174258368959608669 255558361006011047341735366203\
    8016 2615435;-375100625393674489906521973480595 5111167220120220946834707324076032 2615432\
    \x3b4704159 -26 2615431;-827798024940757686147943254874609 3833375415090165710126030493057\
    024 2615430;-6636294025478227039032447257400180839 6928187166872959493434445777785061376 2\
    615429;-928004187510813576193338626597527807 3036033328751411242419816150501163008 2615428\
    \x3b243998960752014878419932845479283 3833375415090165710126030493057024 2615403;-24530852\
    6616184312613922850563068627 6928187166872959493434445777785061376 2615400;-225199 -22 261\
    5399;-834582224992859910401230107613 -102 2615398;-308198304664393145890813283773351201 15\
    39597148193990998540987950618902528 2615396;-11273078498314939168434819074623703825 485765\
    33260022579878717058408018608128 2615395;-201799595028211234750200492964311119 23093957222\
    90986497811481925928353792 2615339;-15228720051729187928795227087597 141976867225561692967\
    630759002112 2615336;-1332985 -25 2615335;-44560450903426758703413138325668577 65982734922\
    5996142231851978836672512 2615334;2155124139080644396737634602329698375 138563743337459189\
    86868891555570122752 2615332;162444285568633140793411392294763043 230939572229098649781148\
    1925928353792 2615331;-798905515326973606305694819588338317 404804443833521498989308820066\
    8217344 2615329;-1426223 -25 2614635;-12651 -20 2614539;-1905651 -25 2614536;-341867 -24 2\
    614475;-956103 -25 2614472;-241093 -20 2614471;-1194517 -25 2614470;-2313517 -26 2614411;-\
    1083741 -26 2614408;-4142691 -25 2614406;-8757889 -26 2614405;-6120043 -26 2614404;-161200\
    3 -25 2614379;-95929 -22 2614376;-1821911 -26 2614374;-24787 -21 2614372;-4176151 -26 2614\
    371;-755649 -26 2614283;-1385171 -26 2614280;-1796659 -26 2614278;-4373929 -26 2614276;-48\
    943 -22 2614275;-8225429 -26 2614272;-656525 -26 2613611;-135449 -25 2613515;-5382843 -26 \
    2613512;-444457 -26 2613451;-2599593 -26 2613448;-13465045 -26 2613447;-5482963 -26 261344\
    6;-577499 -24 2613387;3221743 -25 2613384;20108149 -26 2613382;-3115563 -23 2613381;-14517\
    1 -22 2613380;236543 -25 2613355;177749 -22 2613352;455785 -25 2613350;99503 -23 2613348;-\
    6599043 -26 2613347;-1064173 -26 2612587;36885 -26 2612491;-1217601 -24 2612488;113951 -2\
    4 2612427;-1491171 -26 2612424;-197881 -26 2612423;-365193 -23 2612422;-1105363 -26 261236\
    3;-597553 -25 2612360;190945 -23 2612358;-3376037 -26 2612357;-2809497 -26 2612356;302525 \
    -25 2612267;-89677 -22 2612264;51453 -23 2612263;-452673 -25 2612262;-447627 -25 2612260;-\
    1025021 -26 2612258;-1541983 -25 2612257;-74773 -25 2612235;-1729995 -25 2612232;-1645913 \
    -26 2612230;-17509 -23 2612228;-23629 -24 2612225;-1251567 -25 2612224;-664729 -26 2611563\
    \x3b360453 -24 2611467;-7321731 -25 2611464;87751 -26 2611403;1037405 -23 2611400;-692734\
    5 -25 2611399;-6641277 -26 2611398;-1951157 -26 2611339;1237939 -23 2611336;-1224463 -25 2\
    611334;-14715563 -25 2611333;-9969435 -26 2611332;-87265 -25 2611243;8479175 -26 2611240;-\
    2588613 -24 2611239;-3534287 -26 2611238;-296119 -25 2611236;-2564025 -25 2611234;-282169\
    7 -25 2611233;-1196701 -26 2608491;-37079 -25 2608395;-43477449959970227553684435293561036\
    9 2698696292223476659928725467112144896 2608392;2767825 -26 2608363;-204017258387038328861\
    8862112967 -103 2608360;-459760163279747357558755695704627021 4048044438335214989893088200\
    668217344 2608359;-522277 -26 2608331;-57437 -23 2608328;-350915 -25 2608327;-1882197 -26 \
    2608326;1216897 -25 2608267;-77425140649987137490030426079 -101 2608264;-61517433732287479\
    058324979832969 3833375415090165710126030493057024 2608263;1104845 -25 2608262;-4948346703\
    879495915511712182471 -103 2608261;-351351530660785823560884126698925353 17348761878579492\
    81382752086000664576 2608260;-472941 -25 2608171;276325 -26 2608168;1327265 -26 2608167;-2\
    14051 -26 2608166;-630587 -26 2608164;-33787 -25 2608161;2066077 -26 2608139;-209423161951\
    88914863728748060502979 866023395859119936679305722223132672 2608136;-23523649193479627849\
    30794777420463 219942449741998714077283992945557504 2608135;-32355 -22 2608134;61111221615\
    967001591174533039483693 866023395859119936679305722223132672 2608132;-176925 -23 2608129;\
    -162117026814661685111843362937974361 867438093928974640691376043000332288 2608128"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 4942).take 454) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows).drop 334).take 454 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 334 454 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 12730).take 455) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows).drop 442).take 455 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 442 455 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 909
    (certificateNumeral% "119846208655974618274773329541302563327254679498087907530441072407878\
    5524491150403178088531414209849659420229199135314671670737184651117835676662995085018918\
    9469093507545867889243820492853402068138476448014441862006906510895759088940945668587913\
    3010547186712358655391889694819867790637792686501193206288787098")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 4942).take 454)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 12730).take 455) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice031



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-1124375 -26 2607467;-3134003 -26 260\
    7371;-3128883 -25 2607368;318993 -25 2607339;-3828347 -26 2607336;-1505707 -26 2607335;-14\
    13091 -25 2607307;1182431 -25 2607304;-783405 -26 2607303;-4838749 -26 2607302;-647143 -2\
    4 2607243;1380591 -24 2607240;-588965 -26 2607239;1651761 -26 2607238;-6207997 -25 2607237\
    \x3b382889 -23 2607236;-27485 -23 2607147;2608107 -26 2607144;-322741 -26 2607143;2665259 \
    -26 2607142;-315605 -25 2607140;-1731935 -26 2607137;-387825 -25 2606443;-65659 -24 260634\
    7;-149500129298598244479315481100081159 1734876187857949281382752086000664576 2606344;-195\
    047 -24 2606283;-655535558715908420080049716053 -102 2606280;-4166891 -26 2606279;-1411428\
    22933885805347423108834017749 2208024239091935449032593564000845824 2606278;1351625 -26 26\
    06219;134822414280158188739932194849 -102 2606216;-163293577077992853518259472947709 38333\
    75415090165710126030493057024 2606214;-2864768209820744736998195329565 -103 2606213;-21220\
    8691052024744480889183565888795 1734876187857949281382752086000664576 2606212;-397579 -25 \
    2606091;-42174379264726963378737062188968899 866023395859119936679305722223132672 2606088;\
    -17337906289498670450908161888035503 219942449741998714077283992945557504 2606086;78504901\
    734779953768201929450078899 866023395859119936679305722223132672 2606084;-1120139696505691\
    275677136293278413235 8096088876670429979786176401336434688 2606080;60245 -25 2489611;-604\
    9077 -26 2489608;-3313073 -26 2489544;-37419 -26 2489542;-247781 -24 2489480;1523907 -26 2\
    489478;-2413375 -25 2489477;-7000485 -26 2489476;214179 -23 2489419;-322797 -25 2489416;-2\
    556273 -26 2489414;-757207 -25 2489412;-1188699 -26 2489411;-1740249 -24 2489410;505255 -2\
    5 2489355;-166735 -24 2489352;823835 -26 2489350;832909 -26 2489348;-921451 -24 2489347;-2\
    17387 -26 2489346;-234299 -24 2489345;-1207987 -23 2489344;-109036961631439165044112329287\
    40325799 24288266630011289939358529204009304064 2487659;-125009 -26 2487563;-2172983 -26 2\
    487560;-2347896998127012100861709074681 -103 2487499;635173 -26 2487496;-19891480168379569\
    27811367920355 -103 2487494;-463611655958282162950005950218427 511116722012022094683470732\
    4076032 2487435;887553 -26 2487432;-2125651691896713342735216659263157 7666750830180331420\
    252060986114048 2487430;-457527608395521089100568259118447509 1732046791718239873358611444\
    446265344 2487429;-560887186209002187122333255497129231 4048044438335214989893088200668217\
    344 2487428;71500936256139602803144605809939 3833375415090165710126030493057024 2487403;30\
    2791 -25 2487400;221667 -24 2487398;-135735947657478662558502228038204309 8660233958591199\
    36679305722223132672 2487396;-259396996532000196838500485656267931 53973925844469533198574\
    50934224289792 2487395;112618660628024225145376000978109821 346409358343647974671722288889\
    2530688 2487371;-219443 -22 2487368;-1758416054696987950542674315675 -103 2487366;23947634\
    0812359767537130858800967071 6928187166872959493434445777785061376 2487364;-27906445475180\
    4869222004831304585825 13856374333745918986868891555570122752 2487363;-1163388203473552289\
    23789856870967539 674674073055869164982181366778036224 2487362;-25746956488553251972027592\
    621371 141976867225561692967630759002112 2487307;-313233 -25 2487304;-16876325679653111674\
    81702247891483233 13856374333745918986868891555570122752 2487302;-2668507 -24 2487300;6083\
    47 -25 2487299;-1040023510501455231962382360225840533 692818716687295949343444577778506137\
    6 2487298;-831197 -23 2487296;886777 -24 2486539;-5597991304578733128935177004528570599 24\
    288266630011289939358529204009304064 2486536;1769757 -25 2486472;-13444139 -26 2486470;-94\
    645602984826607192448541788323 2555583610060110473417353662038016 2486408;-5308949 -26 248\
    6406;-3019666151203753248740262399245209825 6928187166872959493434445777785061376 2486405;\
    -1217891061335953582463801210742382255 6072066657502822484839632301002326016 2486404;-1731\
    80468941294942255464257571028499 2309395722290986497811481925928353792 2486347;22618457351\
    1337928359805546173811 3833375415090165710126030493057024 2486344;-605553 -25 2486342;-269\
    329311364698013041269758013296453 1732046791718239873358611444446265344 2486340;-129674785\
    115664916651557985653607849 6928187166872959493434445777785061376 2486339;-841992142635746\
    9627061724212057032429 24288266630011289939358529204009304064 2486338;-606701 -25 2481515;\
    -531433 -23 2481419;-2546628625740588524738523949667500537 1214413331500564496967926460200\
    4652032 2481416;-42325 -25 2481355;-1688449 -26 2481352;-1224667 -26 2481350;-2258385 -25 \
    2481291;30863685917524978353681564289 -98 2481288;-1549725 -26 2481286;4566357298348395883\
    0146973482256397 6928187166872959493434445777785061376 2481285;-20487530918711162024226914\
    6291859013 1349348146111738329964362733556072448 2481284;1667729 -26 2481227;7750313001331\
    7338446028006559285 15333501660360662840504121972228096 2481224;-375215 -26 2481222;663290\
    39914267661571401143939926029 3464093583436479746717222888892530688 2481220;-9596562268094\
    51165581132132531028305 16192177753340859959572352802672869376 2481218;51663 -23 2481195;-\
    821807 -26 2481192;-595575 -26 2481190;319581 -25 2481188;-55371 -21 2481186;-2300293 -26 \
    2481185;-1251095 -26 2481163;93210069463449537154342574561 -102 2481160;-650151 -25 248115\
    8;99571986113684903086300332950784403 2309395722290986497811481925928353792 2481156;211475\
    545120353491388157903725889939 4618791444581972995622963851856707584 2481154;-1170289 -26 \
    2481153;-250528241943584231434356703195909325 4048044438335214989893088200668217344 248115\
    2;-432273 -26 2480491;-1154409 -25 2480395;-9513841 -26 2480392;-552823 -25 2480331;42469\
    7 -24 2480328;-334163 -23 2480326;-38655 -20 2480267;531007 -26 2480264;-3262855 -25 24802\
    62;-5790573 -25 2480261;-1042747 -25 2480260;-331927 -26 2480203;68723 -25 2480200;-108854\
    1 -26 2480198;-1350865 -24 2480196;-83537 -24 2480194;-3295713 -26 2480171;-698815 -25 248\
    0168;-1373683 -25 2480166;-2836641 -25 2480164;-1106923 -26 2480162;-1782209 -24 2480161;-\
    14344681 -26 2479467;2472673 -25 2479371;-2493701910478585601390161636815080473 2428826663\
    0011289939358529204009304064 2479368;-1783305 -24 2479307;-159303128920649043706233841103\
    7 -103 2479304;-1366818221675506207131664067356523819 607206665750282248483963230100232601\
    6 2479302;-5276001 -25 2479243;1418051005946350524038928926753 -102 2479240;-4867511847434\
    073211237688240749055 15333501660360662840504121972228096 2479238;-18566454980759289851798\
    19329061 -102 2479237;-1365159318597666470312065376739624331 60720666575028224848396323010\
    02326016 2479236;-199643 -26 2479179;1099343091491567454252548654919605 153335016603606628\
    40504121972228096 2479176;-1586131 -24 2479174;-12418115232271573275070471341 -97 2479172;\
    -5716823990693377767489603541956956245 48576533260022579878717058408018608128 2479170;-123\
    70598046939824107741489215169 141976867225561692967630759002112 2479115;-18343437084445165\
    3985580956389 -103 2479112;-54176903476397248931500392343181161 28867446528637331222643524\
    0741044224 2479110;-5891445049791732319224026066293037 43301169792955996833965286111156633\
    6 2479108;-266321318276118634945698787606053367 3464093583436479746717222888892530688 2479\
    106;-636074588098707184789002607478400335 2313168250477265708510336114667552768 2479104;-6\
    78185 -24 2478443;-20315 -22 2478347;-2419103 -26 2478344;-5425 -17 2478283;-1707145 -25 2\
    478280;-1739111 -25 2478278;-620253 -26 2478219;-2286359 -24 2478216;142639 -22 2478214;-7\
    79497 -22 2478213;339381 -25 2478212;654455 -24 2478155;965453 -24 2478152;-1680667 -25 24\
    78150;267917 -22 2478148;-1282609 -24 2478146;-1627985 -26 2477323;-3533315 -26 2477320;-9\
    08531 -26 2477256;4257 -23 2477254;-866491 -24 2477192;-195371 -26 2477190;-1051029 -26 24\
    77189;-1487805 -26 2477188;1632711 -26 2477067;-1850663 -26 2477064;905095 -25 2477062;-93\
    65 -25 2477060;122879 -26 2477057;190715 -26 2477056;-1474687 -26 2475371;401015 -24 24752\
    75;-514593 -23 2475272;-1315549 -25 2475211;1972625 -25 2475208;-6067164389909062058436803\
    31566569111 8096088876670429979786176401336434688 2475206;-11529161 -26 2475147;-830643 -2\
    5 2475144;38714058398718324423047142319247 3833375415090165710126030493057024 2475142;-340\
    6797 -25 2475141;623941326837891220225166263120987637 607206665750282248483963230100232601\
    6 2475140;-2041987 -26 2475019;-1353143 -26 2475016;321367907584915688149897778233815839 1\
    3856374333745918986868891555570122752 2475014;55653485582028014681983787085611699 86602339\
    5859119936679305722223132672 2475012;-18289011379683811642730468124576827 1214413331500564\
    4969679264602004652032 2475008;-228513 -26 2424075;-3351981 -26 2424072;-513955 -25 242394\
    4;-3566515 -26 2423941;-163643 -21 2423940;-1145971 -26 2423819;-964089 -25 2423816;-22067\
    9 -26 2423812;-5679727 -26 2423811;2044191 -26 2423809;-14239123 -26 2423808;-615411 -26 2\
    415979;-36903 -23 2415883;-5041328024589777968492078035231810151 2428826663001128993935852\
    9204009304064 2415880;-78797 -24 2415755;21707673716181855165009724033 -98 2415752;-174451\
    716520375699235572518244195699 6928187166872959493434445777785061376 2415749;-954341453316\
    461645833367636029643215 12144133315005644969679264602004652032 2415748;-78221 -26 2415659\
    \x3b-426283470731372344342128993956299 15333501660360662840504121972228096 2415656;-795218\
    15151083043026691348141317491 3464093583436479746717222888892530688 2415652;-1666333 -26 2\
    415650;-2916225495415893432337413157282035383 48576533260022579878717058408018608128 24156\
    49;831051 -26 2415627;999658922609427172407544966823 -103 2415624;-43826127303890050807110\
    106171373327 6928187166872959493434445777785061376 2415620;-153097804703371626565399331970\
    545423 13856374333745918986868891555570122752 2415617;-15859310874980624559203046197019889\
    51 16192177753340859959572352802672869376 2415616;-1000209 -23 2411787;-369220701761654065\
    5793417869979153127 24288266630011289939358529204009304064 2411784;5468435 -26 2411656;-97\
    7787 -26 2411653;2266331 -26 2411652;-1406797840174798424811942453416011 15333501660360662\
    840504121972228096 2411531;-2598401 -26 2411528;-5013013 -26 2411524;-31967 -26 2411521;-8\
    204513362498330959966069853684007 257018694497473967612259568296394752 2411520;-1707271 -2\
    6 2358471;-375229 -24 2358470;-16481 -25 2358374;-1197169 -26 2358372;-4499997 -26 2358371\
    \x3b-121751 -26 2358283;-89951 -25 2358278;-976913 -26 2358275;-182157 -24 2358273;-393219\
    7 -26 2358272;-4425059 -26 2354411;-1324773585139398265520580632464669273 2428826663001128\
    9939358529204009304064 2354407;-679053 -25 2354375;-71123 -24 2354374;63505152637120373575\
    196986365661 5111167220120220946834707324076032 2354279;10297 -26 2354278;-444954299902332\
    38254312482950484533 1732046791718239873358611444446265344 2354276;-9693438507802713677992\
    57331321216459 24288266630011289939358529204009304064 2354275;-1165771 -25 2354187;1559074\
    88133445556053245847678648837 6928187166872959493434445777785061376 2354183;14387 -25 2354\
    182;-1542921621988250268305434674527897 13856374333745918986868891555570122752 2354179;-97\
    3441 -26 2354177;-1836296064101783519450787536433151679 4857653326002257987871705840801860\
    8128 2354176;-10361 -20 2352491;-831081 -26 2352331;-2952921 -25 2352327;-3882792799389929\
    48984942153937584089 24288266630011289939358529204009304064 2352326;-700513 -26 2352235;-5\
    5029464135949454296821216708771 5111167220120220946834707324076032 2352230;-61110988654895\
    3307370420677459979105 6928187166872959493434445777785061376 2352228;-28301465757813795402\
    2289069409902847 6072066657502822484839632301002326016 2352227;143303 -24 2352139;20326573\
    9227335436628558865097691057 6928187166872959493434445777785061376 2352134;407167136774629\
    77949422317350871843 769798574096995499270493975309451264 2352131;-35112590278108969854686\
    796636447845 899565430741158886642908489037381632 2352128;124915 -22 2096167;-262371 -25 2\
    096166;-248587681114472257315037009683653239 13856374333745918986868891555570122752 209616\
    2;-3108784314195198007936524388447887089 48576533260022579878717058408018608128 2096161;44\
    8741 -26 2096129;-184041 -25 2096128;974476077881370409781407046233 -104 2095143;-46101595\
    2407206081885681193889 -104 2095142;-954808629795085996156439277081 -104 2095138;-92028313\
    3386854938316711966803 -104 2095137;-300705 -23 1047751;-2113087 -26 1047750;1871227 -26 1\
    047718;-667044020081878357888225188269290865 24288266630011289939358529204009304064 104771\
    7;902587 -25 1047591;-295495 -24 1047590;-367584545616551230590528477836137511 46187914445\
    81972995622963851856707584 1047589;-179633121867606976805872007872033619 13856374333745918\
    986868891555570122752 1047586;-7326526660533550624515251709880076465 242882666300112899393\
    58529204009304064 1047585;-234607 -25 1047558;131355 -26 1047557;-1105809 -26 1047553;-679\
    781 -26 1047552;-1393062114484590454766054088209 -103 1046727;-186386084354763037902448454\
    6343 -104 1046726;-959644200908106053794005897147 -103 1046694;-19543815751105411909292803\
    48851 -104 1046693;-3773630086276311978006400963 -102 1046567;-866926370842325216507765708\
    085 -103 1046566;-279844325476006784263592549637 -102 1046565;1952848957796474957828335839\
    91 -104 1046562;-595955895106875029326489032849 -102 1046561;-894571 -25 1031337;-805099 -\
    25 1031333;852735 -25 1031209;-25885 -26 1031207;720343 -26 1031206;-4878087 -26 1031205;-\
    4800641 -26 1031202;-364185 -24 1031201;-385043 -25 1031173;200463 -25 1031169;-243333 -2\
    6 1031168;977279 -24 1030313;-4647926112343868123814748478378822129 1214413331500564496967\
    9264602004652032 1030309;-3924030802561932256223696900027 -103 1030185;-666808163076435181\
    0327752986829 -104 1030183;-2434705171363574085210588321481 -104 1030182;-7348161216535820\
    62245162333644469265 4618791444581972995622963851856707584 1030181;-2347692142922317071745\
    102153917129319 6928187166872959493434445777785061376 1030178;-754656622717068102156821406\
    0176817679 48576533260022579878717058408018608128 1030177;-2072189 -26 523463;-83935 -21 5\
    23462;-652915 -26 523398;-231003806261519766866126889761598719 692818716687295949343444577\
    7785061376 523397;-875077178346872740618163704241152049 8096088876670429979786176401336434\
    688 523396;-44703 -24 523303;255575 -26 523302;-548858571498623483775791999279893819 13856\
    374333745918986868891555570122752 523300;423389117446519762886292034770272447 138563743337\
    45918986868891555570122752 523298;-7196651986355115143564634299859 -104 523297;90029 -24 5\
    23270;-255761 -23 523268;-511771 -25 523265;-440017 -24 523264;-11812377944633276013956865\
    16855 -103 522439;-3676171916764579880289405284393 -104 522438;103632722906017860674816570\
    8193 -103 522374;-95202395619650315826964947061589 638895902515027618354338415509504 52237\
    3;-902337610271567542436302552681 -104 522372;9540813195907860918742035039 -103 522279;-51\
    922357362565773356064050127 -103 522278;-542626488713864220452093984595 -103 522276;952483\
    25565528263876475484947 -100 522274;-3437198186568393770258079274985 -104 522273;-5002207 \
    -26 515336;-1553947 -25 515272;-868873 -25 515271;-216127 -22 515270;-475599 -24 515208;-6\
    92265 -26 515206;-4531035 -26 515205;-35269 -20 515204;-430153 -25 515112;124799 -24 51511\
    1;603743 -26 515110;-2184185 -26 515108;115559 -26 515106;-2142593 -26 515105;-1383867 -2\
    6 515080;-1435573 -26 515078;1326231 -26 515076;305787 -26 515073;-1199901 -25 515072;-135\
    85207 -26 514312;2593273 -25 514248;-988862437506447074428088985020827807 6928187166872959\
    493434445777785061376 514247;-14230431 -26 514246;17804339 -26 514184;-1144386659596037459\
    692883727113363 5111167220120220946834707324076032 514182;-3068846267581516655094819672319\
    584899 6928187166872959493434445777785061376 514181;-18273643 -26 514180;6242757 -25 51408\
    8;-714214392394973467906758407133 -102 514087;-135497533728368076021653458675208915 692818\
    7166872959493434445777785061376 514086;-2776563968438687035493190555814461605 138563743337\
    45918986868891555570122752 514084;-3286661 -26 514082;-6907263 -26 514081;-180296265418454\
    777853303060447 -102 511111;-4468351320797972155927494783175 -104 511109;-4230384907079589\
    78378509812076038145 2698696292223476659928725467112144896 511108;632241 -26 511015;-9730\
    5 -26 511014;-168515 -25 511012;-2486591 -26 511009;-17102893719850852762709916353326019 8\
    66023395859119936679305722223132672 510980;-1543807 -26 510977;-30172018482185511468248298\
    25574616227 48576533260022579878717058408018608128 510976;4538825 -25 510087;-1556569 -23 \
    510085;-2732681 -26 510084;8535763 -26 509991;2431051 -26 509990;133097 -25 509988;-336754\
    9 -26 509985;-1495015 -26 261319;-686239 -25 261318;-1066595 -26 261222;-92660495887414602\
    445052708663741245 1732046791718239873358611444446265344 261220;-1825580543689656361006195\
    786124834225 8096088876670429979786176401336434688 261219;-510427 -26 261159;-44665 -26 26\
    1158;403440447580982186517195568380205801 13856374333745918986868891555570122752 261155;75\
    694344774718758815405571344863643 13856374333745918986868891555570122752 261154;-473615820\
    8406550104109926071871020623 24288266630011289939358529204009304064 261153;83961 -24 26112\
    6;-67029 -23 261123;-92249 -23 261121;-771059 -24 261120;-1638693057539740945469371662585 \
    -104 260295;-4003703056419063493441835772705 -104 260294;-1144885717481029855146565339213 \
    -103 260198;-2584269366557680316720357568763 -104 260196;-2623535651842304584449619956189 \
    -104 260195;-1401285918283083279584901319067 -103 260135"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-50836080584234740893939549513 -1\
    02 260134;-238856491363769373270646129191 -102 260131;-548448032086081246381925551735 -10\
    4 260130;-3534430110527026569594420601855 -104 260129;-14151950664263499844824465620151296\
    89 24288266630011289939358529204009304064 257255;-14889 -20 257223;-977537 -26 257222;1185\
    8918686000652241359962753 -99 257127;832857 -26 257126;54615887643749219427313351897216001\
    3 6928187166872959493434445777785061376 257124;-186438510160922718340787805030149701 26986\
    96292223476659928725467112144896 257123;-1099347 -25 257063;-305559 -25 257062;-1187943 -2\
    5 257059;-4415 -23 257057;166838462512258683821599093579 -102 257031;-1024819 -26 257030;9\
    0453039417486261874282961108699539 4618791444581972995622963851856707584 257027;394081 -2\
    6 257025;-21141774408013421844884424768276965 899565430741158886642908489037381632 257024;\
    -7281955 -26 256231;69023 -21 256199;-258910807847946668051131210051 -101 256198;4817573 -\
    26 256103;-310022533121204848496944819603619 5111167220120220946834707324076032 256102;-16\
    31141542329570080563469698345652449 6928187166872959493434445777785061376 256100;-72345794\
    6176619064666851470293474991 12144133315005644969679264602004652032 256099;386519 -25 2560\
    39;-295968241783334140682093193287466515 6928187166872959493434445777785061376 256038;-381\
    259162903725157741806080472894889 6928187166872959493434445777785061376 256035;-5940701487\
    527149091445928195960006769 48576533260022579878717058408018608128 256033;-155101945470188\
    0103126183574045 -104 255175;-567802983764482004298319484765 -103 255174;11926202782444339\
    2974995327009 -102 255078;-676330244308954496187602407669 -103 255076;-3082701487808144382\
    24824038657 -102 255075;162005033991628194599023908617 -103 254982;-2176071855555261469928\
    23884613 -103 254979;-1170217069236581687481454847989 -104 254976;-745275 -26 130246;-5334\
    49 -26 130118;-338015768139237617911352837130162923 6928187166872959493434445777785061376 \
    130115;-3194087528523401227719128705814804017 24288266630011289939358529204009304064 13011\
    4;-365655 -26 130054;520968388078503583863432643537660847 13856374333745918986868891555570\
    122752 130050;-376499 -26 130049;-3746910632260602630491671385736590479 485765332600225798\
    78717058408018608128 130048;-412841600573688508784578620499 -103 128198;-24516214182059781\
    514113482111 -99 128070;-3664083552920525487361083847 -103 128067;-32665545521721156840998\
    3624585 -102 128066;398704986526240043652410527629 -103 128006;543446452227203964277093438\
    63 -103 128002;-594483257268078132642675823661 -104 128000;-39833289520992077055415130115 \
    -104 64513;-390072518140303128521893317543 -104 64512;-2251549 -26 27091964379791360;-3928\
    875 -26 27091964363014144;-5372253 -26 27091964360916992;-5453735 -25 27056780206931968;-1\
    0011027 -26 27056780204834816;-3561837 -25 27056780198543360;-16703369 -26 270567801964462\
    08;-1577327 -22 27056780009799680;-94761 -23 27056780007702528;-414631 -21 270567799951196\
    16;-3106349 -24 27056779990925312;-4617477 -23 27056779988828160;-4022735 -24 270556811755\
    52000;-31232723 -26 27055681171357696"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 5396).take 494) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows).drop 276).take 494 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 276
    494 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 13185).take 217) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows).drop 385).take 217 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 385 217 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 711
    (certificateNumeral% "136389711406124622897826828724338767993910890442600976944689300239841\
    564070702387273336556692686005853611111446870817298560363391351845526613791517094")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 5396).take 494)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 13185).take 217) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice032



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-14435203 -26 27055681169260544;-1203\
    8095 -24 27055680569475072;-23021737 -26 27055680565280768;-15061571 -25 27055680558989312\
    \x3b-321239 -22 27055680556892160;-1003507 -23 27055680554795008;-8456711 -26 270556805506\
    00704;-5470263 -25 27055680548503552;-52623315 -26 27055680546406400;-6708605 -25 27055680\
    498171904;-15483749 -26 27055680479297536;-250185 -20 27055680477200384;-26961361 -26 2705\
    5678411505664;-1287539 -23 27055678409408512;-5894859 -26 27055678403117056;-19568343 -26 \
    27055678401019904;-2047271 -24 27055678398922752;-5807335 -25 27039188633255936;-2488511 -\
    24 27039188096417792;-9389117 -25 27039188096385024;-1657715 -25 27039188088000512;-461745\
    9 -24 27039188087996416;-4961141 -26 27039188079640576;-5613177 -25 27039188079607808;-462\
    7745 -26 27039187962200064;-758539 -24 27039187962167808;-2394481 -23 27039187962167296;-1\
    98295 -20 27039187953811456;-9383979 -26 27039187953782784;-19537661 -25 27039187953778688\
    \x3b-211163 -21 27039187951685632;-5706391 -23 27039187951681536;-514275 -24 2703918794958\
    8480;-21124497 -26 27039187949584384;-1215869 -24 27039187945422848;-5659027 -26 270391879\
    45390592;-16206239 -25 27039187945390080;-1428129 -25 27039187943325696;-2609273 -26 27039\
    187943293440;-12517109 -26 27039187943292928;-3644263 -26 27039187941228544;-1973743 -25 2\
    7039187941196288;-12877927 -24 27039187941195776;-3276993 -26 27039187827953664;-11644905 \
    -26 27039187827949568;-15038669 -26 27039187825852416;-11651739 -26 27039187821658112;-280\
    6659 -26 27039187811205120;-1620945 -25 27039187811176448;-10300227 -26 27039187811172352;\
    -3615695 -26 27039187807010816;-872971 -26 27039187806982144;-31013037 -26 270391878069780\
    48;-13254569 -26 27039187804880896;-1501269 -25 27039187802787840;-35551011 -25 2703918780\
    2783744;-561749 -23 27039119913779712;-28682545 -26 27039119913779200;-17218127 -26 270391\
    19645347840;-5201825 -26 27039119645344256;-4638395 -24 27039119645343744;-1194801 -23 270\
    39119643247104;-21192647 -26 27039119643246592;-13227457 -26 27039119636959232;-10926327 -\
    26 27039119636955648;-12609601 -25 27039119636955136;-131791 -22 27039119511158784;-232521\
    9 -25 27039119511130112;-2380069 -26 27039119511126528;-17158621 -26 27039119511126016;-14\
    523099 -26 27039119509032960;-13858493 -26 27039119509029376;-36710361 -25 270391195090288\
    64;-4445025 -25 27039119506932224;-6331907 -24 27039119506931712;-2257379 -25 270391195048\
    35072;-45148191 -26 27039119504834560;-5155709 -26 27039119502770176;-12296723 -26 2703911\
    9502741504;-10390767 -26 27039119502737920;-34167269 -25 27039119502737408;-284639 -23 270\
    39119500673024;-5144901 -25 27039119500644352;-3476315 -25 27039119500640768;-8415103 -25 \
    27039119500640256;-660449 -24 27039119498575872;-4832527 -25 27039119498547200;-444155 -2\
    3 27039119498543616;-23137907 -25 27039119498543104;-9148885 -26 27039119376941056;-112651\
    17 -26 27039119376908288;-1142123 -25 27039119368552448;-1118613 -25 27039119368523776;-19\
    29643 -22 27039119368519680;-1171803 -23 27039119364358144;-8767993 -26 27039119364329472;\
    -11006913 -24 27039119364325376;-4348619 -26 27039119360163840;-5058819 -26 27039119360131\
    072;-4002603 -26 27039119242723328;-976797 -25 27039119242691072;-15716063 -26 27039119242\
    690560;-12439889 -26 27039119234334720;-6592513 -26 27039119234306048;-17767939 -25 270391\
    19234301952;-828561 -23 27039119232237568;-1262361 -24 27039119232208896;-43405207 -25 270\
    39119232204800;-899989 -25 27039119230140416;-475243 -25 27039119230111744;-12640545 -25 2\
    7039119230107648;-1173289 -24 27039119225946112;-2267061 -25 27039119225913856;-18395753 -\
    26 27039119225913344;-158099 -22 27039119223848960;-595953 -24 27039119223816704;-307203 -\
    21 27039119223816192;-2861927 -26 27039119221751808;-2928623 -26 27039119221719552;-271641\
    1 -22 27039119221719040;-1152893 -25 27039119108505600;-2328481 -26 27039119108476928;-317\
    4655 -23 27039119108472832;-25745677 -26 27039119106375680;-12797927 -25 27039119102181376\
    \x3b-2832411 -26 27039119100116992;-1941105 -26 27039119100088320;-967577 -23 270391191000\
    84224;-106455 -23 27039119095922688;-915645 -25 27039119095894016;-10125603 -25 2703911909\
    5889920;-1308503 -25 27039119091728384;-655089 -24 27039119091699712;-12105273 -26 2703911\
    9091695616;-414465 -23 27039119087534080;-302651 -26 27039119087505408;-5436983 -24 270391\
    19087501312;-833681 -24 27039119085404160;-1195031 -25 27039119083339776;-2496239 -26 2703\
    9119083311104;-39018593 -26 27039119083307008;-1098199 -23 27039115549605896;-8588705 -26 \
    27039115549605889;-12281085 -26 27039115549605888;-3251919 -25 27039115079876608;-6821905 \
    -26 27039115079844352;-1839733 -24 27039115079843848;-7273205 -26 27039115079843841;-12866\
    337 -26 27039115079843840;-1592269 -23 27039115075649600;-10824605 -26 27039115075649537;-\
    18441317 -26 27039115075649536;-603021 -25 27039115073556480;-4752255 -26 2703911507355239\
    2;-765895 -23 27039115073552385;-20555557 -26 27039115073552384;-10004335 -26 270391150651\
    96544;-3860747 -25 27039115065164288;-111707 -21 27039115065163784;-5531647 -26 2703911506\
    5163777;-15751371 -26 27039115065163776;-13104205 -26 27039114945626176;-5674593 -25 27039\
    114945626113;-6906667 -25 27039114945626112;-4258501 -25 27039114939367424;-3291479 -25 27\
    039114939338752;-7138357 -26 27039114939334720;-6841895 -26 27039114939334657;-10885167 -2\
    4 27039114939334656;-1230179 -24 27039114937237512;-3208749 -23 27039114937237504;-1016412\
    7 -26 27039114930978816;-1007701 -24 27039114930950144;-147279 -20 27039114930946560;-3778\
    785 -26 27039114930946112;-3810995 -26 27039114930946049;-52898769 -26 27039114930946048;-\
    8033953 -26 27039114928881664;-2051651 -26 27039114928852992;-5437481 -26 2703911492884940\
    8;-173341 -24 27039114928848904;-2665669 -24 27039114928848896;-1047275 -23 27039114926751\
    808;-1622933 -26 27039114926751752;-1402223 -25 27039114926751745;-15537363 -26 2703911492\
    6751744;-678637 -25 27039114813505544;-4363327 -26 27039114813505536;-5481799 -26 27039114\
    811408392;-25695 -18 27039114811408385;-402853 -25 27039114811408384;-3667077 -24 27039114\
    807214144;-1155737 -25 27039114807214081;-4032873 -26 27039114807214080;-437863 -24 270391\
    14796761088;-2210877 -26 27039114796732416;-2730795 -26 27039114796728328;-667655 -25 2703\
    9114796728321;-2490465 -25 27039114796728320;-1531315 -26 27039114792566784;-35165 -23 270\
    39114792538112;-1984667 -25 27039114792534080;-514047 -25 27039114792534024;-1609455 -26 2\
    7039114792534017;-282615 -20 27039114792534016;-1883763 -26 27039114788343808;-161995 -22 \
    27039114788339720;-3698873 -26 27039114788339713;-4470447 -24 27039114788339712;-1946219 -\
    24 27036989542895616;-21090055 -26 27036989542891584;-56315 -18 27036989542891520;-178666\
    9 -26 27036989540798464;-790303 -24 27036989540794880;-2442297 -25 27036989540794432;-4368\
    7603 -26 27036989540794368;-5618227 -26 27036989406580736;-6626479 -26 27036989406577152;-\
    1008459 -25 27036989406576704;-13757213 -26 27036989406576640;-2910055 -26 270369894023864\
    32;-3263243 -26 27036989402382400;-5624805 -26 27036989402382336;-4259219 -25 270369890060\
    53376;-2438163 -26 27036989006024704;-378537 -22 27036989006021120;-3857321 -26 2703698900\
    6020672;-48546449 -26 27036989006020608;-14623211 -25 27036989003956224;-4261637 -25 27036\
    989003923968;-6344209 -26 27036989003923520;-62495183 -26 27036989003923456;-2805569 -24 2\
    7036988999761920;-5226995 -26 27036988999729664;-1418823 -23 27036988999729216;-8330153 -2\
    3 27036988999729152;-7518823 -25 27036988997636096;-8261305 -25 27036988997632000;-772517\
    1 -26 27036988995538944;-30234245 -26 27036988995534848;-5942037 -26 27036988989276160;-13\
    41941 -24 27036988989247488;-7162051 -26 27036988989243456;-14291235 -25 27036988989243392\
    \x3b-16966611 -26 27036988987179008;-3547305 -26 27036988987150336;-1657839 -25 2703698898\
    7146752;-265131 -23 27036988987146304;-28335101 -25 27036988987146240;-2722003 -24 2703698\
    8871835648;-7839611 -26 27036988871803392;-917957 -26 27036988871802944;-16685919 -25 2703\
    6988871802880;-7956219 -26 27036988869738496;-2602055 -26 27036988869709824;-714137 -25 27\
    036988869706240;-7317549 -26 27036988869705792;-14480967 -25 27036988869705728;22955 -22 2\
    7036988865544192;-3594721 -26 27036988865511936;-2533451 -26 27036988865511488;-4121509 -2\
    3 27036988865511424;-765533 -23 27036988863447040;-3279745 -26 27036988863418368;-4746866\
    1 -25 27036988863414272;-11263061 -26 27036988861349888;-2316299 -24 27036988861321216;-21\
    558101 -26 27036988861317120;-3724961 -24 27036988859219968;-247285 -23 27036988857126912;\
    -9164283 -25 27036988857122816;-3476983 -25 27036988855058432;-616661 -23 2703698885502976\
    0;-1346043 -26 27036988855026176;-3621913 -25 27036988855025728;-2083383 -22 2703698885502\
    5664;-8619549 -26 27036988852961280;-3283575 -26 27036988852932608;-2731105 -26 2703698885\
    2929024;-1986863 -26 27036988852928576;-52026603 -26 27036988852928512;-479691 -23 2703698\
    8850864128;-441311 -24 27036988850831424;-8866009 -26 27036988850831360;-2341637 -25 27036\
    988848766976;-116293 -21 27036988848738304;-912703 -25 27036988848734720;-3438537 -26 2703\
    6988848734272;-55284541 -25 27036988848734208;-1357779 -24 27036988802600960;-23925285 -2\
    6 27036988802596864;-5805561 -26 27036988798402560;-464559 -22 27036988785852416;-3107491 \
    -25 27036988785823744;-2955401 -23 27036988785819648;-811683 -24 27036988781658112;-64705\
    5 -26 27036988781629440;-34653265 -26 27036988781625344;-2412227 -25 27036988779532288;-28\
    953749 -25 27036988779528192;-2337423 -25 27036987395411968;-9262569 -25 27036987395407936\
    \x3b-1928489 -24 27036987395407872;-4683361 -25 27036987393314816;-3344817 -26 27036987393\
    311232;-1954571 -25 27036987393310784;-3176553 -23 27036987393310720;-2232591 -25 27036987\
    259097088;-5054425 -26 27036987259093504;-1938831 -26 27036987259093056;-2690651 -26 27036\
    987259092992;-1122627 -25 27036987254902784;-681083 -24 27036987254898752;-1806357 -26 270\
    36987254898688;-5562307 -26 27036986858569728;-2629697 -26 27036986858541056;-1412573 -24 \
    27036986858537472;-1436043 -25 27036986858537024;-4291589 -23 27036986858536960;-26920677 \
    -26 27036986856472576;-2297271 -24 27036986856443904;-4629321 -25 27036986856440320;-30412\
    39 -25 27036986856439872;-9368743 -24 27036986856439808;-3884495 -25 27036986852278272;-27\
    59897 -25 27036986852246016;-1350611 -23 27036986852245568;-59543415 -26 27036986852245504\
    \x3b-10715349 -25 27036986850152448;-8176713 -25 27036986850148352;-9514367 -25 2703698684\
    8055296;-28044299 -26 27036986848051200;-3483817 -25 27036986841792512;-2078689 -24 270369\
    86841763840;-6492817 -26 27036986841759808;-12362133 -26 27036986841759744;-6340359 -24 27\
    036986839695360;-11262023 -25 27036986839666688;-3021531 -26 27036986839663104;-1923955 -2\
    6 27036986839662656;-40598919 -26 27036986839662592;-8209903 -26 27036986724352000;-47738\
    5 -23 27036986724319744;-765799 -25 27036986724319296;-36316757 -26 27036986724319232;-502\
    2241 -26 27036986722254848;-1606537 -26 27036986722226176;-907767 -26 27036986722222592;-8\
    99747 -23 27036986722222144;-3985079 -24 27036986722222080;805599 -26 27036986718060544;-1\
    763497 -25 27036986718028288;-2143757 -26 27036986718027840;-575045 -21 27036986718027776;\
    -8214781 -26 27036986715963392;-347319 -22 27036986715934720;-26622229 -25 270369867159306\
    24;-3232545 -24 27036986713866240;-10826517 -26 27036986713837568;-41640967 -26 2703698671\
    3833472;-15940127 -26 27036986711736320;-3352419 -26 27036986709643264;-6218901 -24 270369\
    86709639168;-15835733 -26 27036986707574784;-5931733 -25 27036986707546112;-1430819 -26 27\
    036986707542528;-3552511 -25 27036986707542080;-4460053 -24 27036986707542016;-11173533 -2\
    6 27036986705477632;-8294279 -26 27036986705448960;-2484539 -26 27036986705445376;-365157 \
    -24 27036986705444928;-24654157 -25 27036986705444864;-204967 -22 27036986703380480;-18333\
    3 -24 27036986703347776;-3669823 -26 27036986703347712;-1817769 -24 27036986701283328;-339\
    5231 -26 27036986701254656;-681925 -25 27036986701251072;-764039 -24 27036986701250624;-14\
    663767 -25 27036986701250560;-1398247 -26 27036852171079680;-5148397 -26 27036852171047424\
    \x3b-826219 -25 27036852171046920;-15586667 -25 27036852171046912;-6388507 -25 27036851902\
    644224;-11191441 -24 27036851902615552;-5277649 -26 27036851902611968;-4400321 -25 2703685\
    1902611520;-1719841 -22 27036851902611464;8622233 -25 27036851902611456;-1512663 -26 27036\
    851900547072;-3674415 -26 27036851900514816;-1153333 -25 27036851900514312;-1378373 -25 27\
    036851900514304;-3508737 -26 27036851894255616;-2145455 -26 27036851894226944;-161211 -25 \
    27036851894223360;-3103447 -26 27036851894222912;-1425655 -23 27036851894222856;-15021215 \
    -24 27036851894222848;-694827 -23 27036851835535360;-2340011 -23 27036851835506688;-172388\
    77 -26 27036851835503104;-2186097 -26 27036851835502656;-3166195 -25 27036851835502600;-77\
    50085 -24 27036851835502592;-6365217 -25 27036851833409536;-12901171 -26 27036851833405952\
    \x3b-3852331 -25 27036851833405504;-736027 -26 27036851833405448;-12103043 -26 27036851833\
    405440;-3902599 -24 27036851829211648;-2405763 -25 27036851829211144;-49187945 -26 2703685\
    1829211136;-9830163 -26 27036851827146752;-3408243 -24 27036851827118080;-2230503 -26 2703\
    6851827114496;-5492267 -26 27036851827114048;-707355 -25 27036851827113992;1580159 -25 270\
    36851827113984;-2416371 -25 27036851825049600;-5439577 -24 27036851825020928;-4950965 -25 \
    27036851825017344;-2734289 -24 27036851825016896;-1327251 -23 27036851825016840;-7861397 -\
    25 27036851825016832;-459445 -22 27036851701285376;-516059 -23 27036851701284872;-1236967\
    5 -26 27036851701284864;-5945521 -26 27036851692929024;-4091825 -25 27036851692900352;4641\
    23 -24 27036851692896768;-5192775 -26 27036851692896320;-4460147 -25 27036851692896264;-93\
    8317 -21 27036851692896256;-2780257 -26 27036851690831872;-10752303 -26 27036851690803200;\
    -3332421 -25 27036851690799616;-16809691 -26 27036851690799168;-1221343 -24 27036851690799\
    112;-11011507 -24 27036851690799104;-1207843 -25 27036851686637568;-9391723 -26 2703685168\
    6605312;-2335889 -24 27036851686604808;-25877531 -26 27036851686604800;-711719 -22 2703685\
    1634208768;-5038267 -26 27036851634176512;-2981949 -25 27036851634176008;-21783385 -26 270\
    36851634176000;-2220111 -24 27036851625820160;-3933161 -26 27036851625791488;-1357601 -26 \
    27036851625787904;-2343161 -25 27036851625787400;-10465599 -24 27036851625787392;-1602844\
    9 -26 27036851623723008;-3252957 -24 27036851623694336;-3829285 -26 27036851623690248;-475\
    49775 -26 27036851623690240;-3151017 -26 27036851619528704;-1104123 -24 27036851619496448;\
    -28111987 -25 27036851619495936;-1511933 -24 27036851617431552;-3938911 -26 27036851617399\
    296;-1253803 -25 27036851617398792;-411365 -20 27036851617398784;-7726781 -26 270368514999\
    91040;-4919361 -26 27036851499962368;-6934943 -26 27036851499958784;-60389 -22 27036851499\
    958336;-3018969 -26 27036851499958280;-34530669 -26 27036851499958272;-3882597 -24 2703685\
    1497893888;-3512133 -26 27036851497861632;-5648807 -26 27036851497861184;-29535557 -26 270\
    36851497861120;-4138361 -26 27036851493699584;-6219691 -26 27036851493667328;-1783101 -26 \
    27036851493666880;-6327035 -23 27036851493666816;-26488809 -26 27036851491602432;-7505077 \
    -26 27036851491573760;-76973 -21 27036851491569672;-10549103 -24 27036851491569664;-107170\
    47 -26 27036851489505280;-1560181 -26 27036851489476608;-4102741 -25 27036851489472520;-67\
    745395 -26 27036851489472512;-9255641 -26 27036851485310976;-3670087 -25 27036851485278720\
    \x3b-27024489 -26 27036851485278208;-5094661 -25 27036851483213824;-2403597 -25 2703685148\
    3185152;-5743737 -26 27036851483181568;-2066369 -26 27036851483181120;-5017895 -26 2703685\
    1483181064;-12589827 -24 27036851483181056;-2291677 -26 27036851481116672;-7325115 -26 270\
    36851481084416;-1152149 -26 27036851481083912;-14522785 -26 27036851481083904;-13651707 -2\
    6 27036851479019520;-2681669 -26 27036851478990848;-1259631 -25 27036851478987264;-151976\
    9 -26 27036851478986816;-978121 -25 27036851478986760;-37727701 -26 27036851478986752;-101\
    87687 -26 27036851365773312;-1774983 -24 27036851365744640;-266969 -26 27036851365740552;-\
    28916101 -26 27036851365740544;-4742119 -25 27036851363676160"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 5890).take 160) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows.drop 258).take 160 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 258
    160 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 13402).take 352) =
      (EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows.drop 90).take 352 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 90 352 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "370129428146055280499433508044972899727059405713775323645833814685342\
    4162872089596046590418280597248134460985310488401247541857260621377329933096018534011017\
    3804174427326990070685908117439999794126216954734310960595420095357378136587079817268492\
    47111570848562668595430249534563250333487628505794878518591488")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 5890).take 160)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 13402).take 352) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0000Slice033



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-883523 -24 27036851363647488;-157197\
    3 -26 27036851363643904;-37033949 -25 27036851363643392;-5506035 -25 27036851359481856;-32\
    36865 -25 27036851359449600;-18532715 -26 27036851359449088;-3535379 -25 27036851357384704\
    \x3b-2142605 -26 27036851357356032;-1521493 -26 27036851357352448;-5425127 -26 27036851357\
    351944;-14339547 -25 27036851357351936;-4222181 -26 27036851355287552;-1420047 -24 2703685\
    1355258880;-914993 -25 27036851355254792;-2631337 -23 27036851355254784;-1173441 -25 27036\
    851351093248;-1462327 -26 27036851351064576;-435833 -25 27036851351060992;-23298087 -26 27\
    036851351060480;-509497 -22 27036851348996096;-1608871 -26 27036851348967424;-2241183 -25 \
    27036851348963840;-2384175 -25 27036851348963336;-29243201 -26 27036851348963328;-4826085 \
    -25 27036851346898944;-44455 -19 27036851346870272;-913817 -25 27036851346866184;-1247235\
    7 -25 27036851346866176;-934951 -23 27036851344801792;-2659099 -26 27036851344773120;-1079\
    335 -25 27036851344769536;-1101557 -25 27036851344769032;-14601275 -25 27036851344769024;-\
    2946757 -26 27036851342704640;-76735 -26 27036851342672384;-12119531 -26 27036851342671872\
    \x3b-450777 -22 27036851340607488;-5367773 -26 27036851340578816;-2702513 -26 270368513405\
    75232;-3124189 -26 27036851340574728;-5125751 -22 27036851340574720;-7011459 -26 270368478\
    08974848;-8765231 -24 27036847808970816;-107323 -20 27036847808970753;23655313 -26 2703684\
    7808970752;-5811277 -26 27036847806906368;-842753 -25 27036847806877696;-999165 -26 270368\
    47806874112;-8948263 -26 27036847806873664;-420745 -23 27036847806873608;-770335 -26 27036\
    847806873601;-28081749 -25 27036847806873600;-10276469 -25 27036847672688640;-2042703 -26 \
    27036847672659968;-3397865 -24 27036847672656384;-15389277 -26 27036847672655936;-458639 -\
    23 27036847672655880;585997 -26 27036847672655873;1176403 -25 27036847672655872;-23367595 \
    -26 27036847668465664;-8214277 -24 27036847668461632;-7619369 -26 27036847668461569;-57196\
    57 -24 27036847668461568;-12370689 -26 27036847339241472;-597067 -23 27036847339212800;-95\
    5523 -23 27036847339209216;-10846129 -26 27036847339208768;-3349633 -25 27036847339208712;\
    -443845 -24 27036847339208705;-12467107 -26 27036847339208704;-17584475 -26 27036847337144\
    320;-4405571 -26 27036847337115648;-5288751 -26 27036847337112064;-7046323 -25 27036847337\
    111616;-1986029 -25 27036847337111553;-6651643 -24 27036847337111552;-22628437 -26 2703684\
    7332950016;-14254751 -26 27036847332917760;-13720193 -26 27036847332917312;-6197085 -26 27\
    036847332917249;-3147737 -22 27036847332917248;-6523053 -25 27036847328727040;-1030521 -2\
    4 27036847328722945;-26844879 -26 27036847328722944;-19367845 -26 27036847322464256;-11791\
    29 -24 27036847322435584;-8488917 -26 27036847322432000;-1760599 -24 27036847322431552;-22\
    13459 -26 27036847322431496;-486989 -22 27036847322431489;-2345829 -24 27036847322431488;-\
    546281 -23 27036847272132608;-9795793 -26 27036847272103936;-1011153 -25 27036847272100352\
    \x3b-718531 -24 27036847272099904;-445717 -26 27036847272099848;-1576885 -26 2703684727209\
    9841;-2301175 -26 27036847272099840;-4640021 -23 27036847270035456;-3278477 -25 2703684727\
    0006784;-3131969 -25 27036847270003200;-4200207 -26 27036847270002752;-22533785 -26 270368\
    47270002689;2993521 -23 27036847270002688;-3247545 -24 27036847265841152;-1218629 -23 2703\
    6847265812480;-405509 -26 27036847265808896;-7038741 -25 27036847265808448;-3061679 -25 27\
    036847265808385;897825 -24 27036847265808384;-5872849 -26 27036847263715328;-407069 -24 27\
    036847263711233;-10381615 -26 27036847263711232;-2091779 -26 27036847261646848;-7011849 -2\
    6 27036847261618176;-1859083 -26 27036847261614144;-857687 -25 27036847261614088;-2140011 \
    -25 27036847261614081;-15349633 -25 27036847261614080;-869315 -22 27036847255355392;-47873\
    15 -26 27036847255326720;-3221889 -26 27036847255323136;-2046165 -26 27036847255322688;-18\
    19803 -26 27036847255322632;-899439 -25 27036847255322625;6824913 -26 27036847255322624;-2\
    240345 -26 27036847253258240;-897489 -23 27036847253229568;-1141849 -24 27036847253225984;\
    -3202873 -25 27036847253225536;-1058213 -26 27036847253225480;-5021301 -25 270368472532254\
    73;-19083811 -25 27036847253225472;-581361 -24 27036847205023744;-11975777 -26 27036847204\
    995072;-7912319 -26 27036847204991488;-16299777 -26 27036847204991040;-1016867 -25 2703684\
    7204990984;-5132993 -26 27036847204990977;-46991189 -26 27036847204990976;-7884197 -25 270\
    36847202926592;-10585763 -26 27036847202894336;-2687739 -25 27036847202893888;-3612375 -2\
    6 27036847202893825;-2686941 -26 27036847202893824;-3680131 -24 27036847198732288;-131561\
    1 -24 27036847198703616;-13939403 -26 27036847198700032;-1608031 -23 27036847198699584;-13\
    187565 -26 27036847198699521;-1740989 -24 27036847198699520;-11142031 -25 2703684719663513\
    6;-8240445 -26 27036847196606464;-1704191 -25 27036847196602880;-2201405 -26 2703684719660\
    2376;-18187255 -26 27036847196602368;-7263761 -26 27036847194537984;-5658391 -26 270368471\
    94509312;-3083313 -25 27036847194505280;-3829893 -25 27036847194505224;-1928201 -21 270368\
    47194505216;-151659 -20 27036847190315008;-4615843 -25 27036847190310976;-4912037 -25 2703\
    6847190310912;-3332901 -24 27036847188246528;-517245 -23 27036847188217856;-21036611 -26 2\
    7036847188214272;-4522969 -26 27036847188213824;-4348661 -26 27036847188213768;-2440671 -2\
    5 27036847188213761;-52141 -18 27036847188213760;-1717529 -24 27036847186149376;-4571787 -\
    25 27036847186120704;-5118377 -26 27036847186117120;1269259 -25 27036847186116672;-123692\
    5 -26 27036847186116616;-7581677 -26 27036847186116609;-14700111 -26 27036847186116608;-50\
    75157 -24 27036847184052224;-5804137 -26 27036847184023552;-20379921 -26 27036847184019968\
    \x3b-9679863 -26 27036847184019520;-1759149 -26 27036847184019464;-7403455 -26 27036847184\
    019457;-548915 -20 27036847184019456;-9542489 -26 27036847068708864;-3754789 -25 270368470\
    68680192;-3508949 -26 27036847068676608;-440305 -25 27036847068676097;-16457933 -25 270368\
    47068676096;-5755643 -25 27036847064485888;-4158605 -25 27036847064481856;-5196091 -26 270\
    36847064481792;-14039317 -26 27036847054028800;-651805 -26 27036847054000128;-552073 -22 2\
    7036847053996544;-2314773 -25 27036847053996040;-360073 -24 27036847053996033;-14984241 -2\
    6 27036847053996032;-4888923 -26 27036847051931648;-4413705 -26 27036847051902976;-835923 \
    -26 27036847051898944;-397861 -25 27036847051898888;-2652777 -25 27036847051898881;-194925\
    35 -26 27036847051898880;-2060409 -24 27036847049834496;-5028979 -26 27036847049805824;-91\
    6171 -23 27036847049802240;-165541 -22 27036847049801792;-1676879 -26 27036847049801736;-4\
    236939 -23 27036847049801728;-7572911 -26 27036847045611520;-2646437 -26 27036847045607488\
    \x3b-171363 -22 27036847045607425;-13202471 -26 27036847045607424;-18876047 -26 2703684518\
    1239297;-12247929 -26 27036845181239296;-8185409 -26 27036845174947848;-6676565 -25 270368\
    45174947841;-2419745 -25 27036845174947840;-7250555 -26 27036845055410177;3238635 -26 2703\
    6845055410176;-722431 -25 27036845047025664;-5467569 -25 27036845047021632;-376769 -22 270\
    36845047021576;-189465 -21 27036845047021569;1025565 -25 27036845047021568;-67687 -20 2703\
    6845042831360;-27561491 -26 27036845042827328;-5934017 -26 27036845042827265;16953647 -26 \
    27036845042827264;-17412393 -26 27036845040762880;-699367 -25 27036845040734208;-11094213 \
    -25 27036845040730624;-2879477 -26 27036845040730176;-1858365 -26 27036845040730120;-19887\
    03 -23 27036845040730113;4586657 -26 27036845040730112;-6425567 -26 27036845038665728;-396\
    945 -22 27036845038633472;-751469 -26 27036845038632968;-3286851 -25 27036845038632961;-23\
    10599 -24 27036845038632960;-4829909 -26 27036845036539904;-193405 -24 27036845036535872;-\
    11899 -21 27036845036535816;-12503465 -26 27036845036535809;-34797015 -26 2703684503653580\
    8;-2496069 -25 27036783109767168;-3394069 -26 27036783109734912;-14387037 -26 270367831097\
    34408;-17578071 -26 27036783109734401;-281111426772734705561928043879277 19166877075450828\
    55063015246528512 27036783109734400;-2453053 -25 27036783107670016;-673911 -22 27036783107\
    641344;-1902217 -23 27036783107637312;-9394539 -25 27036783107637249;-29273688924168662889\
    511489448142621 769798574096995499270493975309451264 27036783107637248;-2801387 -26 270367\
    83105572864;3104619 -26 27036783105540608;-9048031 -26 27036783105540104;-11826919 -26 270\
    36783105540097;-4243170678090356916195974768323042705 121441333150056449696792646020046520\
    32 27036783105540096;-15576183 -26 27036782644199424;-613641 -23 27036782644170752;-16247\
    1 -26 27036782644167168;-2202289 -25 27036782644166657;-20229593 -25 27036782644166656;-10\
    240209 -26 27036782640005120;-4945701 -26 27036782639972416;-578597 -25 27036782639972353;\
    -128991 -19 27036782639972352;-3200529 -25 27036782635810816;-407923 -24 27036782635782144\
    \x3b-3549091 -26 27036782635778112;-2074443 -25 27036782635778056;-5042521 -26 27036782635\
    778049;-15217571 -25 27036782635778048;-1601995 -25 27036782627422208;-2766013 -26 2703678\
    2627389448;-4849639 -26 27036782627389441;-15882915 -26 27036782627389440;-215499 -22 2703\
    6782623227904;-1994363 -26 27036782623195648;-1331519 -25 27036782623195144;-1717129 -26 2\
    7036782623195137;-21336847 -26 27036782623195136;-556525 -23 27036782621130752;-156285 -2\
    3 27036782621102080;-1873597 -26 27036782621098048;-3450577 -26 27036782621097985;-2184107\
    9 -26 27036782621097984;-3329241 -26 27035890031267840;-3326515 -26 27035890031263745;-712\
    22005 -24 27035890031263744;-2716283 -26 27035890029170688;-7616853 -26 27035890029166600;\
    -5547169 -26 27035890029166593;-15927235 -26 27035890029166592;-7528805 -25 27035889360207\
    872;-14621311 -26 27035889360175616;-7000893 -26 27035889360175112;-306963 -23 27035889360\
    175105;-18053315 -25 27035889360175104;-6834729 -26 27035889358110720;-1003031 -25 2703588\
    9358082048;-591391 -24 27035889358078464;-144929 -21 27035889358077960;-1054107 -26 270358\
    89358077953;-20372655 -26 27035889358077952;-2646793 -26 27035889351790592;-15276991 -25 2\
    7035889351786496;-3372761 -24 27035889347596288;-10540681 -26 27035889347592192;-4330921 -\
    26 27035889345499136;-6372009 -25 27035889345495040;-4010737 -26 27035889343430656;-232401\
    5 -26 27035889343401984;-1687987 -23 27035889343397896;77935 -22 27035889343397889;-169356\
    17 -26 27035889343397888;-4150481 -26 27035889339236352;-374039 -23 27035889339207680;-194\
    5869 -25 27035889339203648;-3693029 -25 27035889339203585;-21510849 -26 27035889339203584;\
    -8049397 -26 27035889337139200;-3321195 -26 27035889337110528;-145451 -22 2703588933710694\
    4;-5925805 -26 27035889337106440;-1788921 -26 27035889337106433;-13775339 -25 270358893371\
    06432;-2154123 -26 27035889290973184;-4558635 -26 27035889290969088;-2128661 -25 270358892\
    70030336;-343397 -23 27035889270001664;-12171291 -26 27035889269997568;-455479 -24 2703588\
    9267904512;-12544669 -26 27035889267900416;-354287 -23 27035887883784192;-318399 -23 27035\
    887883780097;-34882423 -23 27035887883780096;-2573497 -25 27035887881687040;-525857 -22 27\
    035887881682952;-5147665 -26 27035887881682945;-8443257 -26 27035887881682944;-7417549 -2\
    5 27035887212724224;-3987259 -26 27035887212695552;-5939505 -25 27035887212691968;-285939\
    5 -25 27035887212691464;-698935 -24 27035887212691457;-3007745 -23 27035887212691456;-5254\
    193 -26 27035887210627072;-1856165 -26 27035887210598400;-1325171 -26 27035887210594816;-1\
    521971 -25 27035887210594312;-157147 -25 27035887210594305;-2510325 -24 27035887210594304;\
    -4881835 -26 27035887204306944;-6227351 -25 27035887204302848;-16805803 -26 27035887200112\
    640;-7736183 -26 27035887200108544;-8307987 -26 27035887198015488;-7083131 -26 27035887198\
    011392;-3841587 -25 27035887195947008;-1227709 -24 27035887195918336;-12149153 -26 2703588\
    7195914248;436185 -25 27035887195914241;-4043701 -25 27035887195914240;-6102167 -26 270358\
    87191752704;-1554567 -24 27035887191724032;-3073521 -26 27035887191720000;-5628059 -26 270\
    35887191719937;-7344189 -26 27035887191719936;-1514221 -23 27035887189655552;-5719855 -25 \
    27035887189626880;-1130385 -25 27035887189623296;-5831215 -26 27035887189622792;-1693967 -\
    26 27035887189622785;-1385993 -23 27035887189622784;-1186211 -24 27034790381228032;-13977\
    5 -21 27034790381224448;-403755 -24 27034790381223944;-7900035 -26 27034790381223936;-2724\
    679 -26 27034790379130880;-800635 -25 27034790379126848;-1416839 -25 27034790379126792;-16\
    924513 -26 27034790379126784;-3747051 -24 27034790043615232;-10600225 -26 2703479004358252\
    8;-129809 -21 27034790043582472;-3891093 -24 27034790043582464;-42113 -20 2703479004148940\
    8;-2458397 -24 27034790041485312;-9023049 -26 27034790033129472;-6516415 -26 2703479003309\
    6712;-6318947 -26 27034790033096704;-3844279 -26 27034789848580096;-2134073 -25 2703478984\
    8547840;-3293943 -26 27034789848547336;-6223235 -25 27034789848547328;-5852311 -26 2703478\
    9842288640;-758539 -24 27034789842259968;-917371 -26 27034789842256384;-2692555 -26 270347\
    89842255936;-683819 -25 27034789842255880;-19528119 -26 27034789842255872;-12098331 -26 27\
    034789840191488;-3460383 -26 27034789840162816;-14422923 -26 27034789840158720;-5946923 -2\
    6 27034789835968512;-10807209 -25 27034789835964416;-1819501 -26 27034789833871360;-860668\
    1 -26 27034789833867264;-1255669 -23 27034789831802880;-2147469 -25 27034789831774208;-420\
    9937 -26 27034789831770624;-3347123 -25 27034789831770120;-29632559 -26 27034789831770112;\
    -7585923 -26 27034789827608576;-6585 -19 27034789827579904;-6346743 -26 27034789827575872;\
    -1290065 -25 27034789827575816;-25165597 -26 27034789827575808;-1901733 -24 27034789825511\
    424;-737711 -24 27034789825482752;-3978503 -26 27034789825479168;-2090447 -26 270347898254\
    78664;-10291447 -24 27034789825478656;-3042589 -26 27034789775151104;-1908979 -24 27034789\
    775147008;-1977415 -26 27034789764694016;-2145667 -26 27034789764665344;-1072559 -24 27034\
    789764661248;-831801 -24 27034789758402560;-422341 -25 27034789758373888;-3685191 -24 2703\
    4789758369792;-2299397 -26 27034789756276736;-9341801 -25 27034789756272640;-349835 -23 27\
    034788233744384;-3604773 -26 27034788233740800;-857601 -25 27034788233740296;-5778731 -26 \
    27034788233740288;-6064107 -26 27034788231647232;-1269461 -26 27034788231643200;-2147797 -\
    26 27034788231643144;-7219105 -26 27034788231643136;-7307881 -25 27034787896131584;-382494\
    3 -26 27034787896102912;-9691849 -26 27034787896098880;-3422305 -26 27034787896098824;-113\
    7273 -25 27034787896098816;-9392397 -26 27034787894005760;-24423 -19 27034787894001664;-84\
    98817 -26 27034787885645824;-445231 -22 27034787885617152;-4000121 -26 27034787885613064;-\
    6826573 -25 27034787885613056;-3097767 -26 27034787701096448;-3110853 -26 2703478770106419\
    2;-2368761 -26 27034787701063688;-6735879 -25 27034787701063680;-134587 -23 27034787694804\
    992;-58987 -22 27034787694776320;-8143 -22 27034787694772736;-225209 -23 27034787694772288\
    \x3b-153831 -23 27034787694772232;-1192501 -25 27034787694772224;-11777067 -26 27034787692\
    707840;-4272879 -25 27034787692679168;-4520247 -24 27034787692675072;-7808063 -26 27034787\
    688484864;-1530217 -23 27034787688480768;-3603591 -26 27034787686387712;-1715739 -23 27034\
    787686383616;-7153059 -25 27034787684319232;-8169245 -26 27034787684290560;-3906453 -26 27\
    034787684286976;-2614185 -25 27034787684286472;-9260943 -25 27034787684286464;-10057085 -2\
    6 27034787680124928;-2878659 -25 27034787680096256;-1297239 -24 27034787680092224;-143276\
    9 -26 27034787680092168;-14423543 -26 27034787680092160;-7737345 -26 27034787678027776;-19\
    89139 -26 27034787677999104;-1495983 -25 27034787677995520;-1348635 -26 27034787677995016;\
    -2612065 -24 27034787677995008;-2333669 -25 27034515574652928;-5231975 -26 270345155746242\
    56;-10360673 -26 27034515574620224;-9505821 -25 27034515574620168;-6523949 -24 27034515574\
    620160;-5851605 -26 27034515570458624;-207879 -22 27034515570429952;-5025413 -26 270345155\
    70426368;-1762543 -24 27034515570425920;-3881395 -25 27034515570425864;-676473 -20 2703451\
    5570425856;-2075703 -24 27034515503349760;-626177 -24 27034515503321088;-1695193 -23 27034\
    515503317504;-3591851 -26 27034515503317056;-1946515 -25 27034515503317000;-2223647 -22 27\
    034515503316992;-600531 -24 27034515501252608;-35843 -26 27034515501223936;-3542743 -26 27\
    034515501219904;-1594833 -25 27034515501219848;-40330293 -26 27034515501219840"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 6050).take 141) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.rows).drop 418).take 141 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 418 141
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0000Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0000Slice029.rows
  exact PrefixCheckMain.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 13754).take 386) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.rows).drop 442).take 386 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 442
    386 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice026.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0001Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0001Slice045.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 527
    (certificateNumeral% "140588823131379114534369237453146729246461219641430037376684959694241\
    0771838130993073788113952496823536281774740793022226319334151680492051770786943016051984\
    1942477273192905637790812148280844810382839338367246420394900852383688535001386432587754\
    036964701387364712414986005693738550549685615417965147159089477")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0000.rows.drop 6050).take 141)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0001.rows.drop 13754).take 386) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0000Slice033
end
end
