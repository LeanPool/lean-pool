/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.PrefixCheck326337
public import LeanPool.ErdosNesetril.Replay.ReplayPlan326337
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block328Merge05Part0000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block328Merge05Part0001
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block328Merge05Part0003
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block328Merge06Part0001Slice005

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block328Merge06Part0000Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge03Part0007Slice000.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge03Part0007Slice000.prefixPageLength

theorem checked : ReplayPlan326337.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge03Part0007Slice001.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge03Part0007Slice001.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.rows.drop 0).take 512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 512).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge04Part0003Slice002.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge04Part0003Slice002.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 1024).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.rows.drop 0).take 512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 1024).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge04Part0003Slice003.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge04Part0003Slice003.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 1536).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.rows.drop 0).take 512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 1536).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge04Part0003Slice004.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge04Part0003Slice004.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 2048).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.rows.drop 0).take 512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 2048).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 2560).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.rows.drop 0).take 512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 2560).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 3072).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.rows.drop 0).take 512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 3072).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3656517283093 -52 49928396;-15742655\
    087895 -52 49928395;2768284496479 -49 49928394;27365262766763 -52 49928393;-8141321405177 \
    -52 49928390;22571624117715 -52 49928367;3205124110469 -50 49928365;8854842440455 -52 4992\
    8364;9080448501083 -52 49928363;29971388265103 -52 49928362;51655642620409 -52 49928361;77\
    71389847975 -51 49928358;-12520442361449 -52 49928357;-23109789385237 -52 49928335;5223314\
    769861 -51 49928333;5551489262135 -49 49928332;-6707935776495 -52 49928331;-778414341005 -\
    50 49928330;976500104395 -49 49928329;-5493961463643 -52 49928326;-9870212596715 -51 49928\
    325;-17225481847359 -52 49928324;-2010495416873 -51 49928271;-4431926376353 -52 49928269;-\
    14225825310293 -52 49928268;-878124579187 -49 49928267;-17505794525595 -52 49928266;-18873\
    607529017 -52 49928265;-39137345603 -43 49928262;-5757348578419 -51 49928261;987174005944\
    7 -52 49928260;-45628662728747 -52 49928239;10578711621085 -52 49928237;-5362329505625 -5\
    1 49928236;12523753631951 -52 49928235;27461692406945 -52 49928234;2737952650309 -50 49928\
    233;-15703846294137 -51 49928230;-31836524144365 -52 49928229;-14210865727785 -51 49928228\
    \x3b-13644920693079 -52 49928226;7730962223395 -51 49928225;5753861469053 -52 49927599;-30\
    54721561201 -52 49927597;3873421910911 -51 49927567;39845153912035 -52 49927565;-111685297\
    57491 -52 49927564;1097937415101 -50 49927535;-17255167356785 -52 49927533;-8899389990453 \
    -52 49927532;2047059777583 -51 49927531;-14628870800247 -51 49927503;-804998354705 -52 499\
    27501;-4419131493247 -50 49927500;21097437135883 -52 49927499;-986664215159 -52 49927498;-\
    7363137937351 -51 49927471;786326292843 -50 49927469;-216621839413 -50 49927468;4362981174\
    305 -50 49927467;19330020861363 -52 49927466;2056753273537 -52 49927465;1670165186491 -51 \
    49927375;-15365945368163 -52 49927373;5177491287557 -52 49927372;194697532079 -47 49927371\
    \x3b9662074858469 -52 49927370;-39759784328017 -52 49927369;13697925485017 -52 49927366;18\
    27536904921 -50 49927343;277575246405 -52 49927341;-8094031566595 -51 49927340;-3134651704\
    963 -51 49927339;1576213476449 -51 49927338;18303486746289 -52 49927337;-430938066993 -47 \
    49927334;-266669400289 -50 49927311;31730302901657 -52 49927309;120692459759 -49 49927308;\
    36056659882301 -52 49927307;18382793331499 -52 49927306;17599903088079 -51 49927305;-24620\
    942482811 -52 49927302;-2239813428789 -50 49927247;-2984562401741 -50 49927245;-4355903304\
    897 -51 49927244;10503871258143 -52 49927243;-14123445556223 -52 49927242;2728088316987 -5\
    2 49927241;-3109273623077 -50 49927238;-7350005937369 -51 49927183;-9964214005149 -52 4992\
    7181;1514069561191 -52 49927180;-5055634411461 -51 49927179;2974843569635 -51 49927178;672\
    36308929 -50 49927177;-14640716843047 -51 49927174;6992203609083 -51 49926575;-16922391611\
    379 -52 49926573;6889953566387 -51 49926543;-13086623686393 -51 49926541;16087278094455 -5\
    2 49926540;-2257128972925 -52 49926511;20005756267823 -52 49926509;39685078656641 -52 4992\
    6508;17481742023987 -52 49926507;-8680683295047 -51 49926479;-11800919510343 -52 49926477;\
    -34413031724443 -51 49926476;4832755323061 -52 49926475;12794770255549 -52 49926474;-20879\
    757769023 -52 49926447;47145333498485 -52 49926445;8183740132763 -51 49926444;-14594741605\
    3 -48 49926443;-220597523699 -50 49926442;-39149256650437 -52 49926441;-10244556789299 -5\
    0 49926351;29156986067101 -52 49926349;-10508592891335 -51 49926348;-7441157036569 -51 499\
    26347;951140623635 -47 49926346;-18351942072537 -52 49926345;-3174066399361 -51 49926342;6\
    09734046989 -47 49926319;-16924392892849 -52 49926317;35776575383201 -52 49926316;64166757\
    948245 -52 49926315;39651688992949 -52 49926314;18194490253159 -51 49926313;-2136024679891\
    1 -51 49926310;20547217541935 -51 49926287;-6484024821195 -52 49926285;56869479898017 -52 \
    49926284;12803887456765 -51 49926283;1651209378703 -52 49926282;63461021482195 -52 4992628\
    1;-2076879815273 -52 49926278;-20756843178073 -52 49926277;2758431493 -52 49926276;4361069\
    08595 -50 49926223;1751162917717 -50 49926221;-9778345939043 -51 49926220;1329255567629 -5\
    2 49926219;-22938596840975 -52 49926218;3116367807727 -52 49926217;-4144329391101 -52 4992\
    6214;4088093771529 -52 49926213;2596605389743 -51 49926212;16181605772585 -52 49925551;395\
    9818086253 -51 49925549;17868179464525 -52 49925487;11808810984263 -51 49925485;-882688595\
    3467 -52 49925484;-1576904795899 -52 49925483;-766552941013 -51 49925295;5149319677213 -5\
    1 49925293;-3505080128801 -49 49925291;-9815926459305 -52 49925290;2974472927041 -50 49925\
    285;-181589870281 -47 49925263;-2557016461731 -50 49925261;22014260151475 -51 49925259;122\
    6400775423 -50 49925258;-7575069343019 -52 49925257;1871083270461 -48 49925253;46124275034\
    09 -50 49925252;3548063317935 -50 49925167;-13017661946317 -51 49925165;13650827490675 -5\
    2 49925163;-13414520990545 -52 49925162;3354109014853 -51 49925161;805645542245 -51 499251\
    58;4719702405821 -51 49925157;660517673209 -49 49925156;642040334369 -52 49925153;-1259851\
    990857 -51 49925135;3817167061555 -52 49925133;-8177218212583 -52 49925131;4786040013983 -\
    52 49925125;-16338962313 -45 49925124;2043983223049 -52 49925121;4564748072001 -52 4992452\
    7;-868569956569 -51 49924525;-17528904789183 -51 49924463;-8078276099689 -52 49924461;-340\
    630594443 -46 49924460;16550313020355 -51 49924459;20667748826363 -52 49924271;18747062860\
    3 -46 49924269;19307045615465 -51 49924267;27167728867267 -52 49924266;-3999062882357 -50 \
    49924261;-9646304305407 -51 49924239;5003963475639 -51 49924237;25136048585009 -51 4992423\
    5;34218340428249 -52 49924234;7730861576883 -52 49924233;24038645680649 -51 49924229;-4837\
    04931725 -51 49924228;-2603539682693 -50 49924143;25195535136929 -52 49924141;-31297782659\
    435 -52 49924139;54614614597285 -52 49924138;11896163702201 -51 49924137;-34882931516607 -\
    52 49924134;433502418859 -46 49924133;22350761189563 -52 49924132;-8363329828449 -51 49924\
    129;-2927356522537 -51 49864111;-4000724023023 -52 49864109;-13916279812543 -52 49864079;-\
    13652972037867 -51 49864077;-1351621138279 -50 49864076;5783809870345 -52 49864045;1798701\
    134647 -49 49864044;-445607443393 -49 49864015;2653824851705 -50 49864013;12246355178537 -\
    52 49864012;161453873081 -50 49864011;16654593223171 -51 49863983;19089498384297 -52 49863\
    981;10087676728911 -52 49863980;-14818144033533 -52 49863979;27341367400599 -52 49863855;-\
    5989382422111 -51 49863853;-433787042815 -49 49863852;-7792409410373 -51 49863851;-2323179\
    64151 -50 49863850;7326420272667 -51 49863849;-9234458112423 -52 49863845;-4738463385639 -\
    52 49863823;1182461757649 -52 49863821;8293676090889 -52 49863820;-4102523727749 -52 49863\
    819;-507674782161 -49 49863818;11287905717917 -51 49863817;-13927829506347 -52 49863813;69\
    4865674053 -49 49863812;1723332940883 -50 49863757;5107435696763 -51 49863756;138024316686\
    7 -51 49863754;-8222031410013 -51 49863753;284070282803 -51 49863749;-28970404654093 -52 4\
    9863748;-26846718964951 -52 49863727;12454962811583 -52 49863725;-167672365305 -50 4986372\
    4;6296284915071 -52 49863723;2156551758507 -51 49863722;-24194075407413 -52 49863721;-9164\
    865792053 -52 49863717;-602965528319 -51 49863716;-5596350770049 -52 49863714;221880806517\
    55 -52 49863713;16035911683827 -52 49863695;-113348096557 -48 49863693;237219791847 -52 49\
    863692;-5516714335917 -52 49863691;-4246964731187 -51 49863685;10557530916285 -52 49863684\
    \x3b-7611001087483 -52 49863682;-16629591405713 -52 49863681;-5754839387227 -52 49863087;-\
    1884343242629 -49 49863085;-1131296135007 -48 49863055;2823988994477 -50 49863053;58904563\
    07813 -51 49863052;19918052654301 -52 49863021;2213900209479 -50 49863020;-12951088611363 \
    -51 49862991;6708382983889 -52 49862989;9678824458411 -51 49862988;-1150252031263 -51 4986\
    2987;1025847004383 -51 49862959;8245343277993 -50 49862957;15672533893743 -52 49862956;242\
    3587604965 -52 49862955;43831271568603 -52 49862954;-1934416596589 -52 49862953;-101941307\
    298623 -52 49862831;-16955327795023 -51 49862829;31804572277599 -52 49862828;1487834743916\
    7 -51 49862827;-15862030877373 -52 49862826;-4107829478593 -52 49862825;-12282432673251 -5\
    2 49862821;-3789064146159 -49 49862799;-12632740491209 -51 49862797;-39794409497819 -52 49\
    862796;-1552795490517 -52 49862795;1973125666445 -51 49862794;708569684687 -52 49862793;-2\
    006394188907 -48 49862789;-2775080234145 -52 49862788;6219619460463 -52 49862733;-35726136\
    469713 -52 49862732;-954316803605 -48 49862730;-83713135608223 -52 49862729;-2426715299900\
    3 -50 49862725;712467425835 -51 49862724;-41543684011665 -52 49862703;-487315596105 -47 49\
    862701;35716897924635 -52 49862700;3586928380429 -52 49862699;-25306732388319 -51 49862698\
    \x3b-8001156107275 -50 49862697;-23697438908083 -52 49862693;8483918523453 -50 49862692;16\
    99226522303 -51 49862690;22229740087993 -52 49862689;4081637448551 -52 49860015;1227895197\
    2255 -52 49860013;3873421910911 -51 49859951;11334373319135 -51 49859949;590745704461 -52 \
    49859948;-11168529757491 -52 49859947;9378855053207 -52 49859919;904497953463 -49 49859917\
    \x3b-1699385380527 -50 49859915;2178417529991 -50 49859887;28021653095951 -52 49859885;226\
    73805261485 -51 49859883;-12472400643725 -51 49859759;-3382272401703 -52 49859757;-2488051\
    866471 -51 49859755;18864561972483 -52 49859754;119477915615 -45 49859753;7918126072011 -5\
    2 49859749;-10966190640541 -52 49859727;16473277221069 -52 49859725;14407298741683 -52 498\
    59723;22374988532043 -52 49859722;38953910972049 -52 49859721;9070752365885 -52 49859717;1\
    75271404689 -47 49859716;10342515872685 -52 49859631;-13925537232321 -52 49859629;12414890\
    07081 -50 49859627;-7570063445851 -52 49859626;-12315071272547 -51 49859625;1501685564029 \
    -52 49859621;-13338097214225 -51 49859620;7539950704137 -52 49859617;1899435121799 -51 498\
    59599;-1099244557255 -49 49859597;-5138603844001 -52 49859595;456118837863 -50 49859589;12\
    798339330801 -52 49859588;-8322104589175 -51 49859585;14777194176013 -52 49858927;-1168229\
    221535 -49 49858924;-2698487006707 -52 49858923;4527627039341 -50 49858895;27175621674399 \
    -51 49858891;12034600626267 -51 49858735;-9469129064993 -51 49858731;6718510947875 -50 498\
    58730;2040212341547 -50 49858729;5580545153439 -50 49858725;-11564452063189 -52 49858703;-\
    30876547193481 -52 49858699;10387007345279 -52 49858698;17594073827887 -51 49858693;-94929\
    23956459 -52 49858692;-9399432455679 -52 49858607;-6105655423625 -51 49858605;-67237285228\
    827 -52 49858603;5605781719797 -52 49858602;-63472577090617 -52 49858601;5196924517667 -5\
    1 49858597;16004864320437 -52 49858596;-9479156348741 -51 49858593;15624351825643 -52 4980\
    6671;-11336079566645 -52 49806669;-12239709665767 -52 49806666;1212525980905 -48 49806575;\
    -2040144536499 -49 49806573;1858825510125 -50 49806572;-41886812339 -48 49806571;510238434\
    0393 -51 49806570;-1090534888703 -49 49806568;3078266837765 -52 49806567;977599635767 -50 \
    49806543;2041934231159 -52 49806538;18275138204397 -51 49806535;1320452504367 -49 49806534\
    \x3b3466550169777 -50 49806479;-18573643263709 -52 49806477;18142687702055 -52 49806475;-7\
    619551798253 -52 49806474;-22427049251833 -52 49806471;-6583937456177 -52 49806470;1001702\
    8098033 -52 49806415;-3269511672535 -50 49806410;-5641198353355 -52 49806408;-117896221630\
    9 -50 49806407;906866736665 -50 49806406;4807505414683 -52 49806351;-3154596199763 -52 498\
    06349;3132658334647 -52 49806347;-700933461273 -50 49806346;-906683973043 -51 49806343;-50\
    0559982887 -50 49806342;5235347985903 -51 49804719;7918998138647 -52 49804717;-11392785023\
    5 -48 49804655;-28858073326751 -52 49804653;1354264113853 -51 49804652;1157098005711 -50 4\
    9804651;408408954305 -49 49804623;-4874777022999 -49 49804621;29112019916553 -52 49804619;\
    -242208692389 -48 49804618;2048116064015 -50 49804527;15353661744929 -52 49804525;-1700187\
    5603031 -51 49804524;-13578554619915 -52 49804523;-7340313940935 -51 49804522;377070651593\
    9 -52 49804520;3824576583731 -52 49804519;55300609427 -48 49804495;702465199591 -50 498044\
    93;5973482000389 -51 49804491;-7995172728891 -52 49804490;10125881461165 -52 49804487;7724\
    622103577 -51 49804486;8883496547125 -52 49804463;175040268559 -49 49804461;2334872817462\
    1 -52 49804459;-9019504761353 -51 49804458;13779271293333 -51 49804455;8348466461739 -52 4\
    9804454;-1368939292275 -52 49804431;9507854036751 -50 49804429;-3319891758713 -51 49804427\
    \x3b-708081171431 -47 49804426;-3934814060527 -52 49804423;-7167814990055 -52 49804422;-40\
    14258725665 -52 49804367;21090486024673 -52 49804365;2428955009983 -52 49804364;-126352082\
    31091 -52 49804363;-19520208959631 -52 49804362;260743187067 -47 49804360;4325478717693 -5\
    1 49804359;4566116170203 -52 49804358;1250750467721 -50 49804303;10257041046857 -52 498043\
    01;2364977624473 -49 49804299;-1140151135723 -48 49804298;80432847435 -49 49804295;2324671\
    5461295 -52 49804294;4617348875617 -51 49803599;26083049254447 -51 49803597;-3510861339974\
    9 -52 49803594;-2970507830745 -51 49803503;-616818434045 -50 49803501;10133140393105 -51 4\
    9803500;227517527891 -48 49803499;14754336404441 -50 49803498;-4511924878537 -51 49803496;\
    616079992773 -49 49803495;-55108388643 -49 49803471;4170450942487 -50 49803466;-1397380042\
    43 -49 49803463;-445853349935 -50 49803462;22277402245051 -52 49803407;12898729857723 -52 \
    49803405;-6262226931749 -52 49803403;-8020107428819 -51 49803402;42131978206809 -52 498033\
    99;3967179679581 -50 49803398;138155490751 -45 49803343;6472237870867 -52 49803338;9993650\
    322163 -52 49803336;-2902899377455 -52 49803335;889440950039 -51 49803334;11796096185187 -\
    52 49798479;945972226363 -51 49798477;-8801055398181 -52 49798474;3732574993017 -51 497984\
    15;-3624516200357 -50 49798413;27754402860201 -52 49798412;20338206967999 -52 49798410;-10\
    603894124773 -51 49798408;1212525980905 -48 49798383;-43049190636315 -52 49798381;11171453\
    805165 -52 49798380;-41886812339 -48 49798379;6841695920153 -50 49798378;-14373427787917 -\
    51 49798376;3078266837765 -52 49798375;-2362747993289 -50 49798351;9262367730381 -51 49798\
    346;22791207638795 -52 49798344;7474655231763 -52 49798343;1167790257205 -49 49798342;-173\
    53164730397 -52 49798287;-31291523714873 -52 49798285;21011722211171 -52 49798284;12410257\
    280627 -52 49798283;-7829757474045 -52 49798282;-992809456993 -52 49798280;-8415176290453 \
    -52 49798279;-1212500756599 -52 49798278;-22296335377777 -52 49798277;-66588236415 -50 497\
    98276;10017028098033 -52 49798223;-17434160266169 -52 49798218;-10655749505711 -51 4979821\
    6;-1178962216309 -50 49798215"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 3584).take 485) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.rows.drop 0).take 485 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 485 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 596
    (certificateNumeral% "290398823986224614559961305128217476444252353772931373432223756253605\
    9061019225663335594260317675740099624401753782003142949920046774058739403188520546755315\
    6273217981301601636706123160664375438815330365314205236419928579639468625343330708967447\
    186567502303240809086271116488048853119981791043443740852442453")
    (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.take 111)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 3584).take 485) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1141765319771 -52 49798214;-14836556\
    789981 -52 49798212;28255892702211 -52 49798159;27708601721 -44 49798157;10470248183107 -5\
    1 49798156;-1708565613247 -51 49798155;-17982977943993 -52 49798154;-17132488643945 -52 49\
    798152;14439060301471 -52 49798151;-8427804877389 -52 49798150;13837749030107 -52 49798149\
    \x3b9729114460467 -52 49798148;1482656075615 -52 49798146;-11441209855545 -52 49798145;-55\
    08848845721 -51 49798144;13852292797779 -52 49796527;-16360219195239 -52 49796525;-6737990\
    77357 -52 49796495;16752414170737 -52 49796493;-175918704799 -49 49796492;-113927850235 -4\
    8 49796463;-17075159362279 -51 49796461;-7169440923943 -52 49796460;1157098005711 -50 4979\
    6459;-10021824555123 -51 49796431;-48478273292303 -52 49796429;-9679398406231 -51 49796428\
    \x3b17193921594311 -51 49796427;-1649467702585 -51 49796426;4056455042825 -52 49796367;630\
    396461777 -52 49796365;741567590219 -50 49796364;163772316077 -49 49796363;2132197116905 -\
    50 49796362;1049622393305 -50 49796360;2048116064015 -50 49796335;12131626920033 -51 49796\
    333;-5728292019115 -51 49796332;-13578554619915 -52 49796331;5108976578453 -52 49796330;-9\
    08520980499 -51 49796328;3824576583731 -52 49796327;-1371951027585 -49 49796303;-521532226\
    9335 -49 49796301;-15337699226099 -52 49796300;9490444745943 -51 49796299;10629501524595 -\
    51 49796298;-3447459722591 -50 49796296;-1381150600019 -51 49796295;1331121924631 -48 4979\
    6294;1492472226927 -49 49796271;-1019118267873 -48 49796269;1106809258717 -49 49796268;373\
    177165681 -48 49796267;-4121917269573 -49 49796266;3514391811971 -52 49796264;140975371833\
    89 -51 49796263;617663800827 -49 49796262;-18081037985063 -52 49796261;-5897882292249 -52 \
    49796239;35011285469175 -52 49796237;-23529271944731 -52 49796236;-5713231778565 -50 49796\
    235;-3344411965355 -52 49796234;18083338405429 -52 49796232;-1398918826149 -52 49796231;-5\
    085759520691 -51 49796230;-1298211851785 -48 49796229;-6694502724211 -51 49796228;-4014258\
    725665 -52 49796175;22808138435355 -52 49796173;7469891621759 -52 49796172;-1263520823109\
    1 -52 49796171;-35017974966523 -52 49796170;2394877688793 -50 49796168;4325478717693 -51 4\
    9796167;100266906471 -48 49796166;-1763614820799 -51 49796165;3402870523655 -52 49796164;3\
    176395304519 -51 49796111;-4127771470013 -51 49796109;459296102637 -49 49796108;1485065884\
    0283 -52 49796107;-11347262287909 -51 49796106;-13089515208467 -52 49796104;-620655190644\
    9 -52 49796103;1206456387281 -51 49796102;-15712144070545 -52 49796101;546122265889 -50 49\
    796100;-905898302361 -51 49796098;24868977492603 -52 49796096;-9387621583829 -52 49795407;\
    60566540705397 -52 49795405;1808574304649 -52 49795402;-1075547234759 -52 49795343;-118255\
    74567135 -51 49795341;231280688431 -47 49795340;11780813683183 -52 49795338;2138940912101 \
    -52 49795336;-2970507830745 -51 49795311;-12881885435265 -51 49795309;7492366903417 -50 49\
    795308;227517527891 -48 49795307;6047160437911 -49 49795306;-4751932655359 -50 49795304;61\
    6079992773 -49 49795303;-15476106680923 -52 49795279;15216494000451 -52 49795274;814404298\
    4203 -51 49795272;-15096720057457 -52 49795271;264577697729 -49 49795270;-8581325630483 -5\
    1 49795215;24427851577005 -52 49795213;2872316682417 -51 49795212;-12424333022983 -51 4979\
    5211;673464596223 -51 49795210;-1513001911521 -50 49795208;-4100378180243 -51 49795207;488\
    9597123643 -50 49795206;138155490751 -45 49795151;6472237870867 -52 49795146;999365032216\
    3 -52 49795144;-2902899377455 -52 49795143;889440950039 -51 49795142;-8616937680033 -51 49\
    794383;14149596011205 -52 49794381;-2150288584219 -51 49794378;-11870551982969 -52 4979428\
    7;1205770423819 -52 49794285;-9114784516755 -51 49794284;4556999973025 -51 49794283;226169\
    52030983 -51 49794282;-3503132418875 -50 49794280;1376240989611 -49 49794279;-506135740453\
    3 -50 49794255;10692082369505 -51 49794250;-20757900024477 -52 49794247;-76331123581 -48 4\
    9794246;-10899909884921 -52 49794191;-19472594259975 -52 49794189;1211843643251 -51 497941\
    87;545149981059 -50 49794186;37914365441 -48 49794183;913128482397 -49 49794182;1309606548\
    377 -51 49794181;-5728135493599 -52 49794180;-4383662858723 -51 49794063;2126489176055 -4\
    9 49794061;9754496005827 -52 49794059;65124241629 -46 49794058;6866089396787 -52 49794055;\
    7215769356815 -51 49794054;6198605828517 -52 49794053;-9556456990781 -52 49794052;80257581\
    70687 -52 49794049;14130891273619 -52 49794048;1014583926029 -51 49792431;-12139608666943 \
    -51 49792429;-4033448798163 -51 49792367;5730084386465 -51 49792365;-9877969151649 -52 497\
    92364;-175918704799 -49 49792363;-13690490989187 -51 49792335;-5899533580011 -51 49792333;\
    -9425886668279 -52 49792331;63999544749 -47 49792330;-544622761319 -50 49792239;-129771971\
    29781 -52 49792237;7272759308353 -50 49792236;-3928585747059 -52 49792235;10332615373967 -\
    51 49792234;-1992120876255 -51 49792232;5197772854167 -51 49792231;-10752358742381 -52 497\
    92207;-11133109738261 -50 49792205;-8303773734991 -52 49792203;12808252009237 -52 49792202\
    \x3b-36891811237367 -52 49792199;2924353293471 -51 49792198;-2102148219949 -52 49792175;-4\
    1802915519683 -52 49792173;-5057741927591 -52 49792171;-11425316635747 -52 49792170;110135\
    3304813 -52 49792167;10809023626617 -52 49792166;-1589620961141 -52 49792165;-47499123909\
    5 -49 49792143;-2245340973689 -50 49792141;-26173912246709 -52 49792139;-4371431221947 -5\
    1 49792138;10590758755573 -51 49792135;11026796661297 -52 49792134;6425174197605 -51 49792\
    133;3147487065135 -51 49792132;-2133901316291 -52 49792015;5750776607247 -52 49792013;-488\
    5796499241 -52 49792011;-13417179149671 -51 49792010;-5294267328001 -49 49792007;-13549112\
    043091 -52 49792006;-5372208442495 -50 49792005;-24424696384911 -52 49792004;217301444716\
    3 -51 49792000;-18622319335063 -52 49791311;8400442196503 -52 49791309;18458593852199 -51 \
    49791306;-1075547234759 -52 49791215;-11736911567155 -50 49791213;4851593413729 -51 497912\
    12;231280688431 -47 49791211;1140751568707 -52 49791210;-4991940432181 -51 49791208;213894\
    0912101 -52 49791207;-15035239571779 -52 49791183;-1465309769497 -52 49791178;230926994489\
    3 -52 49791175;975008745393 -50 49791174;-39440053506017 -52 49791119;5764560859641 -51 49\
    791117;-12841805749383 -52 49791115;4346786012521 -50 49791114;-56384742213379 -52 4979111\
    1;461208722031 -49 49791110;3309208170531 -52 49732943;5413515813369 -51 49732941;10404472\
    182245 -52 49732938;5050317253249 -50 49732879;-909987050097 -51 49732877;14994746028871 -\
    52 49732876;16616114896219 -52 49732874;3032683587435 -51 49732872;-4017552570617 -52 4973\
    2845;9005756250423 -52 49732844;-110729754793 -52 49732842;2559805965037 -51 49732840;-239\
    0315303753 -51 49732751;-23325766065869 -52 49732749;-2041557426339 -51 49732748;153324063\
    5471 -51 49732747;1618938188471 -52 49732746;2120939548277 -50 49732744;-1142755568263 -5\
    2 49732743;-6870100002451 -51 49732741;811537112351 -52 49732740;257211914721 -48 49732682\
    \x3b6652055199021 -52 49732680;-60071815043 -47 49732676;13357390463929 -51 49732623;16648\
    227089261 -52 49732621;3933970568371 -51 49732620;4236898722245 -52 49732619;785011007015\
    1 -52 49732618;-271865358733 -48 49732616;3739707130181 -52 49732615;1070637746875 -51 497\
    32613;-30115456715 -46 49732612;-2282723910167 -52 49732610;1373939217101 -50 49732609;-17\
    40906829465 -52 49732608;3783053921337 -50 49730991;570617950411 -47 49730959;543113830862\
    1 -51 49730895;-11298073207853 -51 49730893;-19897409415003 -52 49730892;-31409814989 -52 \
    49730890;1720022505155 -51 49730831;3874984283637 -52 49730829;1959460942421 -50 49730828;\
    -3427051550469 -52 49730826;10477884697155 -52 49730824;10442519143261 -52 49730797;-53567\
    2877685 -51 49730796;-290868033127 -51 49730794;-3913714778281 -52 49730792;3194608895919 \
    -52 49730735;14539957411571 -51 49730733;9515059272405 -51 49730732;4329655884053 -51 4973\
    0730;-10757320568425 -52 49730728;166047356887 -50 49730727;7343741727807 -51 49730725;123\
    7335615285 -48 49730703;-6844883143 -49 49730701;-21825151383169 -52 49730700;-20239911102\
    405 -52 49730698;-16069356985639 -52 49730696;-1480115770463 -51 49730695;20343515303697 -\
    52 49730693;4804471848631 -51 49730692;5894097391449 -52 49730637;2540811024829 -52 497306\
    36;3195836224771 -52 49730634;-221337313437 -49 49730632;-1998722369477 -51 49730629;65421\
    07649025 -52 49730628;-8053312307987 -52 49730575;15452650636033 -52 49730573;410587572483\
    7 -52 49730572;-12761364787117 -51 49730570;-1338719326647 -48 49730568;15570395706237 -5\
    2 49730567;-929136889013 -52 49730565;151177808799 -52 49730564;-14492304732799 -52 497305\
    62;15229455578203 -52 49730560;13621319257985 -52 49728847;-14978020508643 -52 49728845;-3\
    236815081553 -50 49728842;3350543191199 -50 49728751;5343966401905 -52 49728749;-159361960\
    9207 -52 49728748;1934581128549 -50 49728747;-11657513685953 -51 49728746;5131557335479 -5\
    0 49728744;-1695235558043 -50 49728743;2198494356529 -50 49728655;-11280189631103 -52 4972\
    8653;-9292636697729 -52 49728651;-6728874090969 -51 49728650;16496127219043 -52 49728647;-\
    1189436540591 -52 49728645;425837357045 -51 49728644;9013022590311 -51 49728527;7881973855\
    81 -50 49728525;-12821899976271 -52 49728523;7261148983001 -51 49728522;6149375406747 -51 \
    49728519;454333304041 -49 49728517;-1130768230825 -49 49728516;-11690362830225 -52 4972851\
    3;1480733314095 -50 49728512;-9355391744679 -51 49726895;-14760281043439 -52 49726831;7174\
    298612531 -52 49726799;13414567444257 -51 49726797;524080990269 -51 49726795;-905858265829\
    7 -52 49726794;-2327188907213 -50 49726703;1592848588285 -50 49726701;13163221256989 -52 4\
    9726700;1373070910381 -51 49726699;31593204244117 -52 49726698;453890927423 -50 49726696;2\
    9265050160941 -52 49726695;6493462609547 -52 49726639;-12725759893133 -52 49726637;2591116\
    938035 -51 49726635;16651514454879 -52 49726634;29029956999153 -52 49726631;-139069448925\
    5 -50 49726629;-1184202320307 -49 49726607;11889432166169 -52 49726605;5195173460273 -50 4\
    9726603;7168004558815 -50 49726602;2880784755055 -49 49726599;58500109777 -52 49726597;173\
    82233662269 -52 49726596;-1111976388679 -52 49726479;1960207485867 -51 49726477;-200943272\
    60521 -52 49726475;-18679468062979 -52 49726474;-16746923337633 -51 49726471;317795490416\
    1 -51 49726469;12575887472271 -52 49726468;-3013604720241 -52 49726464;-32183227721729 -5\
    2 49274159;-4120948390075 -52 49274157;-2532277619047 -50 49274153;-5505198768501 -50 4927\
    4127;-126060239309 -52 49274125;189028197965 -51 49274124;-4411628249425 -52 49274121;1315\
    03661879 -47 49274120;338085726219 -49 49274093;-4455375355237 -50 49274092;-883352555341\
    1 -50 49274089;2370137154489 -52 49274088;4989446195195 -51 49274063;-5077659289035 -52 49\
    274057;9709683795569 -52 49274056;2010994161709 -52 49274055;25885711600843 -51 49274031;2\
    219924825861 -52 49274025;20030053415063 -52 49274024;-1908570375 -51 49274023;-3488607279\
    01 -49 49274022;1099854544165 -51 49274021;500568900095 -49 49273999;-16428940813289 -52 4\
    9273993;-3742626179243 -52 49273992;1189215715247 -51 49273991;8080272418851 -52 49273990;\
    293310491453 -45 49273989;7825181646867 -51 49273988;-2918490661189 -49 49273929;-15593469\
    171995 -52 49273928;-2095919844527 -51 49273926;11885972595 -51 49273925;-6791533680789 -5\
    1 49273924;-2288326433707 -48 49273871;4763811563067 -51 49273869;-33391413763931 -52 4927\
    3868;-2329152866299 -51 49273867;455350111035 -51 49273865;-17515326212735 -52 49273864;-1\
    441687077563 -49 49273863;2020480027559 -51 49273862;-661679398949 -51 49273861;-313190017\
    5215 -49 49273860;-752650604191 -49 49273858;-3220675346435 -51 49273857;-5500368867911 -5\
    0 49273856;4654062381067 -49 49272239;1037117170131 -51 49272207;522178481609 -51 49272111\
    \x3b-12120023916851 -51 49272109;7967496710649 -51 49272108;-13871060255155 -51 49272105;-\
    24413250950111 -51 49272079;-8171108859487 -51 49272077;-2752174820147 -50 49272076;-14817\
    88911713 -48 49272073;-6681516609699 -50 49272072;865024435223 -50 49272045;-326807126416\
    9 -51 49272044;-5389762461523 -51 49272041;-2160651925559 -51 49272040;-1124160445519 -47 \
    49272015;-1567856324479 -51 49272009;-139670998247 -47 49272008;-1447311837291 -49 4927200\
    7;-3070254702763 -51 49271983;-924076634843 -51 49271981;438205128953 -47 49271980;-218987\
    4374837 -49 49271977;4026990238025 -50 49271976;14903874845399 -51 49271975;9779980582605 \
    -51 49271974;-7567137681379 -50 49271973;4246377488595 -50 49271951;17243076870019 -51 492\
    71949;-2585906955879 -51 49271948;7664998781765 -50 49271945;13421286481707 -51 49271944;-\
    757532485341 -51 49271943;1565240645561 -50 49271942;-7747348782811 -50 49271941;-55207028\
    90899 -50 49271940;1049359744539 -51 49271885;-554842876339 -51 49271884;-2378238465795 -4\
    9 49271881;187257708391 -48 49271880;-4952993268117 -51 49271878;427521749265 -48 49271877\
    \x3b245362877335 -50 49271876;379232492773 -46 49271823;23161807472423 -51 49271821;138529\
    6281215 -47 49271820;269447663337 -51 49271817;-322146144473 -47 49271816;4859067556645 -5\
    0 49271815;1753800365791 -51 49271814;1030218639821 -50 49271813;10169534352279 -51 492718\
    12;-5516819422715 -51 49271810;76412964941 -50 49271808;8510382933541 -52 49270063;1250951\
    113947 -50 49270061;-4232944491433 -51 49270057;-951286713117 -52 49269999;7362525886791 -\
    51 49269997;430284374739 -52 49269996;-1029998532375 -51 49269995;-33471945106661 -51 4926\
    9993;-2088910802501 -51 49269992;4596292310717 -52 49269991;-1130943330129 -52 49269967;-7\
    60784152639 -51 49269961;11016396688025 -51 49269959;-96964016367 -45 49269935;-2497915653\
    271 -51 49269929;26027372290339 -52 49269927;-6666963376197 -52 49269926;-14304064050529 -\
    51 49269925;429059403933 -50 49269903;10118163170065 -52 49269897;1110852180043 -49 492698\
    95;2911497470877 -50 49269894;-5578615783343 -51 49269893;2551123661979 -51 49269892;-1449\
    8432347659 -51 49269775;-16422936931709 -52 49269773;-2721827087009 -51 49269771;-16421127\
    207789 -51 49269769;-9742907168817 -51 49269767;-1610501485169 -49 49269766;-419829930703\
    1 -51 49269765;909832362521 -47 49269764;9481856267639 -51 49269761;-5342347291227 -51 492\
    69760;15940297303001 -51 49268143;15146777744263 -51 49268079;4195489475131 -50 49268015;-\
    9497067813039 -51 49268013;-1650064677945 -48 49268011;-231977688349 -49 49268009;24197930\
    56429 -50 49267951;-4241888924601 -49 49267949;-8260335537937 -50 49267948;-2819236921795 \
    -51 49267947;-1074462937631 -47 49267945;-10619516580847 -51 49267944"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 4069).take 490) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows).drop 485).take
        490 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 485 490
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 651
    (certificateNumeral% "302181414705685520730342069018890227777443587233803265183873243090437\
    39713650001106560089384750499217481248228113853249010529774250646")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 111).take 161)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 4069).take 490) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1975793506961 -50 49267943;-47915123\
    0181 -50 49267919;-554102547265 -50 49267913;-500398902823 -49 49267911;1989691213035 -51 \
    49267887;-12409329373685 -51 49267885;-13127124554545 -51 49267883;-2875774211239 -51 4926\
    7881;12784895122341 -51 49267879;-801791741933 -48 49267878;1014794692359 -51 49267877;-93\
    34070772871 -51 49267855;8282099367027 -51 49267853;8416149406887 -51 49267851;-1659773616\
    565 -50 49267849;27374757581 -46 49267847;683583828547 -49 49267846;-10122992513229 -51 49\
    267845;-108705803689 -45 49267844;17598274818913 -51 49267727;-458070606351 -50 49267725;-\
    851523705 -43 49267723;-8042884866873 -51 49267721;-7825459076299 -51 49267719;-1090994404\
    1083 -51 49267718;-2503195919885 -50 49267717;20313679165731 -51 49267716;419512679811 -4\
    7 49267712;-4479692983861 -52 49265967;3334927417463 -51 49265965;-215346639077 -48 492659\
    61;3811914484821 -50 49265903;-1604061686217 -52 49265901;-2116072086437 -49 49265900;3833\
    827636633 -51 49265899;66237141034539 -52 49265897;9125698138477 -52 49265896;-17229577837\
    125 -52 49265895;-3008459162845 -51 49265871;-5755204603943 -51 49265865;548375587345 -49 \
    49265863;-2728175556219 -51 49265839;404929418049 -51 49265833;-24888697338509 -51 4926583\
    1;644218575767 -48 49265830;7989757073921 -50 49265829;-3968841410951 -52 49265743;1090764\
    1665619 -51 49265737;12034856984857 -51 49265736;12161639212511 -51 49265735;-263383794952\
    27 -52 49265734;2106041272899 -51 49265733;-18120329917249 -52 49265731;-9055800069755 -5\
    1 49265730;12878756467239 -52 49265679;5711443056569 -51 49265677;11722795158087 -51 49265\
    675;2456538793577 -50 49265673;-475321395057 -50 49265671;-676068946351 -50 49265670;-1016\
    0614016469 -51 49265669;-16848596658239 -51 49265666;1016034063987 -50 49265665;-432549390\
    3639 -52 49265664;-123215815977 -44 49264047;-33261077736821 -52 49263983;-6136410253841 -\
    51 49263919;25939499995147 -51 49263917;71846876490815 -52 49263915;29508013847985 -52 492\
    63913;-5534249272739 -51 49263855;3734855958979 -52 49263853;-48349170579727 -52 49263852;\
    928725848225 -52 49263851;26742227204559 -52 49263849;-437290469015 -49 49263848;-28305533\
    92957 -52 49263847;5412897678891 -51 49263823;5290485149999 -52 49263817;4440272099549 -5\
    1 49263815;-24939232987349 -52 49263791;-34263578213673 -52 49263789;-33206279275037 -52 4\
    9263787;-9122677105225 -50 49263785;-5064848578115 -49 49263783;-8163811284117 -52 4926378\
    2;30627071596167 -52 49263781;-4642799855705 -50 49263695;56753158313265 -52 49263693;1462\
    3714626637 -52 49263692;-48771823879775 -52 49263691;-10837874509427 -52 49263689;-1751111\
    839165 -50 49263688;31043291774243 -52 49263687;18054660017881 -51 49263686;-4303624730580\
    9 -52 49263685;-1058993666815 -51 49263683;2153251649705 -52 49263682;-8692510873409 -51 4\
    9263631;-2277440396277 -52 49263629;-17643752080773 -51 49263627;944458252055 -47 49263625\
    \x3b10862632874283 -52 49263623;7142888836079 -52 49263622;-68004241565 -46 49263621;-1196\
    2034229791 -52 49263618;-2286439488517 -51 49263616;-4446293613017 -51 49214895;4505342257\
    8425 -52 49214893;-527408288375 -51 49214831;-2265363270293 -50 49214829;73086443600981 -5\
    2 49214828;-967145084261 -51 49214827;1404579894221 -51 49214767;-12773511394731 -51 49214\
    765;-7251491221539 -50 49214763;32128825373777 -52 49214761;10865276276721 -52 49214703;-9\
    54719610643 -49 49214701;20410381969617 -52 49214700;10193908485709 -52 49214699;-72627703\
    93829 -52 49214697;46810462436477 -52 49214696;1261043888493 -49 49214695;-31832659515459 \
    -52 49214639;66596379343 -43 49214637;-4061222549887 -50 49214635;2103820795809 -51 492146\
    33;-7183303643201 -52 49214631;87127173355185 -52 49214629;1151703383 -50 49214607;1683429\
    7682225 -51 49214605;1781885625127 -52 49214603;-7557703659779 -50 49214601;-753240415262\
    3 -51 49214599;31912078119409 -51 49214597;33037496083307 -51 49214596;-1306661042217 -50 \
    49214543;29586990219329 -51 49214541;13050216651487 -51 49214540;112683965289 -47 49214539\
    \x3b-9471313767599 -51 49214537;-5662238472765 -52 49214536;9241830933977 -51 49214535;312\
    3454032685 -48 49214533;853574175901 -49 49214532;14991105667899 -50 49214531;-85322553181\
    5 -48 49214530;-599704745289 -49 49214479;17883121434093 -51 49214477;11755584386463 -52 4\
    9214475;-14357072424627 -51 49214473;2261024181227 -51 49214471;-1947461599069 -50 4921446\
    9;16223856772305 -50 49214468;2069189414357 -50 49214466;17584545738547 -51 49214464;23669\
    56686261 -49 49208623;4607998368161 -51 49208621;-12562820937059 -51 49208617;250140545357\
    9 -50 49208591;-12091597265 -42 49208589;9384024539403 -51 49208588;860974295661 -47 49208\
    585;-527420621623 -50 49208584;709306454089 -51 49208557;-18102557202085 -51 49208556;-380\
    2113275307 -51 49208553;6761956835823 -50 49208552;-174719369081 -46 49208495;414264342932\
    7 -48 49208489;-8361331919605 -50 49208488;-1242015212959 -49 49208487;-1536349629759 -48 \
    49208485;1754434639129 -48 49208463;2822909759629 -48 49208457;-4887613929341 -49 49208456\
    \x3b-1698160973281 -50 49208455;-35389638032637 -51 49208453;3783404432745 -50 49208452;40\
    27277191367 -50 49208393;680213968367 -49 49208392;1331879324915 -51 49208389;370945137098\
    9 -50 49208388;5873027602847 -49 49208335;-11507791585411 -51 49208333;-19364273264447 -5\
    1 49208332;1760972211265 -51 49208331;-1724894856161 -51 49208329;6597589266311 -49 492083\
    28;-7152235243075 -51 49208327;-7076326337959 -49 49208325;7970119146799 -50 49208324;1366\
    314946603 -47 49208322;10195481899079 -50 49208321;22652935550567 -51 49208320;-1109581984\
    5645 -50 49206703;8693806909187 -51 49206701;-2893076280431 -49 49206671;-2275946897631 -4\
    9 49206669;-10671686199119 -51 49206639;-4106889098679 -49 49206637;13467384692901 -51 492\
    06636;10416316338049 -51 49206635;1628311584255 -48 49206575;-2559532800495 -49 49206573;1\
    740122074375 -51 49206572;-21752467007597 -51 49206571;-540241798249 -48 49206569;-5330183\
    661049 -51 49206543;2684969232439 -51 49206541;-2207024582129 -49 49206540;13675545104465 \
    -50 49206539;-2014562847307 -49 49206537;8941912583945 -51 49206536;11677348320603 -51 492\
    06511;-8280891260847 -50 49206509;1794436700805 -49 49206508;3310593220137 -49 49206507;-1\
    32368165887 -51 49206505;-14280675430671 -51 49206504;8132551912905 -51 49206503;-50792120\
    99609 -50 49206447;16968754036287 -50 49206445;-22431172745815 -51 49206444;2988405494791\
    3 -50 49206443;-3217781164273 -50 49206441;-70465835062645 -51 49206440;-28753796248365 -5\
    1 49206439;-5988368889017 -51 49206437;-11294236021677 -51 49206415;8988959599987 -50 4920\
    6413;6498003592203 -49 49206412;11351409149481 -51 49206411;13817639934559 -50 49206409;12\
    4831873547 -42 49206408;9304183559213 -50 49206407;14138759208273 -50 49206405;41362996296\
    87 -50 49206404;-7593311073701 -51 49206351;12917876813731 -51 49206349;25343946627329 -5\
    1 49206348;-257304991355 -49 49206347;1825702688019 -47 49206345;37312125267269 -51 492063\
    44;6969341284987 -51 49206343;-5954057987187 -51 49206341;46140757362895 -51 49206340;-818\
    3234097587 -51 49206338;3634932059881 -49 49206287;29437877401931 -50 49206285;-2347614034\
    481 -49 49206284;-17762556110737 -51 49206283;8046784653437 -49 49206281;-3185842793695 -4\
    9 49206280;-48800347370501 -51 49206279;-69028795465987 -51 49206277;55838975975963 -51 49\
    206276;4691550859415 -51 49206274;-292022988491 -45 49206272;9205344017537 -51 49204527;23\
    67579450193 -48 49204525;2497214918081 -49 49204521;9876207253851 -51 49204463;79153673759\
    45 -50 49204461;-24744614691347 -51 49204460;-1219700541199 -50 49204459;-19515588120309 -\
    51 49204457;760724803701 -51 49204456;-4507362666875 -50 49204455;11264626742053 -51 49204\
    399;-28950283568933 -51 49204393;14882285534935 -51 49204391;22559486733521 -51 49204389;8\
    95142350453 -51 49204367;10132053007319 -51 49204361;45654370569 -50 49204359;-27640689150\
    5 -51 49204357;-2532007915775 -50 49204356;8398428696823 -50 49204239;-7234739601609 -50 4\
    9204237;5734929271051 -51 49204235;-40499705281087 -51 49204233;-13828450484551 -51 492042\
    31;-8399303477023 -49 49204229;-16580992101 -41 49204228;9300720967129 -51 49204225;398371\
    9635273 -51 49204224;-10994567916337 -51 49202607;44161205104947 -52 49202605;-92593274597\
    31 -51 49202543;-962641052351 -50 49202541;61672704830797 -52 49202540;-18229708179 -51 49\
    202479;17493831089891 -51 49202477;-1104826855719 -48 49202475;28305469179911 -52 49202473\
    \x3b3222928619341 -50 49202415;-13858763938913 -49 49202413;24047792177841 -51 49202412;-1\
    1403395078237 -51 49202411;-1595079242311 -51 49202409;13346669591757 -49 49202408;1088317\
    9744463 -51 49202407;755210152919 -49 49202351;-21483102916481 -50 49202349;-2536261050982\
    9 -51 49202347;-3134646502425 -47 49202345;-8156225126267 -51 49202343;70250060922403 -52 \
    49202341;-4816448041017 -50 49202319;-5661967173323 -50 49202317;-19535795860851 -51 49202\
    315;2453963796361 -49 49202313;-32497955037641 -51 49202311;-20022096746321 -50 49202309;2\
    1358467692741 -51 49202308;16043416768491 -51 49202191;10191665932443 -50 49202189;2456250\
    6751577 -51 49202187;-19514912810719 -51 49202185;46419316967089 -51 49202183;100122737817\
    35 -49 49202181;-12674403190809 -51 49202180;66834301908377 -52 49202176;2882315666613 -5\
    2 49200431;22993684045529 -51 49200429;-4034362499167 -49 49200425;3035629768669 -52 49200\
    367;-2167856985073 -52 49200365;62787680147 -49 49200364;-5300594056429 -50 49200363;31026\
    056129907 -51 49200361;-8316114240683 -52 49200360;-5094391356085 -52 49200359;22319622417\
    637 -52 49200303;-61463764138027 -52 49200297;5441516821009 -51 49200295;-1401987865561 -4\
    9 49200293;-1479962927657 -49 49200207;1407934213907 -50 49200201;4630737860149 -50 492002\
    00;-2067906906591 -49 49200199;43232191959643 -52 49200197;13434278980883 -51 49200195;-11\
    033615526291 -51 49200194;-1458954841531 -47 49200143;10796541542303 -52 49200141;-8079947\
    90285 -48 49200139;4917279652513 -50 49200137;-22834003289419 -52 49200135;-6051340305789 \
    -48 49200133;14380789170339 -50 49200130;-14517418761275 -52 49200129;395932727489 -52 492\
    00128;-6781280551335 -51 49198511;550909843795 -47 49198447;-20692103444477 -52 49198445;-\
    2285563489285 -52 49198444;15135845901141 -52 49198443;-4565421658309 -52 49198383;5252529\
    1883335 -52 49198381;64819694643241 -52 49198379;-13101724457161 -52 49198377;298684076491\
    7 -52 49198319;3722578339437 -52 49198317;4357746773253 -52 49198316;7790578559929 -51 491\
    98315;20684867587421 -52 49198313;11340551884897 -52 49198312;-14874401144847 -52 49198311\
    \x3b34279778722265 -52 49198255;-21540088852327 -52 49198253;-64827092019461 -52 49198251;\
    -12496434186543 -52 49198249;90428973695403 -52 49198247;607666424321 -46 49198245;1030468\
    2865113 -52 49198159;6235351353125 -50 49198157;1175545395511 -50 49198156;-3293916072571 \
    -50 49198155;7630715438259 -50 49198153;-1890984022553 -50 49198152;-12215331409135 -52 49\
    198151;57266342198667 -52 49198149;-12297062398249 -50 49198147;22295388253061 -52 4919814\
    6;-18440531753725 -52 49198095;17576668519609 -51 49198093;15700358852817 -52 49198091;178\
    17986260067 -51 49198089;-12277442453477 -51 49198087;9533396357105 -49 49198085;553352038\
    32391 -52 49198082;-36087692366321 -52 49198080;1275389906125 -51 46005679;-2955462125511 \
    -52 46005677;-2923468093699 -51 46005615;1576736970785 -52 46005613;-469982338661 -48 4600\
    5611;-4801294203095 -50 46005583;42044647912781 -52 46005581;-287639889637 -52 46005579;-1\
    0660752919241 -52 46005578;-15386850736985 -52 46005551;2073897960697 -49 46005549;6159580\
    271817 -52 46005547;-3048960373723 -52 46005546;-2275232975473 -52 46005545;-143930847797\
    7 -50 46005517;-7336233393961 -52 46005515;19291302130905 -52 46005514;-364037709795 -50 4\
    6005513;-12638115614047 -50 46005455;-11752515027825 -52 46005453;-20611844825963 -52 4600\
    5451;6417091669959 -50 46005450;4491019741151 -52 46005449;-986910527813 -51 46005448;1052\
    8742426861 -52 46005446;12227569976675 -51 46005423;-3888098983643 -50 46005421;3514732958\
    4123 -52 46005419;2015538492643 -51 46005418;1459034649853 -49 46005417;-7299014470829 -5\
    2 46005416;9051893099583 -52 46005414;-2777242793513 -51 46005391;-13154806967629 -52 4600\
    5389;-3254521887339 -51 46005387;14735701307195 -52 46005386;4386585708007 -52 46005385;-1\
    1314583029809 -52 46005384;-11284337708539 -52 46005382;603021865319 -52 46005327;15678522\
    4333 -47 46005325;-2213828464999 -51 46005323;-903013114845 -50 46005322;59641804411 -50 4\
    6005321;-10991500463707 -52 46005320;-8476964549139 -51 46005318;2972453582277 -52 4600529\
    5;-2834298672375 -51 46005293;-6217936269383 -51 46005291;-4116927469153 -52 46005290;1551\
    7436875571 -52 46005289;8197363454099 -51 46005288;-125678859603 -46 46005286;134267632182\
    3 -51 46005263;-1312290481935 -50 46005261;17411477331793 -51 46005259;-10531468879389 -5\
    2 46005258;-2169011451383 -51 46005257;-3862403320357 -51 46005256;3524967534573 -51 46005\
    254;-5771385706775 -51 46004655;1544953114689 -50 46004653;-12616214951929 -52 46004591;-1\
    4575813201279 -51 46004589;26951381694161 -52 46004587;10598563511757 -52 46004559;9719536\
    54331 -48 46004557;30632295984367 -52 46004555;-4155289356867 -51 46004554;-1285953992721\
    3 -52 46004527;41987438055 -50 46004525;-712505653411 -49 46004523;-5834583106773 -52 4600\
    4522;-304511247309 -52 46004521;3233330797975 -52 46004493;-3286472826709 -50 46004491;-15\
    499928460173 -52 46004490;-5448555996047 -52 46004489;1510349115691 -51 46004431;-35668340\
    96559 -52 46004429;-2440591037127 -50 46004427;14487625112629 -51 46004426;-1433332985223 \
    -51 46004425;3874558858517 -52 46004424;-5968905419405 -51 46004422;5203449282759 -52 4600\
    4399;1553659932043 -48 46004397;-4823006626467 -51 46004395;9761095049691 -52 46004394;-11\
    62505145983 -50 46004393;4696499666817 -52 46004392;-8968661449157 -52 46004390;-162952277\
    5813 -49 46004367;19490439996609 -52 46004365;-17154159288765 -52 46004363;4944127049511 -\
    51 46004362;-78091229185 -47 46004361;4452841789679 -51 46004360;2683519677715 -52 4600435\
    8;-5412858483247 -52 46004303;-7518376564229 -52 46004301;23202863141631 -52 46004299;1131\
    9740939603 -52 46004298;-210277064811 -49 46004297;-6662900822155 -51 46004296;24720000733\
    75 -51 46004294;15626229473317 -52 46004271;8795891562567 -52 46004269;822177868589 -51 46\
    004267;25981180794005 -52 46004266;-467674424091 -51 46004265;5775039023453 -52 46004264;1\
    048113182321 -48 46004262;-3656131076263 -50 46003631;18215737806829 -52 46003629;95281059\
    7873 -51 46003565;-1676553761779 -52 46003563"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 4559).take 510) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows).drop 463).take
        510 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 463 510 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 630
    (certificateNumeral% "434105586848679989422931915840416085640648467591715774777061949232389\
    4255402873800354430822123114306426121726088102955398886600031091051316754724427366440218\
    271224854052626657386779553113733902199578694390139394226237471772274201074160981")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 272).take 120)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 4559).take 510) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-10473417660723 -52 46003375;17902269\
    85431 -50 46003373;25996467442897 -52 46003371;1033697209161 -51 46003370;2099277693193 -5\
    2 46003365;-18259675084639 -52 46003343;-6506517880859 -52 46003341;-974639693607 -52 4600\
    3339;522410957171 -48 46003338;-3878678932773 -52 46003336;-2914480421401 -50 46003333;-21\
    197210093453 -52 46003311;-45275930171985 -52 46003309;18338750169445 -52 46003307;5761912\
    620963 -52 46003306;-638087124373 -49 46003304;-21402499929651 -52 46003301;1619539984505 \
    -50 46003300;-2826474808911 -52 46003299;-19315316669 -45 46003279;-10530262178177 -51 460\
    03277;19011565538205 -52 46003275;72014334739 -49 46003274;2023266631427 -50 46003273;-773\
    247748345 -49 46003272;10557499352035 -52 46003270;4138034396125 -50 46003269;188806323388\
    5 -52 46003268;6177102147195 -51 46003267;9199334548481 -51 46003266;-4477836200557 -49 46\
    003213;-2356659804473 -52 46003211;-3692900651845 -52 46003205;-11922374400591 -51 4600320\
    4;-329290217845 -52 46003203;337850277123 -51 46003202;16095543340301 -52 46002607;-258736\
    0003451 -50 46002605;22112212450087 -50 46002541;10594501294445 -52 46002539;2668455489704\
    1 -51 46002351;-4160881863681 -51 46002349;85583114756509 -52 46002347;-17903059426413 -5\
    2 46002346;75392078759733 -52 46002341;20508680385263 -52 46002319;11043453155973 -52 4600\
    2317;-25888988839661 -52 46002315;7241678314875 -51 46002314;332836906659 -48 46002312;-97\
    06453102831 -51 46002309;-17181929785287 -51 46002287;-9196793466883 -52 46002285;-7824190\
    27105 -46 46002283;986601638275 -51 46002282;4115643550607 -51 46002280;31206045306939 -5\
    1 46002277;-25663567143171 -52 46002276;6663824986403 -50 46002275;-22600893051187 -52 460\
    02255;-41729117664105 -52 46002253;-61983613001635 -51 46002251;10143958523273 -50 4600225\
    0;10994825019779 -51 46002249;125785439827 -48 46002248;22101054750965 -52 46002246;225709\
    70364721 -50 46002245;-6250386649693 -51 46002244;13762099386419 -52 46002243;-59697493340\
    33 -52 46002242;-6874605413197 -52 46001583;-10916440063247 -52 46001581;-3989249898897 -5\
    1 46001519;-9923087653711 -50 46001517;-9922044227893 -51 46001515;3853657225159 -52 46001\
    327;-6686802138683 -51 46001325;22201246215425 -52 46001323;-535774244141 -49 46001322;109\
    42915167941 -52 46001317;-3024267619909 -50 46001295;-2159372352841 -51 46001293;156578145\
    92321 -51 46001291;-16469126131941 -52 46001290;-1899914472965 -50 46001289;1089879247712\
    7 -52 46001285;-22436644673069 -52 46001284;10700198564843 -52 46001261;-11384994882633 -5\
    1 46001259;-1395355154207 -52 46001258;-11420218757939 -52 46001257;-1023489772227 -49 460\
    01253;5960407922253 -52 46001252;-4096664977615 -51 46001199;-9665079675337 -52 46001197;-\
    1448397623231 -47 46001195;354328142647 -47 46001194;3491411295969 -50 46001193;1796767414\
    459 -51 46001192;-189059615257 -45 46001190;35509010429121 -52 46001189;-11963168838027 -5\
    2 46001188;5221073465895 -52 46001187;-813012127161 -50 46001185;-1203764954055 -49 460011\
    67;6420643556667 -52 46001165;-1311460739267 -50 46001163;-5027916299787 -51 46001157;-635\
    80088911 -47 46001156;1586622517279 -49 46001155;-281549811821 -49 46001153;-1091971017898\
    1 -51 46000559;-16573387637093 -51 46000557;16411248526555 -51 46000495;-67480764247599 -5\
    2 46000493;128368141137897 -52 46000491;37571009276147 -51 46000303;-5653426356907 -49 460\
    00301;70932259936049 -52 46000299;31975538515843 -52 46000298;-35782808560997 -52 46000293\
    \x3b1761407260489 -47 46000271;4609338670797 -51 46000269;35787971235585 -52 46000267;6336\
    284222237 -50 46000266;7800079160499 -51 46000265;-22842357405537 -52 46000261;-6174544018\
    675 -50 46000260;-20096468194179 -52 46000237;1689336108531 -50 46000235;-11631630068451 -\
    52 46000234;-19591139811331 -51 46000233;-6695743867237 -52 46000229;5638191072311 -52 460\
    00228;4334266208611 -50 46000175;42271180130295 -52 46000173;39040838847305 -49 46000171;-\
    13872668972593 -50 46000170;294597893763 -47 46000169;-8476826054927 -51 46000168;45446103\
    22071 -50 46000166;-9457543233889 -49 46000165;9560836950797 -52 46000164;6855023472133 -5\
    2 46000163;25425351781919 -52 46000161;-4010712442095 -50 45936047;-1325948427101 -51 4593\
    6045;-382279690769 -51 45935983;-9100268956213 -51 45935981;-45370545869493 -52 45935979;9\
    355336294217 -50 45935951;-5867311240791 -51 45935949;14563117587297 -51 45935947;-2726280\
    4681183 -52 45935919;52267709433595 -52 45935917;39004922705 -49 45935915;-3121737368537 -\
    49 45935791;-17124839068627 -51 45935789;-54307247023423 -52 45935787;-942404956841 -52 45\
    935786;-21404956060243 -52 45935785;10711800909449 -52 45935781;22541116761069 -52 4593575\
    9;14048651471503 -52 45935757;52270082530313 -52 45935755;-2313757503401 -52 45935754;6406\
    661017103 -52 45935753;-33710314961001 -52 45935749;-12336163287195 -51 45935748;104617868\
    35091 -52 45935725;15652684422311 -52 45935723;-1047726737707 -48 45935722;2052871727093 -\
    50 45935721;-3741050259697 -52 45935717;-14587556905179 -52 45935716;21053902261851 -52 45\
    935663;-34367650000711 -52 45935661;5807662465611 -52 45935659;-8676478071801 -52 45935658\
    \x3b-26620827299775 -52 45935657;-1145796730633 -51 45935653;480713755367 -52 45935652;-38\
    84353739889 -50 45935651;5719561431557 -51 45935649;49083000877843 -52 45935631;3536553595\
    795 -50 45935629;4074832506643 -51 45935627;4435488360923 -52 45935621;-174246185183 -47 4\
    5935620;-5776826255899 -52 45935619;-468886643605 -52 45935617;24921062193851 -51 45935023\
    \x3b-480214456225 -50 45935021;-8004303058629 -52 45934959;-71553862663045 -52 45934957;-1\
    3382075095021 -50 45934955;-7204090789021 -50 45934927;11555489867177 -49 45934925;3978865\
    7147579 -51 45934923;112046447782815 -52 45934895;30486836441921 -52 45934893;796856933791\
    33 -52 45934891;-37771746691659 -52 45934890;-31582633877207 -52 45934889;237863591981 -5\
    2 45934861;-34118412794495 -52 45934859;15906348702273 -52 45934858;23814624009365 -52 459\
    34857;-81402594888671 -52 45934767;-7992167822593 -51 45934765;80998643424557 -51 45934763\
    \x3b-65314029060345 -52 45934762;-115023062841123 -52 45934761;10899441932733 -51 45934760\
    \x3b-18869663900905 -52 45934757;22351618059481 -52 45934735;-12433163453735 -52 45934733;\
    4272336113663 -48 45934731;-12275661740805 -51 45934730;-6586016237041 -51 45934729;147085\
    6886961 -49 45934728;-59244462311837 -52 45934725;-104647873745 -49 45934724;604418732605 \
    -50 45934701;-286175071317 -51 45934699;11208574409447 -51 45934698;-43365272348597 -52 45\
    934697;-1220884667719 -48 45934693;-8880208650471 -51 45934692;-23444160071015 -50 4593463\
    9;-90442968530279 -52 45934637;-27918903674323 -52 45934635;-11403105160909 -52 45934634;-\
    62773039840389 -51 45934633;16109400648861 -52 45934632;77295931239173 -52 45934629;330220\
    50304933 -52 45934628;-10970829646753 -52 45934627;31429930697569 -51 45934625;66654672205\
    43 -51 45612463;10260536713829 -52 45612461;-161797420969 -48 45612399;-6498860384743 -50 \
    45612397;888539960145 -50 45612395;-6325880325695 -52 45612367;8334522959069 -51 45612365;\
    -6152214212675 -50 45612363;10311281866419 -52 45612362;-6091617385905 -52 45612301;-14383\
    8288655 -52 45612299;220421176353 -50 45612298;21896382959455 -52 45612271;14980334841335 \
    -52 45612269;1464323053951 -49 45612267;-5697669029871 -51 45612266;4103703780051 -51 4561\
    2264;8601683283107 -51 45612263;-11166996925731 -52 45612239;-6258827927705 -52 45612237;6\
    240852168575 -50 45612235;-1002831838551 -52 45612234;-6354636240517 -51 45612232;79850627\
    80059 -52 45612231;-2474274372047 -52 45612230;28587007125 -48 45612207;-1569310074755 -5\
    2 45612205;8592783910483 -51 45612203;12291110813831 -52 45612202;-1778548398521 -52 45612\
    200;-10957503470073 -52 45612199;-2155424770295 -49 45612198;2256659269261 -51 45612175;24\
    0705816699 -49 45612173;3344077473781 -49 45612171;-895676647521 -49 45612170;139794301008\
    1 -52 45612168;-6028387851093 -51 45612167;2646385978573 -52 45612166;8105514457103 -50 45\
    612111;2771900209541 -52 45612109;22088828107281 -52 45612107;-4398246928595 -50 45612106;\
    -2636815906379 -52 45612104;8930667902209 -51 45612103;-1936351314277 -51 45612102;-107048\
    19646045 -52 45612079;1226120465741 -50 45612077;-1044735966195 -49 45612075;197707339094\
    3 -52 45612074;-1779124933681 -52 45612072;1402750364757 -52 45612071;2966461550921 -52 45\
    612070;2966388770063 -52 45612047;-4836774101447 -52 45612045;8056691557073 -51 45612043;-\
    1758116247575 -50 45612042;15230851097239 -52 45612040;295737732533 -48 45612039;-10543472\
    310549 -51 45612038;-12824440227181 -51 45611439;-1538647586025 -50 45611437;1265298631333\
    3 -51 45611375;40385945416261 -52 45611373;-1995350969439 -50 45611371;-4487986346793 -50 \
    45611343;3005631162109 -52 45611341;25526768764963 -52 45611339;1974423209809 -50 45611338\
    \x3b-1614555570123 -50 45611277;-6693863852117 -51 45611275;442997122817 -50 45611274;5954\
    633010629 -52 45611247;-1637572738185 -50 45611245;-1918508160215 -49 45611243;13022941832\
    471 -52 45611242;-18013150489909 -52 45611240;-493284451509 -49 45611239;13574626307127 -5\
    1 45611215;-2291726134215 -52 45611213;1276509263711 -52 45611211;-1445703277907 -50 45611\
    210;-7626299145381 -51 45611208;9338067466881 -50 45611207;3088818756227 -50 45611206;6909\
    687572607 -52 45611183;14908838658197 -51 45611181;528057279393 -52 45611179;-197674670745\
    3 -51 45611178;12741709784155 -51 45611176;-15587641046677 -52 45611175;1144476269027 -50 \
    45611174;-17863696301791 -51 45611151;-578072041631 -51 45611149;20543126849023 -52 456111\
    47;5021123083541 -51 45611146;-843013569385 -52 45611144;-11674983852983 -51 45611143;-102\
    74512457211 -52 45611142;2145960767035 -52 45611087;9722058944159 -51 45611085;-8601719175\
    223 -52 45611083;-5713383278637 -52 45611082;-3855000712201 -52 45611080;4602920078641 -5\
    2 45611079;4489687003163 -51 45611078;4352521418393 -52 45611055;303800283885 -51 45611053\
    \x3b-3712155354079 -51 45611051;-9486871464805 -52 45611050;-4249811018013 -51 45611048;-9\
    633439838347 -52 45611047;766757342149 -52 45611046;-2955462125511 -52 45610479;-257094206\
    0093 -50 45610415;8150519178229 -52 45610413;1734446469393 -50 45610351;12403653898951 -5\
    2 45610349;-353208436439 -47 45610347;-33843442543359 -52 45610319;15722643603567 -51 4561\
    0317;2162418502099 -48 45610315;-3256631204635 -50 45610314;-13154806967629 -52 45610255;-\
    6774972957377 -50 45610253;170775187967 -50 45610251;1211130809919 -52 45610250;-521714085\
    567 -51 45610223;-30932880520215 -52 45610221;-1723728689543 -52 45610219;-825722411989 -5\
    1 45610218;5620813178981 -52 45610216;-7059361189679 -52 45610215;9657863867181 -51 456101\
    91;1268832038777 -49 45610189;10350201168253 -51 45610187;5804543098049 -50 45610186;-3625\
    560682237 -52 45610184;79140680453 -44 45610183;-2954457501221 -51 45610182;4791395187425 \
    -50 45610159;-15668306359667 -51 45610157;3650259649287 -51 45610155;-1256634892385 -50 45\
    610154;1429586394831 -51 45610152;-13839210878105 -52 45610151;-13781522555341 -52 4561015\
    0;-10660752919241 -52 45610149;-1312353946291 -50 45610127;-1508860132435 -48 45610125;502\
    8305080239 -51 45610123;-21666984088239 -52 45610122;2054218566151 -52 45610120;8409351768\
    641 -52 45610119;-144120383373 -51 45610118;19291302130905 -52 45610117;2073897960697 -49 \
    45610095;-15386850736985 -52 45610093;6159580271817 -52 45610091;1459034649853 -49 4561009\
    0;4386585708007 -52 45610088;15517436875571 -52 45610087;59641804411 -50 45610086;-3048960\
    373723 -52 45610085;-364037709795 -50 45610084;-2275232975473 -52 45610083;-9990102614711 \
    -52 45610063;-33846607093511 -51 45610061;-7312169731767 -51 45610059;1109224416983 -52 45\
    610058;-7551715035121 -52 45610056;2452679399503 -52 45610055;-241296726541 -48 45610054;6\
    417091669959 -50 45610053;-986910527813 -51 45610052;4491019741151 -52 45610051;1052874242\
    6861 -52 45610050;-870195310095 -51 45609999;-2447873575515 -51 45609997;27632341980995 -5\
    1 45609995;5563496913421 -51 45609994;-3282476374191 -50 45609992;-343728200333 -49 456099\
    91;18464886211551 -52 45609990;-10531468879389 -52 45609989;-3862403320357 -51 45609988;-2\
    169011451383 -51 45609987;3524967534573 -51 45609986;1544953114689 -50 45609455;3332944266\
    4077 -52 45609391;57420083649789 -52 45609389;-46515402248239 -52 45609327;-5740222768917\
    1 -52 45609325;28962108743973 -52 45609323;-36330756686519 -51 45609295;-130681982923825 -\
    52 45609293;-24700020268367 -52 45609291;10669969739209 -51 45609290;19490439996609 -52 45\
    609231;-8950170848047 -52 45609229;-18228871019315 -52 45609227;-36716292876823 -52 456092\
    26;39054766374857 -52 45609199;90479133580751 -52 45609197;16621326635557 -52 45609195;386\
    24483192681 -52 45609194;-11847725698955 -51 45609192;13733889488433 -52 45609191;28411753\
    947633 -51 45609167;-31611913395739 -52 45609165;7235644682315 -50 45609163;-5264712275067\
    3 -52 45609162;-1762335982827 -51 45609160;3092080301779 -50 45609159;10767323061443 -52 4\
    5609158;51983137052877 -52 45609135;3094980419373 -51 45609133;37790633990073 -52 45609131\
    \x3b-51603497995389 -52 45609130;19323279467445 -52 45609128;48076416459119 -52 45609127;-\
    7241415820297 -51 45609126;-4155289356867 -51 45609125;-24095715419623 -50 45609103;682970\
    584445 -50 45609101;-2305720968367 -50 45609099;7791530168269 -50 45609098;23170253469743 \
    -52 45609096;-40136643130901 -52 45609095;-20686650875953 -51 45609094;-15499928460173 -5\
    2 45609093;41987438055 -50 45609071;-12859539927213 -52 45609069;-712505653411 -49 4560906\
    7;-1162505145983 -50 45609066;-78091229185 -47 45609064;-467674424091 -51 45609063;-210277\
    064811 -49 45609062;-5834583106773 -52 45609061;-5448555996047 -52 45609060;-304511247309 \
    -52 45609059;38748700670137 -52 45609039;14637285953131 -52 45609037;-11495226712357 -52 4\
    5609035;-14053695194181 -50 45609034;11974455795903 -51 45609032;33950269348345 -52 456090\
    31;-10528130698579 -52 45609030;14487625112629 -51 45609029;3874558858517 -52 45609028;-14\
    33332985223 -51 45609027;-5968905419405 -51 45609026;12682715627033 -52 45608367;232279154\
    24611 -52 45608365;-1897146726391 -51 45608303;-28559284117753 -52 45608301;-2509422913036\
    9 -51 45608299;-787849188101 -52 45608271;-13077412795301 -50 45608269;11270967951275 -50 \
    45608267;5247361190827 -50 45608266;-11813582657037 -52 45608205;-1118131048285 -48 456082\
    03;7362747040727 -52 45608202;-1253581980997 -51 45608175;-6361536317377 -50 45608173;-500\
    1861228881 -52 45608171;-19516709365765 -52 45608170;-5549052024291 -50 45608168;134500314\
    05 -47 45608167;8386416839125 -51 45608143;-17314547348549 -52 45608141;-1070615960869 -4\
    9 45608139"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 5069).take 373) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows).drop 461).take
        373 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 461 373 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 606
    (certificateNumeral% "119846208990807488797933739394067067162312623072829414072814630517408\
    2473608322369856049729386942571798380229245757735595465972766203884487457173767269747427\
    8605124337490043921094786711924193796600752561378833380157557605745609171213945552797845\
    1173012668473520524443377680250506959030032600467782552215967061")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 392).take 233)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 5069).take 373) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2575241365845 -51 45608138;-15943308\
    842657 -52 45608136;31992004161609 -51 45608135;4747314494097 -52 45608134;-388696388881 -\
    51 45608111;1471151112439 -49 45608109;447766808751 -51 45608107;-4271532218417 -52 456081\
    06;2921564479237 -52 45608104;8462506577443 -52 45608103;-164372341517 -52 45608102;-94423\
    71998933 -51 45608101;-17368337050343 -51 45608079;-4023759313615 -52 45608077;41468125724\
    381 -52 45608075;138055229125 -51 45608074;-12028849177023 -52 45608072;-2239947528973 -5\
    0 45608071;9537522190385 -52 45608070;-46775176442675 -52 45608069;-4431686970617 -52 4560\
    8068;13035245304149 -52 45608045;-5889478970367 -52 45608043;-13284778329333 -51 45608042;\
    -12287280884487 -52 45608039;-783663918817 -48 45608038;-11392192758267 -51 45608037;-5819\
    31471771 -50 45608036;4690288972595 -52 45607983;10926381383307 -51 45607981;-657444069108\
    1 -50 45607979;-7869618534081 -51 45607978;-70863976795 -47 45607976;2470455035755 -49 456\
    07975;-5464764425175 -50 45607974;131986125797 -52 45607973;-185015773657 -45 45607972;523\
    5013977905 -50 45607971;-2416392108347 -52 45607969;26660234687407 -52 45607951;3030340478\
    51 -52 45607949;14263776664047 -52 45607947;-11703087492427 -52 45607946;4289026812095 -5\
    2 45607944;-11343489208687 -51 45607943;-3434412317929 -51 45607942;12922427718373 -52 456\
    07941;2812391040645 -49 45607940;-79353365953 -48 45607939;-14027169222751 -51 45607937;-5\
    508848845721 -51 45607936;-6324224411409 -51 45607343;-8873614374787 -52 45607341;22184775\
    09877 -51 45607279;1594187215401 -50 45607277;876186034915 -49 45607275;-28920057538769 -5\
    2 45607247;383598315957 -52 45607245;5789657560555 -52 45607243;-16727787724081 -52 456072\
    42;6661326474289 -52 45607181;1390767281881 -52 45607179;6773822169059 -52 45607178;-11081\
    199198057 -52 45607151;4206212209129 -49 45607149;-34498927197627 -52 45607147;62685008637\
    33 -51 45607146;-289549284185 -49 45607144;15901354196559 -52 45607143;-4858229899481 -51 \
    45607119;-15366125538971 -51 45607117;39791495041127 -51 45607115;5117461599673 -49 456071\
    14;551679811317 -48 45607112;10915581822795 -51 45607111;-2093500317811 -50 45607110;28555\
    05866013 -52 45607087;-14415445241649 -52 45607085;8834949629087 -52 45607083;804008915661\
    5 -52 45607082;13531413926807 -52 45607080;-11391429380261 -52 45607079;-4489707401487 -5\
    2 45607078;-20823139846849 -52 45607077;-29173435809301 -52 45607055;8721738305249 -51 456\
    07053;708128714529 -52 45607051;445920493245 -51 45607050;6641033434291 -52 45607048;-2794\
    7153667221 -52 45607047;12756046285415 -51 45607046;-25947120517207 -52 45607045;-14593253\
    48647 -51 45607044;-11387989628183 -51 45607021;2803265190149 -50 45607019;13635439162687 \
    -52 45607018;881917754127 -50 45607015;-640482231117 -48 45607014;-596282145263 -49 456070\
    13;-5143016603423 -52 45607012;-9865280545827 -51 45606959;-42747386906349 -52 45606957;39\
    126641172123 -52 45606955;8158141337471 -51 45606954;3213105811477 -51 45606952;4653759345\
    05 -51 45606951;137771830547 -46 45606950;-10281715292279 -52 45606949;-15119468596571 -5\
    2 45606948;-9139793388113 -52 45606947;22461047450135 -52 45606945;-2837355671689 -50 4560\
    6319;2324473064687 -52 45606317;-9601231350629 -52 45606255;6876816964993 -51 45606253;-35\
    1379455091 -52 45606251;-37645309655259 -52 45606223;4559166869445 -52 45606221;3962370897\
    729 -51 45606219;-4544583818557 -52 45606218;11912261394129 -52 45606157;-18065363104165 -\
    52 45606155;-13440329134365 -52 45606154;-1334552483419 -52 45606127;-9058470429813 -51 45\
    606125;-5790675460893 -50 45606123;-1472629134859 -51 45606122;-2011401207317 -52 45606120\
    \x3b-9271114140183 -51 45606119;6243094173343 -51 45606095;55256976483699 -52 45606093;-27\
    196653255259 -52 45606091;10132069143471 -51 45606090;-1656682920629 -51 45606088;-1410844\
    0761723 -52 45606087;5650896475463 -51 45606086;895020267497 -49 45606063;1384103212491 -4\
    8 45606061;-28951584472917 -52 45606059;-2778720838835 -50 45606058;-66548202363 -51 45606\
    056;1413447373411 -50 45606055;-21494082046089 -52 45606054;-18081037985063 -52 45606053;2\
    0373457553085 -52 45606031;22761529457717 -52 45606029;-32403765124599 -52 45606027;214329\
    89461975 -52 45606026;64230955909 -48 45606024;9314775895043 -51 45606023;-4275698211627 -\
    52 45606022;-1298211851785 -48 45606021;-6694502724211 -51 45606020;858826205341 -51 45605\
    997;78764634559 -46 45605995;-3874441501723 -50 45605994;308932192257 -50 45605991;-296184\
    5666667 -52 45605990;-1763614820799 -51 45605989;3402870523655 -52 45605988;-3260706135878\
    3 -52 45605903;-2366124217659 -51 45605901;-4468417934527 -52 45605899;8843778026927 -52 4\
    5605898;-18238695147523 -52 45605896;-7853893519673 -51 45605895;-8559282633459 -52 456058\
    94;-15712144070545 -52 45605893;546122265889 -50 45605892;-905898302361 -51 45605891;24868\
    977492603 -52 45605888;9107400763761 -49 45605295;-15823163463667 -51 45605293;-7150501654\
    5793 -52 45605231;-34564563051807 -52 45605229;-5194828262259 -51 45605227;-2320122372581\
    9 -52 45605199;-33682055622245 -51 45605197;-5503710056389 -50 45605195;27788376938851 -5\
    2 45605194;-5699815356509 -51 45605133;-21406479956441 -52 45605131;17143922238093 -52 456\
    05130;-73240137363965 -52 45605103;14565311111235 -51 45605101;1809926963265 -49 45605099;\
    9533216903459 -51 45605098;-3627847957155 -50 45605096;27494024181123 -52 45605095;-180835\
    35508249 -51 45605071;-4787375196515 -50 45605069;-31612970162795 -52 45605067;23693153417\
    633 -52 45605066;-34340071107647 -52 45605064;-576167987335 -49 45605063;7155254349193 -5\
    2 45605062;9986739905059 -50 45605039;-8729945712277 -52 45605037;-18346351931441 -52 4560\
    5035;55712639819539 -52 45605034;-23729903001049 -51 45605032;41012527928841 -52 45605031;\
    28446458558071 -52 45605030;8096678130459 -49 45605007;-22880041086021 -52 45605005;-36129\
    638455283 -52 45605003;1379759190587 -48 45605002;-36513704615759 -52 45605000;23768448828\
    137 -51 45604999;22793831972617 -51 45604998;-2012082149003 -52 45604271;10260536713829 -5\
    2 45604269;-7146050068619 -50 45604205;888539960145 -50 45604203;27188571238101 -52 456040\
    15;18961426884217 -52 45604013;-3711644514867 -51 45604011;26799301606463 -52 45604010;320\
    5876963449 -49 45604005;-10868416565819 -51 45603983;2940202243765 -49 45603981;2660878150\
    1593 -52 45603979;-506480312647 -50 45603978;-4727645437609 -51 45603976;4295409441243 -5\
    1 45603973;913445926787 -52 45603972;26163229900707 -52 45603919;-3703332453321 -51 456039\
    17;47052236781581 -52 45603915;-32340532519345 -52 45603914;-9131736068619 -52 45603912;54\
    46542248409 -50 45603910;2158342478041 -49 45603909;-4709061027105 -52 45603908;-247427437\
    2047 -52 45603906;3458740703121 -50 45603887;26800864822419 -52 45603885;104896771939 -47 \
    45603883;-4736992313919 -52 45603882;246417475933 -52 45603880;1086361952793 -52 45603879;\
    20827797355339 -52 45603878;-969759433307 -48 45603877;6018166413837 -51 45603876;34209829\
    521699 -52 45603874;8601683283107 -51 45603873;11083396206835 -51 45603853;8056691557073 -\
    51 45603851;489459613913 -50 45603845;140101261359 -49 45603844;-7965288086969 -52 4560384\
    2;8707977647685 -52 45603841;3011159226025 -52 45603840;-12824440227181 -51 45603247;-1538\
    647586025 -50 45603245;65691918042927 -52 45603181;-1995350969439 -50 45603179;24788296836\
    79 -50 45602991;5932865964611 -51 45602989;6513706511089 -50 45602987;-1976746707453 -51 4\
    5602986;1974423209809 -50 45602981;-21092807442037 -51 45602959;-578072041631 -51 45602957\
    \x3b7155399144789 -52 45602955;1110177054231 -47 45602954;-843013569385 -52 45602952;44299\
    7122817 -50 45602949;-36441341795 -50 45602895;11648342625643 -50 45602893;-915651238939 -\
    49 45602891;-1135478202529 -52 45602890;-3532378292353 -50 45602888;4489687003163 -51 4560\
    2886;-1445703277907 -50 45602885;-7626299145381 -51 45602884;3088818756227 -50 45602882;-2\
    197769534347 -52 45602863;6562233578399 -52 45602861;-11386187994939 -51 45602859;-1253725\
    6255741 -51 45602858;-3981198717749 -49 45602856;-9633439838347 -52 45602855;268483871039\
    5 -51 45602854;13022941832471 -52 45602853;-18013150489909 -52 45602852;9338067466881 -50 \
    45602850;-493284451509 -49 45602849;52469814159179 -52 45596079;-44184964311751 -52 455960\
    77;43686206394791 -52 45596015;10856426949759 -52 45596013;-2499833393353 -50 45596011;-55\
    84361273477 -49 45595823;5460420296689 -51 45595821;55172525635657 -52 45595819;-135125283\
    13573 -52 45595818;4129810528277 -50 45595813;3490483697363 -50 45595757;10392812735609 -5\
    1 45595755;-1173574717413 -49 45595754;4752729787893 -51 45595749;7304980948139 -52 455957\
    27;52240872991981 -51 45595725;28201719252259 -51 45595723;-8249235920899 -52 45595722;302\
    1426809237 -51 45595720;-938546871775 -52 45595719;-11598611073 -43 45595717;-265442928092\
    9 -51 45595715;7319366065517 -51 45595714;24198493861099 -52 45595695;8819207891651 -50 45\
    595693;-5381831953367 -52 45595691;-8211720748993 -52 45595690;-21863516359809 -51 4559568\
    8;-789613091473 -51 45595687;-11330299516233 -51 45595686;4553657036083 -50 45595685;-2562\
    78878487 -49 45595683;-1942359337001 -52 45595682;-2957337040591 -50 45595681;205289163285\
    1 -50 45595663;-2325209892345 -49 45595661;7943836036421 -51 45595659;14834778696757 -52 4\
    5595653;7253288092851 -51 45595651;9130896571287 -52 45595650;3397960124479 -52 45595649;-\
    160509963596739 -52 45595055;-6105055681519 -52 45595053;-63014116022957 -52 45594991;-246\
    57780607653 -51 45594989;-15283939759459 -52 45594987;-2021204036429 -49 45594799;27267499\
    631159 -52 45594797;11658934023825 -51 45594795;-8888069130851 -52 45594794;-829404633260\
    9 -51 45594789;-57631150313657 -52 45594733;-36631611138543 -52 45594731;-27226220378399 -\
    52 45594730;-36504754348191 -52 45594725;899649006391 -50 45594703;25622095698295 -52 4559\
    4701;1263990054185 -51 45594699;38543945298089 -52 45594698;626404951189 -51 45594696;3087\
    7925754129 -52 45594695;222103525861 -51 45594693;26002710424447 -51 45594691;777870252965\
    5 -52 45594690;-4598765140505 -52 45594671;-34550888682395 -52 45594669;1755944001715 -49 \
    45594667;-37244550398641 -52 45594666;-832193328697 -52 45594664;7319826600201 -52 4559466\
    3;51485397909781 -52 45594662;15843575738455 -52 45594661;-23808108979005 -51 45594659;-35\
    920830577363 -52 45594658;8783259990865 -50 45594657;149689061841 -52 45546991;64944884327\
    21 -52 45546927;8680934276395 -52 45546863;-9895228014787 -52 45546861;22019178144017 -52 \
    45546859;815010029855 -52 45546831;-5436985317635 -50 45546829;475406746963 -48 45546827;2\
    270330082841 -52 45546826;-131834323087 -49 45546767;-4888166795843 -51 45546765;455945981\
    0405 -51 45546763;3447693662707 -52 45546762;10975547789037 -52 45546760;18172955301919 -5\
    2 45546735;-11752123642665 -52 45546733;20446259427689 -52 45546731;2159816216415 -51 4554\
    6730;2942919831311 -52 45546728;292290473771 -49 45546727;1306434804357 -52 45546671;-1721\
    96401575 -50 45546669;202514337387 -48 45546667;6152593901487 -52 45546666;8916643163017 -\
    52 45546664;-38047023199 -46 45546663;7213581690021 -52 45546607;5423901888315 -52 4554660\
    5;-27271265695 -44 45546603;4187027232899 -52 45546602;-10263369957771 -52 45546600;-37170\
    06568291 -52 45546599;12006636159479 -52 45546575;-4289948966897 -51 45546573;-95457345074\
    3 -51 45546571;3168553316085 -50 45546570;8248684507011 -52 45546568;-310164743225 -49 455\
    46567;-1194750006339 -52 45546543;-490218206873 -50 45546541;-1857751996805 -52 45546539;-\
    13678753681885 -52 45546538;-4749667363863 -51 45546536;2216217773197 -52 45546535;7982065\
    11877 -51 45546511;2229470056939 -52 45546509;-3291557924185 -52 45546507;7780422633891 -5\
    2 45546506;-2888175867023 -51 45546504;-2837274818925 -52 45546503;-2300888402609 -50 4554\
    5967;-1734421230579 -49 45545903;11267645178923 -52 45545839;2961077599501 -50 45545837;16\
    95874819811 -51 45545835;-1026306437841 -47 45545807;2748888943777 -51 45545805;4277594354\
    19 -52 45545803;-2275153506735 -49 45545802;-16342830439901 -52 45545743;554109538605 -52 \
    45545741;10019718362561 -51 45545739;-3227667975667 -52 45545738;-2997409062577 -51 455457\
    36;47101218451 -47 45545711;384462072379 -48 45545709;-4783545271665 -52 45545707;12760835\
    984907 -52 45545706;880596096221 -48 45545704;348494627867 -49 45545703;-5543689098513 -5\
    1 45545647;-4390114379753 -52 45545645;9970722426163 -51 45545643;-8483108101539 -52 45545\
    642;6195755269111 -52 45545640;1788836052407 -51 45545639;-1337007515065 -52 45545583;-347\
    102496715 -48 45545581;8621203321183 -52 45545579;-4389576564831 -52 45545578;35269572523\
    9 -52 45545576;-723161706761 -49 45545575;-2690694626295 -51 45545551;248391227707 -47 455\
    45549;10829167397413 -52 45545547;3684855720819 -52 45545546;15318964995901 -52 45545544;-\
    13082488595471 -52 45545543;19675267321767 -52 45545519;4994423941621 -52 45545517;6814218\
    23327 -51 45545515;7794761616423 -51 45545514;-1061692843255 -51 45545512;2843150035589 -5\
    1 45545511;-5856586289539 -51 45544943;-27713779018239 -52 45544879;77872854993 -46 455448\
    15;6626419401211 -52 45544813;-11413487841283 -50 45544811;-2555488975139 -52 45544783;133\
    94465168093 -52 45544781;325355703965 -47 45544779;6146470681203 -51 45544778;-37768425355\
    503 -52 45544719;-9306287259623 -51 45544717;-12240709972345 -52 45544715;7548785510305 -5\
    1 45544714;1067925805671 -51 45544712;16257064104885 -52 45544687;-843718563045 -51 455446\
    85;-962250837467 -51 45544683;-8119108202009 -52 45544682;-17979303152377 -52 45544680;222\
    2208328395 -52 45544679;-11168215991457 -52 45544623;-3167103604439 -52 45544621;140040464\
    2555 -47 45544619;-31743757364067 -52 45544618;-4344143713585 -49 45544616;15432919945397 \
    -52 45544615;10942915167941 -52 45544613;10700198564843 -52 45544591;-11384994882633 -51 4\
    5544587;-1395355154207 -52 45544586;-11420218757939 -52 45544584;1796767414459 -51 4554458\
    3;-1023489772227 -49 45544581;-15634603688279 -51 45544559;-7610162000975 -51 45544557;133\
    18816580143 -50 45544555;-13998983643033 -51 45544554;-7156295542699 -51 45544552;25543186\
    152803 -52 45544551;10898792477127 -52 45544549;5960407922253 -52 45544548;-2243664467306\
    9 -52 45544547;-25425627195179 -52 45544527;-15985395439321 -52 45544525;-20544174144637 -\
    52 45544523;-407982223057 -49 45544522;949981983281 -51 45544520;-8552779808583 -50 455445\
    19;35509010429121 -52 45544517;5221073465895 -52 45544516;-11963168838027 -52 45544515;-81\
    3012127161 -50 45544514;5932789046451 -51 45544463;-11316574014493 -51 45544461;-226052689\
    9225 -51 45544459"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 625).take 314) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.rows.drop 113).take 314
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 113 314
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 5442).take 389) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows).drop 322).take
        389 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 322 389
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 703
    (certificateNumeral% "235334496559018124744961774560908096249741504695178468772983602955835\
    7414030101186028056427982061101789773164838945388381516894922905392587530183089069266879\
    14534773164043671441325089018543017512670522821155190475500074")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 625).take 314)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 5442).take 389) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "153856512707 -48 45544458;-2222589779\
    907 -52 45544456;-151712455295 -48 45544455;-5027916299787 -51 45544453;1586622517279 -49 \
    45544452;-63580088911 -47 45544451;-281549811821 -49 45544450;-11178197884907 -51 45543919\
    \x3b9493150138559 -52 45543855;-17593523437241 -50 45543791;1851144200927 -50 45543789;346\
    4569917865 -47 45543787;-51368746899557 -52 45543759;24170945040259 -52 45543757;407313388\
    06583 -51 45543755;17785311016215 -52 45543754;-2838325427443 -50 45543695;-1265508462247 \
    -49 45543693;3179508601851 -51 45543691;930350937841 -51 45543690;20026702744263 -52 45543\
    688;-911049381671 -52 45543663;39058695218501 -52 45543661;45349833592823 -51 45543659;605\
    663963283 -49 45543658;-23267023204585 -51 45543656;-21466342675901 -52 45543655;-10014499\
    127671 -50 45543599;12743232654769 -50 45543597;17932892062627 -52 45543595;5050615848217\
    9 -52 45543594;28702200572733 -52 45543592;-45419485831167 -52 45543591;-35782808560997 -5\
    2 45543589;-20096468194179 -52 45543567;1689336108531 -50 45543563;-11631630068451 -52 455\
    43562;-19591139811331 -51 45543560;-8476826054927 -51 45543559;-6695743867237 -52 45543557\
    \x3b1811283825211 -49 45543535;10618329793729 -50 45543533;42297944020809 -52 45543531;-66\
    90501203299 -52 45543530;46159626433113 -52 45543528;9805174553165 -50 45543527;-228423574\
    05537 -52 45543525;5638191072311 -52 45543524;-6174544018675 -50 45543523;1550127917015 -5\
    0 45543503;19368620744031 -52 45543501;119365637426155 -52 45543499;-1862038313629 -51 455\
    43498;-16341316669189 -52 45543496;7172828383615 -50 45543495;-9457543233889 -49 45543493;\
    6855023472133 -52 45543492;9560836950797 -52 45543491;25425351781919 -52 45543490;-2339913\
    4668305 -52 45542895;1383948740685 -50 45542831;10574412950315 -52 45542829;1644946338919 \
    -52 45542767;-1911545231533 -51 45542765;1848626487323 -49 45542763;-3340277326531 -50 455\
    42735;17462316621145 -52 45542733;44604159217187 -52 45542731;-2248459838005 -51 45542730;\
    -13516696793397 -51 45542671;-2000631152373 -51 45542669;298455398399 -47 45542667;8878172\
    4945 -52 45542666;13231699574319 -52 45542664;14562601683775 -52 45542639;1804685305577 -5\
    2 45542637;-105374103089 -46 45542635;15717878671675 -52 45542634;12355731767263 -52 45542\
    632;2800748043705 -52 45542631;11558243724255 -51 45542575;-28854331743721 -52 45542573;80\
    20070259985 -51 45542571;-33126445590657 -52 45542570;1762896059983 -51 45542568;-60462848\
    7201 -52 45542567;225526926801 -50 45542565;812172338635 -52 45542543;-3482422498731 -49 4\
    5542541;-31260130289 -48 45542539;-10889127585961 -51 45542538;-1142755568263 -52 45542536\
    \x3b4735575743405 -52 45542535;-14504479411401 -51 45542533;-3639202117531 -51 45542532;12\
    67496032003 -50 45542511;4663950348997 -49 45542509;1777622033189 -50 45542507;-1101800963\
    921 -52 45542506;-2074772488579 -52 45542504;14512036119213 -51 45542503;-17418312495569 -\
    52 45542501;-287392105371 -52 45542500;6645012315907 -52 45542447;33120277993403 -52 45542\
    445;-6862337226867 -51 45542443;2885117744393 -50 45542442;1355151282501 -50 45542440;8299\
    003080289 -52 45542439;-1905651831265 -48 45542437;-2183174385337 -50 45542436;41658624258\
    05 -50 45542435;-14798435738523 -52 45542433;-2415681665039 -52 45542415;12496391303615 -5\
    1 45542413;1544017971537 -50 45542411;-21652941714349 -52 45542410;-5293047401441 -50 4554\
    2408;13783360577551 -52 45542407;2901070170211 -52 45542405;8376941011927 -52 45542404;256\
    0854641129 -52 45542403;7762261786429 -52 45542401;-1740906829465 -52 45542400;27692267424\
    175 -52 45541871;15638140596737 -52 45541807;4775932448535 -52 45541805;31953193818885 -5\
    2 45541743;-17033752736895 -52 45541741;22583555015381 -52 45541739;5786750753351 -51 4554\
    1711;-3967502197299 -51 45541709;-86284345190907 -52 45541707;49157938883521 -52 45541706;\
    24738772359183 -52 45541647;329535451071 -52 45541645;-2925741934975 -51 45541643;30420668\
    562753 -52 45541642;-10222721973757 -51 45541640;727789474527 -50 45541615;7922705331423 -\
    50 45541613;-3985862533993 -48 45541611;4543354729655 -52 45541610;20418987978351 -51 4554\
    1608;6785938151591 -51 45541607;-96044487489403 -52 45541551;-11366075211 -51 45541549;-20\
    4407950163 -43 45541547;3561211151903 -52 45541546;14592000617033 -52 45541544;-6726623198\
    5369 -52 45541543;4875748615201 -51 45541541;2132002065521 -50 45541519;-5396979898085 -5\
    0 45541517;28225873504693 -52 45541515;5572166934051 -52 45541514;-18599848648595 -52 4554\
    1511;5157167694399 -51 45541509;85032442935 -47 45541508;7129112309251 -52 45541487;710327\
    397395 -48 45541485;-40210353985 -46 45541483;1507559814697 -47 45541482;40561831257701 -5\
    2 45541480;19906907925105 -52 45541479;19060175966069 -52 45541477;-8548014023023 -52 4554\
    1476;4755839101165 -50 45541423;-611553137925 -46 45541421;32365406453157 -52 45541419;357\
    0262876177 -50 45541418;24650493805829 -52 45541416;473270217871 -49 45541415;-10397461269\
    713 -52 45541413;33610368220345 -52 45541412;-3029977353089 -52 45541411;7692868542851 -5\
    2 45541409;-7553831153797 -51 45540847;17202204328531 -52 45540783;884489946135 -51 455407\
    19;6128196583597 -51 45540717;1563953300517 -51 45540715;3575490405249 -52 45540687;-42480\
    662727173 -52 45540685;-21535077782715 -52 45540683;-39875585809177 -52 45540682;-48562689\
    769221 -52 45540623;-3106302361291 -51 45540621;-9982022174085 -51 45540619;-170367446020\
    5 -48 45540618;-10384393700405 -52 45540616;-13422302390521 -51 45540591;8353343787433 -5\
    1 45540589;-7228287190077 -51 45540587;-550867454637 -49 45540586;17129080518793 -52 45540\
    584;21239462244183 -52 45540583;4060292690031 -52 45540527;11532660678741 -50 45540525;-18\
    092056821 -47 45540523;-693380206695 -48 45540522;-3837682756185 -52 45540520;102371580005\
    5 -49 45540519;7343741727807 -51 45540517;1237335615285 -48 45540495;-6844883143 -49 45540\
    493;-21825151383169 -52 45540491;-20239911102405 -52 45540490;-1480115770463 -51 45540488;\
    -16069356985639 -52 45540487;20343515303697 -52 45540485;4804471848631 -51 45540484;-46998\
    297216479 -52 45540463;-21297645828013 -52 45540461;1673522103631 -50 45540459;-1291112219\
    6889 -50 45540458;-9630101089165 -51 45540456;3113933491291 -50 45540455;-1998722369477 -5\
    1 45540453;6542107649025 -52 45540452;247406132533 -51 45540367;1439869920177 -49 45540365\
    \x3b8997945836833 -51 45540363;-31851029797375 -52 45540362;34901457618801 -52 45540360;-2\
    8352836998453 -52 45540359;-929136889013 -52 45540357;151177808799 -52 45540356;-144923047\
    32799 -52 45540355;15229455578203 -52 45540352;6531994059481 -52 45539823;-12286512504315 \
    -52 45539759;-3872158020437 -52 45539695;-42656259833183 -51 45539693;6331468166751 -51 45\
    539691;592142620669 -49 45539663;41029543733781 -52 45539661;54218490425211 -52 45539659;-\
    15438680545245 -52 45539658;6226196758185 -49 45539599;6715396696921 -50 45539597;-6622385\
    1676939 -52 45539595;-38317762220517 -52 45539594;1308986825015 -50 45539592;123342905744\
    7 -48 45539567;-646997601601 -49 45539565;-1843097304405 -47 45539563;19160834660203 -52 4\
    5539562;-41774980508447 -52 45539560;-10735436202721 -51 45539559;-37823683662145 -52 4553\
    9503;44701927227525 -52 45539501;-19319125514241 -52 45539499;-7262313206883 -50 45539498;\
    -2763037536047 -52 45539496;-3200435566239 -52 45539495;19464994106241 -52 45539471;-19140\
    093126185 -51 45539467;-7701209851005 -52 45539466;13308515562833 -52 45539464;-2030470080\
    1059 -52 45539463;4228910758907 -52 45539461;-61621810782463 -52 45539439;-10098151367099 \
    -51 45539437;-14357420212979 -52 45539435;-19076205452039 -50 45539434;774267530283 -49 45\
    539432;-5694344105111 -51 45539431;-22542804300387 -52 45539429;-4677415579179 -50 4553942\
    8;-1876851673381 -50 45539427;25314119440123 -52 45538799;6411007891541 -51 45538735;-1193\
    069103861 -48 45538671;-5984685494821 -49 45538669;254660233111 -48 45538667;-500151669693\
    1 -52 45538639;37455317027947 -52 45538637;-38054727950261 -52 45538635;-12928147701453 -5\
    2 45538634;-27101186917011 -52 45538575;-33144591157057 -52 45538573;18262994378755 -52 45\
    538571;101553759355 -52 45538570;-9666419697545 -50 45538568;10656407829159 -51 45538543;4\
    149169425867 -50 45538541;-22396978394361 -52 45538539;-1062422311637 -52 45538538;1409685\
    1624675 -52 45538536;-6365450232429 -51 45538535;-62037977331769 -52 45538479;-45930910627\
    67 -52 45538477;11360164584353 -50 45538475;-436283096679 -46 45538474;35052894601559 -52 \
    45538472;26115664836143 -52 45538471;2633181685369 -50 45538469;-19703953045483 -52 455384\
    47;13149820487559 -52 45538445;-39855817570735 -52 45538443;2483221342977 -51 45538442;-22\
    129121280487 -52 45538440;5234062962805 -52 45538439;-3065567918643 -50 45538437;584735176\
    1051 -52 45538436;-3541071863335 -52 45538383;1031184007071 -50 45538381;-23682312574703 -\
    52 45538379;12331121517329 -51 45538378;46415206171 -44 45538376;-774757907765 -48 4553837\
    5;5802347266225 -52 45538373;-17462531677329 -52 45538372;4747314494097 -52 45538370;23081\
    859426903 -51 45538351;18136530029283 -52 45538349;-6449598038573 -50 45538347;58621568243\
    73 -50 45538346;-31776183252969 -52 45538344;11040445623637 -52 45538343;8701595023005 -5\
    2 45538341;-4117548948303 -52 45538340;32870877506177 -51 45538338;16324058585697 -51 4553\
    8337;12981845721291 -52 45538319;14112622464157 -52 45538317;-1046107903077 -49 45538315;4\
    38124206761 -47 45538314;7554181794783 -51 45538312;12750745991641 -51 45538311;2555839357\
    9377 -52 45538309;-7908801235559 -51 45538308;6945101767187 -50 45538306;-21188538521211 -\
    52 45538305;34699170426209 -52 45538304;1669066007381 -52 45537775;-1939276220473 -49 4553\
    7711;-19566737566159 -51 45537647;-984978465463 -50 45537645;3025848214281 -50 45537643;-3\
    8871322327087 -52 45537615;3251732975741 -52 45537613;-10948558262541 -52 45537611;-621256\
    4260725 -52 45537610;-6447978276019 -52 45537551;-7085128490479 -51 45537549;834482104137\
    5 -51 45537547;-20771582397969 -52 45537546;1565197217689 -51 45537544;-11735933324925 -5\
    2 45537519;11413377900171 -52 45537517;383216916557 -52 45537515;-12752604939809 -51 45537\
    514;-1036398776261 -49 45537512;2972611081265 -49 45537511;-12863006734095 -51 45537455;16\
    639451288861 -52 45537453;-14225044359427 -52 45537451;14801484233691 -51 45537450;8006229\
    288473 -51 45537448;1578807867493 -51 45537447;-16727787724081 -52 45537445;6661326474289 \
    -52 45537423;1390767281881 -52 45537419;13531413926807 -52 45537418;6641033434291 -52 4553\
    7416;3213105811477 -51 45537415;6773822169059 -52 45537413;-45506501866393 -52 45537359;-3\
    760215600835 -50 45537357;26222206612705 -52 45537355;9882023220155 -52 45537354;211071317\
    31345 -51 45537352;21094887569511 -52 45537351;5117461599673 -49 45537349;551679811317 -4\
    8 45537348;-2093500317811 -50 45537346;5688788798675 -51 45537327;8986822920395 -51 455373\
    25;-23270416628221 -52 45537323;-9944695151605 -52 45537322;-34204441109125 -52 45537320;2\
    4012003681547 -52 45537319;6268500863733 -51 45537317;-289549284185 -49 45537316;109155818\
    22795 -51 45537314;15901354196559 -52 45537313;-950382634377 -50 45534639;10152928231069 -\
    52 45534637;-16562716814425 -52 45534573;518505381681 -48 45534571;-1307796846361 -51 4553\
    4383;-1997751237519 -50 45534381;537765638027 -52 45534379;-7403463614857 -50 45534378;-23\
    197731189237 -52 45534373;-4180669971631 -52 45534351;-20554834204733 -51 45534349;-125612\
    0935 -46 45534347;7316765191489 -52 45534346;-30232851841337 -52 45534344;-13020450909947 \
    -50 45534341;2273299357321 -50 45534340;-26389439603541 -52 45534255;-21596304227909 -52 4\
    5534253;32909899206647 -52 45534251;-1250974667159 -52 45534250;3331862926349 -52 45534248\
    \x3b-21282957769083 -52 45534247;-4616701596199 -49 45534245;-162353948913 -50 45534244;-4\
    452487747009 -52 45534241;40857388625337 -52 45534221;-8861408609863 -52 45534219;19463385\
    700093 -52 45534213;28327679252791 -52 45534212;-12137101458189 -52 45534209;306895883153\
    9 -52 45534208;-3528409861569 -52 45533615;-332676368041 -47 45533613;-22399444633729 -52 \
    45533549;-36702254892265 -52 45533547;-44863013177 -46 45533359;1165662884783 -49 45533357\
    \x3b2320158751463 -52 45533355;-23295666046157 -52 45533354;-3071112489249 -51 45533349;-3\
    107331754979 -52 45533327;12439518390941 -52 45533325;-2078056552971 -52 45533323;-2341697\
    3127773 -52 45533322;2991506856463 -49 45533317;6507141451743 -51 45533316;-1430177405241\
    7 -52 45533231;-10267100067665 -50 45533229;-54558156586143 -52 45533227;-25875986923721 -\
    51 45533226;-18309734685443 -52 45533224;-533848850571 -48 45533223;-4445407484405 -51 455\
    33221;-443122813497 -46 45533220;-1046787424945 -52 45533217;149689061841 -52 45530607;293\
    51237922989 -52 45530543;-13980830773127 -52 45530541;19772076374095 -50 45530479;-1522420\
    7299573 -52 45530477;6958958072951 -50 45530475;9233714741647 -50 45530447;2822823867043 -\
    52 45530445;9588877781401 -51 45530443;2270330082841 -52 45530442;-131834323087 -49 455303\
    83;-4888166795843 -51 45530381;4559459810405 -51 45530379;3447693662707 -52 45530378;10975\
    547789037 -52 45530376;246289663283871 -52 45530351;14005698329789 -51 45530349;2136370143\
    5489 -52 45530347;2159816216415 -51 45530346;2942919831311 -52 45530344;292290473771 -49 4\
    5530343;3682955815057 -50 45530287;112403704386611 -52 45530285;-22649791991487 -52 455302\
    83;-11094083873187 -52 45530282;8916643163017 -52 45530280;-21587030080073 -52 45530279;27\
    937233557445 -52 45530277;7213581690021 -52 45530223;-2803964943067 -50 45530221;-14845422\
    001875 -51 45530219;2058810981745 -49 45530218;-10263369957771 -52 45530216;2258062110525\
    3 -52 45530215;-6419304063867 -50 45530213;12348849639309 -52 45530191;-11367850727291 -5\
    0 45530189;25782341029203 -52 45530187;9906716485549 -50 45530186;8248684507011 -52 455301\
    84;82744833988501 -52 45530183;27329368767295 -52 45530181;2886725287993 -52 45530179;1867\
    4953560339 -52 45530178;-10357975598259 -50 45530159;-33470377718707 -52 45530157;11175678\
    021589 -52 45530155;-16838725011929 -52 45530154;-4749667363863 -51 45530152;127760835114\
    5 -48 45530151;18456373257631 -52 45530149;17247172877683 -52 45530147;-22040226096311 -5\
    2 45530146;-39026845509393 -52 45530145;-46024185736817 -52 45530127;9116977326761 -51 455\
    30125;22395013988387 -52 45530123;7780422633891 -52 45530122;-2888175867023 -51 45530120;-\
    2837274818925 -52 45530119;1070947362111 -52 45530117;-229138047699 -50 45530115;-40687845\
    610895 -52 45530114;-15298043357925 -51 45530113;-2300888402609 -50 45529583;183542914759\
    5 -52 45529519;12710349105239 -49 45529517;55551446995435 -51 45529455;4933142812035 -50 4\
    5529453"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 939).take 149) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.rows).drop 427).take
        149 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 427 149
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 5831).take 497) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows).drop 199).take
        497 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 199 497 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 646
    (certificateNumeral% "119670428003771278395811573680579662078457483473639160640648393093599\
    5203618116335698160819716949261918411852781455359613124400790809619331673220938006091604\
    5506162700761980532725478130752991066410637607419103548565721320610063824459872302152897\
    3018617055468252260387460560474525740860199133263794754909721941")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 939).take 149)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 5831).take 497) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9981866543997 -50 45529451;1015453394\
    95151 -52 45529423;61063715466311 -52 45529421;-47542668908159 -52 45529419;-227515350673\
    5 -49 45529418;-16342830439901 -52 45529359;-16297973702745 -52 45529357;9720495203393 -5\
    0 45529355;18807811027035 -52 45529354;-2997409062577 -51 45529352;239874648319135 -52 455\
    29327;57492876009393 -52 45529325;13805235316153 -52 45529323;54715537147859 -52 45529322;\
    25664554837287 -51 45529320;-1377191811295 -51 45529319;-60552852534049 -52 45529263;-2745\
    5668795081 -52 45529261;7349461037151 -49 45529259;-13683780067947 -51 45529258;7499127528\
    6211 -52 45529256;-72026099169735 -52 45529255;6248900972831 -51 45529253;-1337007515065 -\
    52 45529199;11423515988313 -50 45529197;33566136456033 -52 45529195;76641126533641 -52 455\
    29194;352695725239 -52 45529192;13929596459 -51 45529191;12401293623739 -49 45529189;-1296\
    9517277349 -50 45529167;-48338688030097 -51 45529165;10784241023329 -51 45529163;403563852\
    97851 -52 45529162;14826880518923 -52 45529160;6413171631991 -52 45529159;63293884913493 -\
    52 45529157;-28319173421343 -51 45529155;-42854257243511 -52 45529154;-13043244621299 -51 \
    45529135;-10861506380555 -52 45529133;-34484355973683 -51 45529131;28537892756865 -52 4552\
    9130;6746848954927 -51 45529128;-10405664035635 -51 45529127;27148672289017 -51 45529125;2\
    861843467311 -52 45529123;16234983074129 -52 45529122;55185222646057 -52 45529121;-7967325\
    15831 -52 45528559;-10419586802521 -51 45528495;11169053333599 -50 45528431;1460491919900\
    5 -52 45528429;-12904931454673 -51 45528427;-175050344615 -51 45528239;6373704338495 -52 4\
    5528237;33023084873215 -52 45528235;-27457563410939 -52 45528234;6146470681203 -51 4552822\
    9;-64718888026379 -52 45528175;-2716978505195 -49 45528173;9718927163585 -52 45528171;-462\
    81990862805 -52 45528170;-3356466596769 -51 45528168;7548785510305 -51 45528165;1067925805\
    671 -51 45528163;496516585043 -52 45528143;-9479502610181 -52 45528141;23880048123821 -52 \
    45528139;830561596237 -52 45528138;13477504935489 -52 45528136;-2502872120359 -50 45528135\
    \x3b-8119108202009 -52 45528133;-17979303152377 -52 45528131;2222208328395 -52 45528130;54\
    44934536235 -52 45528079;-6501514198273 -51 45528077;362394579309 -51 45528075;15385651270\
    7 -48 45528069;-2222589779907 -52 45528067;-151712455295 -48 45528066;2697594876093 -50 45\
    527535;31332570496521 -52 45527471;-2893329501365 -52 45527407;-12708960124701 -51 4552740\
    5;-17501903766217 -52 45527403;-46199332554985 -52 45527215;1857107041 -52 45527213;889478\
    429367 -47 45527211;144770468487 -45 45527210;17785311016215 -52 45527205;-3040854224839 -\
    51 45527151;-6003945214677 -50 45527149;6434494994463 -51 45527147;-1666718759757 -51 4552\
    7146;30559468112115 -52 45527144;930350937841 -51 45527141;20026702744263 -52 45527139;-18\
    490858921953 -51 45527119;5136281391011 -49 45527117;-102261406166639 -52 45527115;6347113\
    431947 -52 45527114;13452248943055 -52 45527112;328527257693 -47 45527111;605663963283 -4\
    9 45527109;-23267023204585 -51 45527107;-21466342675901 -52 45527106;18215737806829 -52 45\
    479407;-3656131076263 -50 45479343;-7928889392165 -52 45479279;9834510587911 -52 45479277;\
    -1676553761779 -52 45479275;-1734957216133 -51 45479247;-550630055757 -50 45479245;1023509\
    8490761 -51 45479243;-6506517880859 -52 45479183;-15303669050687 -52 45479181;348964357127\
    1 -52 45479179;-3156192187397 -52 45479119;212034199383 -51 45479117;37337976661263 -52 45\
    479115;-8270897437695 -52 45479087;5315411186995 -51 45479085;5526270461375 -52 45479083;1\
    033697209161 -51 45479082;16574102233741 -52 45479080;-10540007682513 -52 45479078;2099277\
    693193 -52 45479077;-92375188561 -47 45479055;-2232141632439 -51 45479051;-8215526919005 -\
    52 45479050;-3878678932773 -52 45479048;-14800511195545 -52 45479046;-2914480421401 -50 45\
    479045;-21197210093453 -52 45479023;-45275930171985 -52 45479021;18338750169445 -52 454790\
    19;5761912620963 -52 45479018;-638087124373 -49 45479016;2023266631427 -50 45479014;-21402\
    499929651 -52 45479013;1619539984505 -50 45479012;-2826474808911 -52 45479011;-14482144661\
    99 -51 45478991;-17904332168957 -52 45478989;-9163205561529 -51 45478987;11116122360425 -5\
    2 45478986;8614529208785 -52 45478984;10557499352035 -52 45478982;4138034396125 -50 454789\
    81;1888063233885 -52 45478980;6177102147195 -51 45478979;9199334548481 -51 45478978;-46125\
    70285843 -52 45478927;-31210119318613 -52 45478925;-2356659804473 -52 45478923;-3692900651\
    845 -52 45478917;-11922374400591 -51 45478916;-329290217845 -52 45478915;337850277123 -51 \
    45478914;-2587360003451 -50 45478383;24288768111161 -52 45478223;102749971896799 -52 45478\
    221;6591508291035 -51 45478159;162191731633843 -52 45478157;-12893394068839 -51 45478155;8\
    6309286374251 -52 45478154;10594501294445 -52 45478152;4796579455595 -52 45478095;-1849417\
    740741 -51 45478090;-552950882969 -46 45478088;-57136714552253 -52 45478031;-1790305942641\
    3 -52 45478029;37452209445405 -52 45478027;-9896510503965 -50 45478026;-43018693535991 -5\
    2 45478024;52684840266071 -52 45478022;-9706453102831 -51 45478021;75392078759733 -52 4547\
    8020;-53265917140279 -52 45477967;-22276246921575 -51 45477965;-10043385299005 -49 4547796\
    3;-4154963829699 -52 45477962;-65213086507651 -52 45477960;44090704790523 -52 45477958;646\
    20314315713 -52 45477957;12477829328623 -50 45477956;13762099386419 -52 45477955;206855506\
    11579 -52 45477954;8150519178229 -52 45473263;-29319622933935 -51 45473199;18250590086349 \
    -52 45473135;5361048906787 -52 45473133;-236434534217 -48 45473131;-19315268176325 -52 454\
    73103;5169833525205 -52 45473101;7588159188211 -52 45473099;3344116596203 -49 45473098;-39\
    67385083631 -51 45473039;-4341386353865 -48 45473037;17392843554439 -52 45473035;408893211\
    4429 -52 45473034;-23469856661997 -52 45473032;1105517794337 -50 45472975;881206206557 -5\
    1 45472973;5987505362429 -52 45472971;7083288273475 -51 45472970;-1230313428063 -52 454729\
    68;-14736105462283 -52 45472943;-3715812823409 -52 45472941;-548633550539 -52 45472939;-11\
    374657929169 -52 45472938;-72677493801937 -52 45472936;82466712979 -50 45472934;-101680227\
    53439 -51 45472933;-4820560271295 -50 45472911;30713413997269 -52 45472909;3596072263273 -\
    51 45472907;-16328547976877 -52 45472906;-98925720457 -51 45472904;6038561353601 -52 45472\
    902;27568495147343 -51 45472901;38185449041683 -52 45472900;9547634444897 -52 45472847;107\
    33443822493 -52 45472845;3141007408313 -49 45472843;-22086491658117 -52 45472842;356565084\
    2609 -49 45472840;14522909927109 -52 45472838;38137515241023 -52 45472837;-8987305952475 -\
    51 45472836;-2954457501221 -51 45472834;-51996922359357 -52 45472815;289073073351 -48 4547\
    2813;10712143849223 -52 45472811;-28725605589189 -52 45472810;-6253539725847 -51 45472808;\
    10496126414095 -52 45472806;-1002965000897 -49 45472805;-5958905270669 -52 45472804;120914\
    22234239 -51 45472802;-7059361189679 -52 45472801;812673303545 -51 45472783;-799771559541 \
    -48 45472781;5110432324601 -50 45472779;210751203329 -48 45472778;-28907799694695 -52 4547\
    2776;192833063101 -52 45472774;25667186891679 -52 45472773;-3006688872635 -48 45472772;134\
    82544061805 -52 45472770;4717433041791 -50 45472769;10738421082919 -52 45472768;5742008364\
    9789 -52 45472239;44872214077627 -52 45472175;-22393006368621 -51 45472111;-1736377584568\
    1 -52 45472109;502681762453 -50 45472107;-4408602673011 -52 45472079;36431878583581 -52 45\
    472077;3579169002853 -51 45472075;682970584445 -50 45472015;-99616192476467 -52 45472013;4\
    90375929171 -49 45472011;11616587721749 -52 45471951;5289441845837 -49 45471949;-173286256\
    3849 -52 45471947;-16985679025823 -49 45471919;-48760036142863 -51 45471917;-1505400701543\
    3 -52 45471915;-7670574130635 -49 45471914;26469621006259 -52 45471912;-47246119327567 -5\
    2 45471910;10669969739209 -51 45471909;4086011358457 -52 45471887;-537355865275 -51 454718\
    83;9435025368423 -52 45471882;14264569890385 -52 45471880;21265391914091 -52 45471878;-367\
    16292876823 -52 45471877;-6549763728123 -50 45471823;64341884459495 -52 45471821;573971558\
    7629 -52 45471819;-25802572580197 -52 45471818;-7011875026899 -50 45471816;-1547213084532\
    9 -52 45471814;-52647122750673 -52 45471813;-1762335982827 -51 45471812;10767323061443 -5\
    2 45471810;37426452053717 -51 45471791;15129437406145 -51 45471789;14976970898379 -52 4547\
    1787;11047617832557 -51 45471786;-22955841077177 -51 45471784;17180458431209 -52 45471782;\
    38624483192681 -52 45471781;-11847725698955 -51 45471780;3092080301779 -50 45471778;137338\
    89488433 -52 45471777;5191004798189 -49 45471151;-95824989901857 -52 45470895;678042210137\
    3 -52 45470893;-7892886677585 -52 45470890;30023022344027 -52 45470885;-12930539469451 -5\
    2 45470863;33282681626027 -51 45470861;-49792804124653 -51 45470858;58961355985205 -52 454\
    70856;10564860305503 -51 45470853;-1369568511943 -49 45470852;-30231381166715 -51 45470797\
    \x3b2414387709583 -52 45470794;2638271025457 -50 45470792;-4626354561385 -52 45470790;6878\
    88836241 -46 45470789;9891721210657 -52 45470788;21343066862623 -52 45470733;-21808474596\
    5 -48 45470725;9532866406071 -50 45470724;-2062510963991 -51 45470722;23373257090811 -52 4\
    5470720;15719657277525 -52 45469007;11657253832671 -51 45469005;-1942883176443 -51 4546900\
    2;-2751185818895 -50 45468943;330456111401 -48 45468941;-23995439046027 -52 45468938;19532\
    26392405 -51 45468936;6076972801527 -50 45468879;-10581705170979 -52 45468874;-50115223289\
    97 -51 45468872;-2418546748271 -51 45468815;1919009278897 -49 45468813;15683395448179 -51 \
    45468811;-8538607220105 -51 45468810;-5712976935323 -50 45468808;-1744741207163 -52 454688\
    06;3027323784981 -51 45468805;10997738635027 -52 45468804;10930187579327 -50 45468687;3187\
    967225553 -51 45468685;-3934450894081 -52 45468683;988894284711 -51 45468682;-143351985841\
    61 -52 45468680;-1948926220319 -52 45468678;9901108847651 -52 45468677;-179217055961 -45 4\
    5468676;27726643101 -50 45468673;-13432928335459 -52 45468672;-1325948427101 -51 45413871;\
    -4010712442095 -50 45413807;-9100268956213 -51 45413743;-382279690769 -51 45413741;-453705\
    45869493 -52 45413739;-5867311240791 -51 45413711;9355336294217 -50 45413709;1456311758729\
    7 -51 45413707;52267709433595 -52 45413647;-27262804681183 -52 45413645;39004922705 -49 45\
    413643;-17124839068627 -51 45413551;-3121737368537 -49 45413549;-54307247023423 -52 454135\
    47;-942404956841 -52 45413546;-21404956060243 -52 45413544;10711800909449 -52 45413541;104\
    61786835091 -52 45413519;15652684422311 -52 45413515;-1047726737707 -48 45413514;205287172\
    7093 -50 45413512;-3741050259697 -52 45413509;14048651471503 -52 45413487;22541116761069 -\
    52 45413485;52270082530313 -52 45413483;-2313757503401 -52 45413482;6406661017103 -52 4541\
    3480;-33710314961001 -52 45413477;-14587556905179 -52 45413476;-12336163287195 -51 4541347\
    5;-34367650000711 -52 45413455;21053902261851 -52 45413453;5807662465611 -52 45413451;-867\
    6478071801 -52 45413450;-26620827299775 -52 45413448;-1145796730633 -51 45413445;-38843537\
    39889 -50 45413444;480713755367 -52 45413443;5719561431557 -51 45413442;3536553595795 -50 \
    45413391;49083000877843 -52 45413389;4074832506643 -51 45413387;4435488360923 -52 45413381\
    \x3b-5776826255899 -52 45413380;-174246185183 -47 45413379;-468886643605 -52 45413378;1430\
    159518273 -50 45412847;85632493731901 -52 45412687;-7908958601829 -50 45412685;-4438147190\
    2275 -52 45412623;100683329074991 -52 45412621;94859714800901 -52 45412619;48937662932145 \
    -52 45412618;-21662760461917 -52 45412616;-9695952263831 -50 45412495;-65314029060345 -52 \
    45412493;-504166830659 -51 45412491;202585129819 -47 45412490;43372639580835 -51 45412488;\
    -22160596633841 -50 45412485;-18869663900905 -52 45412484;-69621107272417 -52 45412431;-59\
    560578034551 -51 45412429;-8858762627865 -51 45412427;-26060090471783 -52 45412426;1655962\
    1479667 -51 45412424;8181505783425 -51 45412421;-19781741899811 -50 45412420;4376858349316\
    5 -52 45412419;45244368011347 -52 45412418;2324473064687 -52 45407727;-24247843243273 -52 \
    45407663;6876816964993 -51 45407599;-8497164934799 -51 45407597;-351379455091 -52 45407595\
    \x3b-8254762670065 -49 45407567;-30745927378065 -52 45407565;-25485906946519 -52 45407563;\
    -126282400245 -48 45407562;250129624005 -52 45407503;-953011540767 -48 45407501;-188352618\
    29743 -52 45407499;-36356870456921 -51 45407498;-1931271571853 -51 45407496;316980058379 -\
    51 45407407;-22020613831993 -51 45407405;3145457166893 -50 45407403;463131450479 -50 45407\
    402;-13948380040331 -52 45407400;1107723025091 -52 45407397;11229903712747 -52 45407375;90\
    37013691921 -50 45407373;-12831671567201 -52 45407371;36111653412927 -51 45407370;25486278\
    467547 -51 45407368;-32588349096741 -52 45407365;2749026089179 -49 45407364;5525697648369\
    9 -52 45407311;3649662143487 -52 45407309;-27196653255259 -52 45407307;-1332254784801 -49 \
    45407306;2348227636257 -50 45407304;16769020555785 -52 45407301;-10348807570271 -51 454073\
    00;5650896475463 -51 45407298;-43100082670531 -52 45407279;-29568353795 -44 45407277;-3005\
    7557951507 -52 45407275;19749516866261 -52 45407274;-8398784532797 -50 45407272;-250930544\
    7267 -52 45407269;7322821253545 -51 45407268;-17857635158875 -52 45407266;-3086293036313 -\
    50 45407265;21782615749113 -51 45407247;-31343932418771 -52 45407245;-8959421099363 -52 45\
    407243;-10383554164281 -52 45407242;14661438747767 -52 45407240;-22323741586055 -52 454072\
    37;-53515636340363 -52 45407236;-239131944631 -51 45407234;-15597215005479 -51 45407233;-3\
    012379715371 -51 45407232;-15823163463667 -51 45406703;9107400763761 -49 45406639;-3456456\
    3051807 -52 45406575;-71505016545793 -52 45406573;-5194828262259 -51 45406571;-87299457122\
    77 -52 45406543;9986739905059 -50 45406541;-18346351931441 -52 45406539;-22880041086021 -5\
    2 45406479;8096678130459 -49 45406477;-36129638455283 -52 45406475;-33682055622245 -51 454\
    06383;-23201223725819 -52 45406381;-5503710056389 -50 45406379;55712639819539 -52 45406378\
    \x3b1379759190587 -48 45406376;27788376938851 -52 45406373;-5699815356509 -51 45406351;-21\
    406479956441 -52 45406347;-23729903001049 -51 45406346;-36513704615759 -52 45406344;171439\
    22238093 -52 45406341;-4787375196515 -50 45406287;-18083535508249 -51 45406285;-3161297016\
    2795 -52 45406283;28446458558071 -52 45406282;22793831972617 -51 45406280;23693153417633 -\
    52 45406277;-34340071107647 -52 45406276;7155254349193 -52 45406274;14565311111235 -51 454\
    06255;-73240137363965 -52 45406253;1809926963265 -49 45406251;41012527928841 -52 45406250;\
    23768448828137 -51 45406248;9533216903459 -51 45406245;-3627847957155 -50 45406244;-576167\
    987335 -49 45406242;27494024181123 -52 45406241"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 1088).take 219) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.rows.drop 64).take 219
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 64 219
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 6328).take 403) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows).drop 184).take
        403 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 184 403 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 622
    (certificateNumeral% "247654630793170098833586273014954426230813959043836828329124711899683\
    7834467108440249695607136800367427261057545146168773659483918974131955806436660224025557\
    3203884802140036850398317028764862866899406580280050690622931269678787914386384519583206\
    8421837561815500815319506812736750572970")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 1088).take 219)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 6328).take 403) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "19855456745691 -52 45405615;208949480\
    3023 -49 45405519;-4134320383817 -49 45405517;-8098523426121 -52 45405514;-9089520657957 -\
    52 45405455;8708050169121 -52 45405453;51012106319327 -52 45405450;35516054799499 -52 4540\
    5448;44662668114973 -52 45405359;975785721145 -50 45405357;5413695029127 -51 45405354;-271\
    4919415539 -51 45405352;-4458889113191 -50 45405349;38522717011049 -52 45405327;-480280684\
    6909 -52 45405325;82312023404699 -52 45405322;36900137420935 -52 45405320;1033933189737 -5\
    2 45405317;9542586919575 -52 45405316;-121951193013 -50 45405261;-1272249171909 -48 454052\
    58;-1787770179407 -52 45405256;-5717736719489 -51 45405253;-8536885484813 -52 45405252;900\
    3156773117 -52 45405199;20908024848573 -52 45405197;15745242130051 -52 45405194;-228721258\
    71 -45 45405192;-2499544373755 -52 45405189;-9962370106579 -50 45405188;4144847325179 -50 \
    45405186;-2178233075815 -51 45405184;-2258500047517 -49 45403471;18552307587201 -52 454034\
    69;3120593444903 -49 45403466;20799997955947 -52 45403407;-18352221622643 -52 45403405;519\
    5173460273 -50 45403403;15082869726377 -52 45403402;4207048920169 -52 45403400;33121651776\
    53 -50 45403279;-984372160607 -50 45403277;8203928350443 -49 45403275;9009893511745 -52 45\
    403274;30498825640491 -51 45403272;-11879693336555 -52 45403269;205459373673 -52 45403268;\
    33596797842565 -52 45403151;39507048626603 -51 45403149;-33231399530277 -52 45403147;-5755\
    162146479 -52 45403146;716904476689 -48 45403144;-1519643003049 -51 45403141;-139072733315\
    13 -52 45403140;-34278294000327 -52 45403137;29656014023691 -52 45403136;62022712223 -44 4\
    5401519;-24711616585057 -52 45401263;24871942053565 -52 45401261;-22731381656359 -52 45401\
    258;2147992222607 -51 45401253;6777824042753 -52 45401231;-18721604579391 -51 45401229;412\
    26495853451 -52 45401226;-6292491567113 -52 45401224;-14474302563485 -51 45401221;84444944\
    01427 -50 45401220;666370908671 -50 45401101;7060063577115 -51 45401093;32599503254077 -5\
    2 45401092;-16788285149547 -52 45401088;5477670063067 -49 45350221;-4881362560955 -52 4535\
    0218;5277368939701 -50 45350095;80578015061945 -52 45350090;-8948722151025 -52 45350087;13\
    286057132677 -52 45350086;6095282397355 -51 45349999;2212960740571 -49 45349994;8877250610\
    887 -50 45349991;22621098552035 -52 45349990;-64324593096713 -52 45349901;-5715754506129 -\
    52 45349899;-1335297103267 -48 45349898;1331243127371 -48 45349894;-5314154662371 -52 4534\
    6287;42618260967423 -51 45346127;-16411094548907 -52 45346125;-64699176107841 -52 45346122\
    \x3b119681558971193 -52 45346031;34929991068613 -51 45346029;-7577837344415 -52 45346027;7\
    9438602697171 -52 45346026;-19777356456967 -51 45346023;107553288733627 -52 45345999;99999\
    515959169 -52 45345994;-6184941280951 -51 45345991;-36262548661079 -52 45345990;1372620635\
    8009 -51 45345935;22003227190341 -52 45345933;22363049828265 -52 45345931;-11212904571419 \
    -52 45345930;53046726966889 -52 45345927;-6426669144285 -52 45345926;-12239420532449 -51 4\
    5345925;-23050078022823 -52 45345924;2649612710137 -49 45345903;33785199349 -45 45345898;6\
    818409033797 -50 45345895;-4837017615629 -50 45345894;-10275554613637 -52 45345892;3019762\
    0688511 -52 45345807;20277991888717 -51 45345805;20432386774693 -52 45345803;-855571024494\
    1 -50 45345802;-58344579301029 -52 45345799;-19251776023831 -52 45345798;-12298670169915 -\
    51 45345797;6450999995245 -51 45345796;18187745980757 -52 45345795;-16613128589957 -52 453\
    45793;-2416392108347 -52 45345792;-142385294926649 -51 45344175;-49481436168083 -52 453441\
    73;17367952337863 -50 45344109;9518267642481 -51 45344107;-55006498275695 -52 45344077;574\
    27114864247 -51 45344075;-25731888452359 -51 45344074;-7096190683579 -50 45343951;31834722\
    908213 -52 45343949;-33691251687447 -52 45343947;34156856697287 -51 45343946;1213290045820\
    9 -51 45343943;4059800642165 -50 45343942;20937047767815 -51 45343917;5982911639797 -51 45\
    343915;66471716457785 -52 45343914;277984239857 -46 45343910;-1459325348647 -51 45343909;-\
    4855156634395 -47 45343855;47473854641571 -51 45343853;-18157669489835 -52 45343851;-54129\
    262619921 -51 45343850;-30305006499337 -51 45343847;24092003516109 -51 45343846;-155450685\
    60315 -51 45343845;-596282145263 -49 45343844;-20823139846849 -52 45343843;-7651438882417 \
    -49 45343757;-1838717053117 -48 45343755;36651827825957 -52 45343754;50136571991283 -52 45\
    343750;-15119468596571 -52 45343749;-2427688585049 -49 45343747;22461047450135 -52 4534374\
    4;-233060098999105 -52 45343053;2865376717513 -52 45343050;-297629563038583 -52 45342927;-\
    95534570819747 -51 45342922;-32837280188741 -51 45342919;-183291191775 -49 45342918;447780\
    18955115 -51 45342831;-36373198396589 -51 45342826;-6427415002427 -49 45342823;-4749764343\
    1915 -51 45342822;-76603762802131 -52 45084079;1502204375739 -51 45084077;5528151152569 -5\
    2 45084015;-716159369325 -47 45084013;21188745318917 -52 45084011;-1622351887163 -50 45083\
    951;-14910769449593 -52 45083949;3164060332353 -49 45083947;-2532277619047 -50 45083945;33\
    8085726219 -49 45083917;-4455375355237 -50 45083915;-8833525553411 -50 45083913;-124510314\
    45793 -51 45083887;-4254053780209 -52 45083885;25260476273551 -52 45083883;-4411628249425 \
    -52 45083881;2370137154489 -52 45083880;131503661879 -47 45083879;717761831869 -48 4508385\
    5;-369615343485 -47 45083853;-21296310215815 -52 45083851;-5077659289035 -52 45083849;2010\
    994161709 -52 45083848;9709683795569 -52 45083847;22447275118609 -51 45083823;401959313381\
    69 -52 45083821;-83622822751815 -52 45083819;14227257532361 -52 45083817;-1908570375 -51 4\
    5083816;6908717077095 -51 45083815;2355767963419 -51 45083814;3619339583273 -51 45083813;-\
    2220754682507 -48 45083791;11638361686301 -52 45083789;-76887878086321 -52 45083787;-34623\
    38445449 -52 45083785;1189215715247 -51 45083784;9991197425363 -52 45083783;1675754359617\
    7 -52 45083782;23397364354767 -51 45083781;2582384073695 -50 45083780;-7352168323137 -51 4\
    5083757;-3474896035359 -50 45083755;-16530336601107 -51 45083753;-24114654494621 -52 45083\
    751;-13048578575487 -52 45083750;10587017080791 -51 45083749;-2326578753845 -51 45083748;1\
    1883102842953 -51 45083695;6384762286221 -50 45083693;5015105428423 -52 45083691;228711950\
    6429 -51 45083689;-2329152866299 -51 45083688;-13148319318113 -51 45083687;-1570731114679 \
    -52 45083686;-2604047019911 -51 45083685;-20431859634513 -51 45083684;-451110872423 -47 45\
    083683;-7792146789383 -50 45083681;6479671428559 -51 45083663;538804449453 -49 45083661;-2\
    3978100540333 -52 45083659;455350111035 -51 45083657;-1441687077563 -49 45083656;-17515326\
    212735 -52 45083655;2020480027559 -51 45083654;6972958584365 -50 45083653;-7125826624357 -\
    50 45083652;-5540869903901 -49 45083651;-26774296022641 -51 45083649;-5500368867911 -50 45\
    083648;-8171263076215 -49 45083055;-2125253335205 -49 45083053;-7630944948933 -51 45082991\
    \x3b-16285733131877 -50 45082989;-2214982195085 -50 45082987;-40862419858033 -50 45082927;\
    321796004579 -47 45082925;-124789972766595 -51 45082923;-504106466331 -50 45082863;-175773\
    50047585 -51 45082861;-18108272352191 -50 45082859;8951039886165 -51 45082831;-13240462596\
    709 -51 45082829;24289254312401 -51 45082827;12458656881885 -51 45082799;-11756468146711 -\
    51 45082797;11718428020385 -50 45082795;30611751111283 -51 45082793;16234297073201 -50 450\
    82791;8560578090047 -50 45082790;-5205983174947 -49 45082789;-2951072083297 -48 45082767;1\
    7838436269353 -51 45082765;-24584689919083 -51 45082763;1558926009475 -51 45082761;9112215\
    32733 -48 45082759;5169580005211 -49 45082758;7465335562107 -51 45082757;-467221689589 -4\
    6 45082756;4531274933133 -51 45082733;-5360206275591 -51 45082731;18581410678707 -50 45082\
    729;5063176026755 -50 45082727;-21242937642257 -51 45082726;-463206524933 -47 45082725;178\
    6006350773 -50 45082724;15770977472309 -50 45082671;-8981359356419 -50 45082669;-463976531\
    163 -51 45082667;-4615924737407 -51 45082665;781088234379 -47 45082663;444888382931 -47 45\
    082662;-24379690088815 -51 45082661;4026579358549 -50 45082660;8534738925197 -50 45082659;\
    -206932972645 -50 45082657;4654062381067 -49 45082031;1037117170131 -51 45081965;-12120023\
    916851 -51 45081871;2252227352055 -51 45081869;293714090405 -47 45081867;-5389762461523 -5\
    1 45081865;-13871060255155 -51 45081864;-26157675987791 -51 45081807;-24413250950111 -51 4\
    5081805;-2752174820147 -50 45081803;-1864254125019 -50 45081801;-4410889660717 -49 4508180\
    0;-139670998247 -47 45081799;-6681516609699 -50 45081798;-1997165668803 -50 45081773;43820\
    5128953 -47 45081771;6144377346051 -51 45081768;17833961058655 -51 45081766;-756713768137\
    9 -50 45081765;17243076870019 -51 45081711;9542114721729 -51 45081709;-1570374916109 -50 4\
    5081707;-10270486348521 -51 45081705;7664998781765 -50 45081704;2314271479125 -50 45081703\
    \x3b4234146606795 -50 45081702;-6037261785751 -50 45081701;245362877335 -50 45081700;-5520\
    702890899 -50 45081699;35297247241159 -51 45081613;1385296281215 -47 45081611;998758277662\
    7 -51 45081608;-3400537945777 -51 45081606;1030218639821 -50 45081605;1163178732391 -49 45\
    081603;76412964941 -50 45081600;-18268025534303 -52 45071791;11412551972619 -52 45071789;-\
    31085517760701 -51 45071727;-1380070390765 -48 45071725;7478469888823 -52 45071723;-199350\
    1938121 -51 45071663;-1987514798667 -52 45071661;-4396964680435 -52 45071659;-287133545944\
    07 -52 45071657;25160535218601 -52 45071631;-19901822920753 -52 45071629;-2116072086437 -4\
    9 45071627;-27102128831267 -52 45071625;-3648481309175 -50 45071624;4500627658953 -50 4507\
    1599;-4222831506953 -49 45071597;9725265109581 -51 45071595;3318532396143 -48 45071593;194\
    24018586249 -52 45071592;-17229577837125 -52 45071591;2678797360013 -49 45071567;492193488\
    8399 -50 45071565;-13271717287917 -52 45071563;-14939193653183 -50 45071561;2351365058231\
    7 -52 45071560;-1287453826005 -48 45071559;49471175703941 -52 45071535;3865738018903 -52 4\
    5071533;3146245148969 -51 45071531;62104045626347 -52 45071529;-12485388350971 -52 4507152\
    8;-46861524490541 -52 45071527;53889834683641 -52 45071526;120565786049 -44 45071525;-9429\
    246570853 -52 45071471;-6221838172579 -49 45071469;-9916964119345 -51 45071467;98051239443\
    09 -52 45071465;-22969175829305 -52 45071464;-17096712320303 -52 45071463;-37642655644933 \
    -51 45071462;-1091372316101 -51 45071461;-6997091725189 -51 45071459;21078648918139 -52 45\
    071439;-7798785331127 -50 45071437;-772308533637 -47 45071435;-345057444171 -52 45071433;4\
    4116708278343 -52 45071432;-1714876797633 -51 45071431;-6003766168713 -50 45071430;6319081\
    679803 -52 45071429;-45520501217137 -51 45071427;-11074366853905 -51 45071426;129666810066\
    3 -52 45071407;487789977821 -49 45071405;-14956900899853 -51 45071403;12001980792671 -51 4\
    5071401;-18985880415837 -52 45071400;19153940582519 -52 45071399;-12818617743003 -52 45071\
    398;-75290349060967 -52 45071397;-5893630049879 -49 45071395;-43522087625687 -52 45071394;\
    -5050850463351 -52 45071393;-3870725170921 -51 45071375;-4122087310319 -51 45071373;843001\
    6383103 -51 45071371;5563571507221 -51 45071369;33238391534475 -52 45071368;-919293313101\
    9 -52 45071367;3666117779097 -52 45071366;-3524837853709 -50 45071365;-325402055791 -52 45\
    071363;33389743922831 -52 45071362;20028746521267 -51 45071361;16916847025591 -52 45071360\
    \x3b-262747847227 -47 45070767;-15677141416803 -51 45070765;-25090344357281 -51 45070703;-\
    141282714801 -51 45070701;-5895533529251 -51 45070699;-78570482201121 -52 45070639;-229061\
    8977641 -51 45070637;-29685657596709 -52 45070635;-6030212912349 -50 45070575;-15260962578\
    031 -52 45070573;-5544922207347 -49 45070571;-4595333497065 -51 45070543;1529887887817 -5\
    0 45070541;40199945358111 -52 45070539;59928259263649 -52 45070511;-2106748708285 -49 4507\
    0509;7579385677487 -50 45070507;39484444872597 -52 45070505;20800189866199 -50 45070503;58\
    05120408753 -51 45070502;13986482330985 -52 45070501;-2404573085017 -50 45070445;-18224316\
    555 -41 45070443;317480983605 -52 45070441;-8008447325445 -51 45070439;94993302027 -48 450\
    70438;22714232910345 -52 45070437;360904834361 -51 45070415;5894009859993 -50 45070413;-26\
    678108418677 -52 45070411;-44274091405235 -52 45070409;-6337859851323 -49 45070407;-277299\
    3883685 -51 45070406;27592507030311 -52 45070405;6816317688975 -52 45070403;-564173891609\
    7 -50 45070402;-8812298222065 -50 45070383;5428681670457 -52 45070381;-38748497200307 -52 \
    45070379;-24442551276995 -52 45070377;18954879764433 -52 45070375;-36973378563285 -52 4507\
    0374;13662530995735 -51 45070373;-6719446809333 -52 45070371;28948228886765 -52 45070370;-\
    2297410470205 -50 45070369;20746867874445 -51 45069807;-30841609702147 -51 45069743;-22604\
    97313749 -50 45069679;11797432505969 -52 45069677;-6170836687983 -52 45069675;-11092646337\
    599 -52 45069615;11406119844605 -52 45069613;36138580432777 -51 45069611;20137645510139 -5\
    1 45069609;1965524962243 -52 45069583;11283280618091 -51 45069581;-4678087808039 -49 45069\
    579;-18388006883949 -52 45069577;-24395560617701 -52 45069576;-27880609233657 -52 45069551\
    \x3b-4992221199269 -51 45069549;-1001840953363 -49 45069547;54776188922497 -52 45069545;-1\
    3262207862227 -51 45069544;-2830553392957 -52 45069543;37010663914789 -52 45069519;-175305\
    3222385 -52 45069517;676888947927 -49 45069515;-44833258862815 -52 45069513;-1040160364577\
    3 -51 45069512;7297016070759 -52 45069511;4596292310717 -52 45069510;-5829653173947 -51 45\
    069487;-39001272209503 -52 45069485;-446185853673 -47 45069483;-58389490949869 -52 4506948\
    1;-38246071359197 -52 45069480;-39191677970763 -52 45069479;35148443817665 -51 45069478;10\
    444711588137 -52 45069477;7406913971613 -52 45069423;45122571861523 -52 45069421;-64335449\
    8675 -50 45069419;3731793968667 -49 45069417;24337912100191 -52 45069416;121847652721 -51 \
    45069415;-3554751804211 -52 45069414;-81350620341493 -52 45069413;-7877896983125 -50 45069\
    411;-10697278878961 -51 45069391;-12634467941219 -52 45069389;-25258519613313 -51 45069387\
    \x3b-34021469643741 -52 45069385;-32098700725937 -52 45069384;9648778585659 -51 45069383;8\
    22800468279 -51 45069382;-77785800029 -46 45069381;-26733042424713 -52 45069379;4259468444\
    545 -52 45069378;-50781335863061 -52 45069327;13786242306693 -52 45069325;-12446737556863 \
    -50 45069323;32042152134813 -52 45069321;-11672815107161 -50 45069320;13825047177285 -51 4\
    5069319;-13153639720419 -51 45069318;-82964066317477 -52 45069317;-32649735910207 -52 4506\
    9315;45930982301927 -52 45069314;7053720489107 -51 45069312;306286706515 -45 45068783;-221\
    60394098623 -51 45068719;12400040916191 -50 45068655;-8319362074617 -51 45068653;106794913\
    57957 -51 45068651;29711635253723 -51 45068559"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 1307).take 249) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.rows).drop 283).take
        249 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 283 249 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 6731).take 478) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows).drop 75).take
        478 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 75 478
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 727
    (certificateNumeral% "292593179029384516843571539196105486869824932177049525517486670422817\
    3313882144920067530789648151528141137927125276706519544409542006990270302639519806611076\
    8571344306328253401895543161626513119149029592279682110772815194374890400603938265364875\
    720424060722882094813208927952413261551583434908480889509205")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 1307).take 249)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 6731).take 478) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1004994013385 -49 45068557;-12328561\
    486843 -51 45068555;3168837538409 -51 45068527;-2404985060487 -51 45068525;21304994875867 \
    -51 45068523;24096251833643 -51 45068495;-1102722166175 -50 45068493;6128544277963 -51 450\
    68491;-11095170362575 -51 45068463;10667603046573 -51 45068461;-6274181093079 -50 45068459\
    \x3b-2314264728415 -51 45068456;-350544986861 -51 45068455;9164569913983 -50 45068454;-110\
    68765216309 -50 45068453;-3404397007869 -49 45068399;4187925652991 -51 45068397;-282528584\
    24103 -51 45068395;-4564649870743 -50 45068392;1350705092431 -49 45068391;3552666860645 -5\
    1 45068390;-37720075005409 -51 45068389;164913239787 -51 45068387;-10328396540595 -50 4506\
    8367;44823284959 -49 45068365;-14248119851223 -50 45068363;-5151250358367 -49 45068360;290\
    5506086969 -51 45068359;-6784322578255 -51 45068358;11682636958735 -50 45068357;3482070292\
    521 -49 45068355;-23036020778535 -51 45068354;27749424560661 -51 45067695;-10861146183289 \
    -52 45067567;-9392365907189 -52 45067565;25696982379679 -52 45067561;-36173221717901 -52 4\
    5067535;23082742308539 -52 45067533;-9834178657341 -51 45067529;12653892960425 -52 4506752\
    8;16300314775713 -52 45067501;-10775764935245 -52 45067497;-20799960829737 -52 45067496;-2\
    4962480503453 -52 45067471;15835134548781 -52 45067465;13567168644697 -51 45067464;5733728\
    0525 -49 45067463;39282816819029 -51 45067439;-55825233696837 -52 45067437;-5824935685135\
    9 -52 45067433;867805274709 -47 45067432;40750473623901 -52 45067431;-21358815109347 -52 4\
    5067430;43875979214483 -52 45067429;11802856998495 -52 45067375;8889682886683 -51 45067373\
    \x3b23353021993273 -52 45067369;23929754515499 -52 45067368;2725215515961 -48 45067367;-19\
    65583739475 -50 45067366;-10156751315683 -52 45067365;-614670007105 -52 45067363;328550812\
    09835 -51 45067311;-7450896636265 -50 45067305;18870423477717 -52 45067304;29386940050265 \
    -52 45067303;1110535886537 -48 45067301;154386133741 -50 45067299;38989374615157 -52 45067\
    279;12663630362817 -51 45067277;1136955970471 -52 45067273;19431975395237 -52 45067272;877\
    6092070679 -52 45067271;11371434554389 -52 45067270;-13195688370597 -52 45067269;148186757\
    157 -49 45067267;6985458745743 -50 45067265;169905361739 -44 45067264;-23399134668305 -52 \
    45066735;883383105313 -52 45066671;1267496032003 -50 45066607;-10716504961711 -50 45066543\
    \x3b-906445173799 -52 45066541;6401828775391 -52 45066539;-14901391858255 -52 45066537;960\
    5763105845 -52 45066511;9915019113329 -52 45066509;2005013969429 -52 45066507;-2806988201\
    7 -47 45066505;-3264619131165 -52 45066504;-13516696793397 -51 45066479;448545751 -42 4506\
    6477;-2074772488579 -52 45066475;99755739869 -51 45066473;7236119837189 -52 45066472;13231\
    699574319 -52 45066471;-3506321073617 -52 45066447;-7375762946125 -50 45066441;18133206317\
    279 -52 45066440;-24911896735945 -52 45066439;4014081733809 -51 45066415;-1854953626955 -5\
    1 45066413;10884001965403 -52 45066411;-2683667992059 -51 45066409;-2801204610983 -52 4506\
    6408;16290265871 -52 45066407;1342329859295 -51 45066406;-1923668361109 -52 45066351;38618\
    57743611 -51 45066349;-1662561783645 -52 45066347;19911647005841 -52 45066345;755212589027\
    3 -52 45066344;544816498345 -52 45066343;2523078886783 -51 45066342;-714673056909 -49 4506\
    6341;604190781749 -48 45066339;-5498837114877 -51 45066287;-3130033522879 -51 45066281;363\
    4458228419 -52 45066280;1183706407759 -52 45066279;2753522880569 -50 45066277;-11584465394\
    59 -50 45066275;-7503308658957 -51 45065647;15146777744263 -51 45065581;-58408594008675 -5\
    2 45065519;14570544111871 -51 45065517;-8260335537937 -50 45065515;214294433975 -46 450655\
    13;15836237078953 -51 45065487;24322387830055 -52 45065485;-1650064677945 -48 45065483;-31\
    688434302587 -51 45065481;25202172405847 -52 45065480;1792220867203 -51 45065453;-21015746\
    29393 -49 45065449;4159413490715 -49 45065448;-3267149420897 -51 45065423;2419793056429 -5\
    0 45065421;-2819236921795 -51 45065419;-13389946893425 -50 45065417;19194116096969 -52 450\
    65416;17467301321601 -51 45065415;-1975793506961 -50 45065414;-26921097911245 -50 45065391\
    \x3b4740181438185 -52 45065389;-13127124554545 -51 45065387;-50907642692081 -52 45065385;-\
    2165320917237 -50 45065384;-77353661774097 -52 45065383;-21692417886023 -51 45065382;-6415\
    4640205389 -52 45065381;-29798665768807 -52 45065327;-9911125734867 -52 45065325;841614940\
    6887 -51 45065323;27070335102891 -51 45065321;-3942963083839 -50 45065320;32559016858659 -\
    52 45065319;4465099270177 -51 45065318;-21672905442139 -52 45065317;1869532299875 -50 4506\
    5315;22263942604761 -52 45065231;18968953709613 -51 45065229;-851523705 -43 45065227;-7218\
    4791299313 -52 45065225;2106980009093 -51 45065224;-4193906409613 -49 45065223;45627902996\
    293 -52 45065222;15751028266707 -52 45065221;4276045476815 -51 45065219;16176514062819 -5\
    2 45065216;-7553831153797 -51 45064687;13526309283 -46 45064623;-46998297216479 -52 450645\
    59;-7286786211993 -52 45064495;-9876697537613 -51 45064493;-54840325012327 -52 45064491;-9\
    961043998547 -50 45064489;-3785581223919 -49 45064463;18947046968865 -52 45064461;35566081\
    18165 -50 45064459;-979888086627 -52 45064457;2690394386757 -50 45064456;-48562689769221 -\
    52 45064431;-4501872183733 -52 45064429;-9630101089165 -51 45064427;-13338527648513 -51 45\
    064425;10521397648537 -51 45064424;-10384393700405 -52 45064423;8548124573053 -52 45064399\
    \x3b-6328300223141 -52 45064393;-6933327772101 -52 45064392;4832765478141 -50 45064391;206\
    9988643183 -52 45064367;8525363945911 -51 45064365;-13595871609731 -51 45064363;-198845163\
    11467 -52 45064361;12831703291229 -52 45064360;-16655123865843 -52 45064359;-393369127461\
    7 -52 45064358;-8245397260441 -51 45064303;-9804532181541 -51 45064301;4153277389695 -52 4\
    5064299;-51177136491 -47 45064297;-11147209074919 -51 45064296;-590396831025 -47 45064295;\
    13890015948829 -52 45064294;6128196583597 -51 45064293;1563953300517 -51 45064291;-6294324\
    646495 -50 45063599;1545625311251 -48 45063597;10643980078845 -50 45063533;1738367690237 -\
    51 45063531;913118671097 -51 45063439;-63897358423741 -52 45063437;3241683466941 -52 45063\
    435;4752729787893 -51 45063433;4129810528277 -50 45063432;16187735716347 -51 45063375;-182\
    80152213263 -51 45063373;9022754530455 -51 45063371;9525920134899 -52 45063369;42840436581\
    63 -51 45063368;9130896571287 -52 45063367;7319366065517 -51 45063366;146217298046767 -52 \
    45063341;5098842151651 -50 45063339;10844068574321 -50 45063336;25470913779053 -51 4506333\
    4;-24358928103643 -51 45063333;2811149797319 -48 45063215;119781213421569 -52 45063213;878\
    55617506123 -52 45063211;60571213704719 -52 45063209;-153269706727 -50 45063208;9887924280\
    15 -50 45063207;9675911533793 -50 45063206;20750379335081 -52 45063205;-554558477157 -46 4\
    5063202;-6621478706293 -52 45063201;-5184841044497 -52 45063181;49880892192263 -52 4506317\
    9;4041099279109 -50 45063176;727800393739 -51 45063174;-3316239969481 -51 45063173;-200217\
    2009181 -52 45063169;-2957337040591 -50 45063168;-22514045560757 -51 45062575;-25574509239\
    989 -51 45062573;-17095382323835 -50 45062509;-6066836801955 -49 45062507;-27269257975765 \
    -50 45062415;54608796743323 -52 45062413;-6409491691723 -51 45062411;-20156260847427 -52 4\
    5062409;-33142177589159 -52 45062408;11786668344141 -52 45062351;18121361323027 -49 450623\
    49;-63853407637311 -52 45062347;3200585718927 -50 45062345;35245748165705 -52 45062344;782\
    6564721469 -52 45062343;-6365450232429 -51 45062342;90446000302653 -52 45062317;4253708270\
    9419 -52 45062315;29555700302285 -51 45062312;98971201957285 -51 45062310;-500894407527 -4\
    8 45062309;11427214789553 -50 45062191;33962066507079 -52 45062189;-14500576190319 -52 450\
    62187;-25836990325357 -52 45062185;8774282177911 -51 45062184;17530972091913 -52 45062183;\
    -32620043414381 -52 45062182;48333955726531 -52 45062181;-19005216069155 -51 45062178;-354\
    4630635701 -49 45062177;-16651437950795 -51 44955119;2074732309841 -47 44955055;1999032756\
    407 -49 44954991;6865125638497 -50 44954989;10230343190893 -51 44954987;709306454089 -51 4\
    4954927;-18102557202085 -51 44954923;5520200587715 -51 44954895;35598360345 -45 44954893;-\
    13100539981297 -50 44954891;-3802113275307 -51 44954889;-12562820937059 -51 44954888;-8356\
    20223713 -47 44954831;-10392051167913 -50 44954829;-17923573581301 -51 44954827;6761956835\
    823 -50 44954825;860974295661 -47 44954824;-527420621623 -50 44954822;367558874745 -45 449\
    54799;39418116249561 -51 44954797;91616861497567 -51 44954795;-1242015212959 -49 44954793;\
    11663549063325 -49 44954792;-10973425103027 -50 44954790;-13650483816925 -49 44954789;-622\
    511846521 -50 44954767;8439419313761 -51 44954763;18791272916569 -51 44954760;438044460288\
    9 -50 44954758;934980238493 -48 44954757;18763133291531 -50 44954735;30168947881981 -51 44\
    954733;-6147182158681 -51 44954731;-1698160973281 -50 44954729;2851275187365 -50 44954728;\
    -29175668534813 -51 44954726;-48160507771821 -50 44954725;14756394570357 -51 44954724;-682\
    3207158469 -51 44954723;-4387379631409 -51 44954703;-20233914372661 -51 44954701;219670592\
    27787 -51 44954699;1760972211265 -51 44954697;-263357284449 -50 44954696;-13594260769847 -\
    51 44954694;-791865138843 -47 44954693;26892261055839 -51 44954692;29426504618017 -51 4495\
    4691;17640657489179 -50 44954690;12558388661011 -51 44954639;-5320690405641 -48 44954637;-\
    8136842068077 -49 44954635;-7152235243075 -51 44954633;-1724894856161 -51 44954632;6597589\
    266311 -49 44954630;-24563489028433 -51 44954629;18704160523059 -50 44954628;-995419183906\
    3 -50 44954627;52152682658213 -51 44954626;22652935550567 -51 44954624;2795231463805 -51 4\
    4954095;1716844035517 -51 44953903;-28420749470961 -51 44953871;-35263022637293 -50 449538\
    69;-103304568852831 -51 44953867;3323469108019 -49 44953865;16997360933721 -50 44953864;-1\
    248588293083 -48 44953807;-3177550918245 -47 44953801;-67700655766961 -51 44953800;-972893\
    643785 -49 44953775;7655485104287 -49 44953769;41744002834465 -50 44953768;51566222447933 \
    -51 44953766;11004245540111 -51 44953765;1925250410621 -50 44953743;-1938486651905 -48 449\
    53736;-1411369337089 -49 44953734;-18085088411129 -51 44953733;47115917065921 -51 44953679\
    \x3b-1907325729315 -50 44953677;70804994167913 -51 44953675;454953448341 -51 44953673;-239\
    48117341937 -51 44953672;3166691573461 -50 44953670;-9589581810571 -50 44953669;-427220625\
    1929 -51 44953668;-931062604911 -46 44953667;40190701896247 -51 44953666;-12464164878493 -\
    51 44948975;-9106494981719 -49 44948911;-19583327015785 -51 44948847;-3408543972175 -52 44\
    948845;-3044121492715 -52 44948843;6941102769673 -49 44948783;3265752092045 -48 44948781;6\
    2787680147 -49 44948779;-5260875326983 -52 44948777;-420760456557 -50 44948751;-5681538226\
    2667 -52 44948749;-7420983992099 -52 44948747;-503500611747 -50 44948745;-112471276727059 \
    -52 44948744;-591246853803 -47 44948687;-4615239659743 -52 44948685;-26747646948553 -52 44\
    948683;-25581542855613 -52 44948681;77517402361661 -52 44948680;-5094391356085 -52 4494867\
    8;-29891523605107 -50 44948655;-152593225386767 -52 44948653;-17684319666709 -51 44948651;\
    13185752950783 -50 44948649;61591923975763 -52 44948648;-5502775512997 -52 44948646;-73288\
    187148275 -52 44948645;11332682630587 -51 44948623;-10646656995981 -52 44948621;-252171282\
    0123 -52 44948619;-461464811057 -46 44948617;39759646024845 -51 44948616;10146312061 -44 4\
    4948614;75628445142825 -51 44948613;12092382432229 -52 44948612;-10838614855043 -50 449485\
    59;-15685663154637 -49 44948557;-65186472647943 -52 44948555;-32906026707013 -52 44948553;\
    -640922777373 -51 44948552;-8492128435665 -49 44948550;7161286623609 -51 44948549;-7377771\
    13635 -51 44948548;18205308673455 -51 44948546;-231686320521 -47 44948527;-47589872719863 \
    -52 44948525;-2838606493511 -50 44948523;-5797249094791 -52 44948521;2422299902821 -51 449\
    48520;28525203075 -42 44948518;7543927912317 -52 44948517;-12524561938325 -52 44948516;-18\
    945493011109 -51 44948514;-5214791129083 -51 44948513;-2761490494369 -52 44948495;-2392922\
    6875261 -49 44948493;-18438728953605 -51 44948491;-1725759234865 -52 44948489;-42412147444\
    85 -51 44948488;-7531507888775 -51 44948486;-30019438964261 -52 44948485;12267849793823 -5\
    0 44948484;-3117155001277 -48 44948482;16253302171813 -51 44948481;15943011246165 -52 4494\
    8480;-13754776437673 -52 44947951;-122983209576065 -52 44947887;-1440201400299 -48 4494782\
    3;-17375230643025 -52 44947821;3117250141781 -50 44947819;3035031455943 -51 44947759;19441\
    037060279 -51 44947755;-16228868466999 -51 44947727;-6981909074347 -52 44947725;-248706308\
    14845 -51 44947723;-2893076280431 -49 44947721;-18698824833541 -51 44947663;-1649977800772\
    3 -50 44947661;7126379399871 -49 44947659;-5330183661049 -51 44947657;-2207024582129 -49 4\
    4947656;8941912583945 -51 44947654;26511579854725 -51 44947631;-17674707802395 -52 4494762\
    9;24565761266793 -51 44947627;-7235071929779 -51 44947625;67633733340687 -52 44947624;1710\
    3262186713 -49 44947622;-9893418134775 -52 44947621;-31008449188443 -51 44947599;-31828018\
    77655 -52 44947595;-8361093163797 -51 44947592;-5276286042833 -51 44947590;22478227763995 \
    -52 44947589;-3145088849973 -50 44947535;-74274286561859 -52 44947533;-14927388170319 -52 \
    44947531;-615374889263 -49 44947529;9368931122539 -50 44947528;-5235103410707 -50 44947526\
    \x3b-27993687914301 -51 44947525;516822643443 -52 44947524;-5165803733855 -52 44947522;407\
    32349511895 -52 44947503;19843306821103 -51 44947501;16894683932139 -50 44947499;993197647\
    9169 -50 44947497;2496710823881 -51 44947496;-9309808337203 -49 44947494;-8414706510631 -4\
    9 44947493;1761034848285 -51 44947492;68323332041377 -52 44947490;-76489263389563 -52 4494\
    7489;-152867184052623 -52 44946863;-6536393239679 -49 44946735;39542402492177 -52 44946733\
    \x3b12438645883313 -52 44946729;6265421717613 -50 44946703;-180063169434107 -51 44946701;-\
    19793870321723 -50 44946697;13109190876859 -50 44946696;17875146465085 -51 44946639;160477\
    6188295 -50 44946633;-34347519143431 -52 44946632;13502969635021 -52 44946607;121238330870\
    319 -52 44946605;84955407045079 -52 44946601;-66192339189109 -51 44946600;2744246246631 -4\
    9 44946598;86759442304345 -52 44946597;9470304525539 -51 44946575;21717903102429 -51 44946\
    573;7962335095569 -52 44946569;-395889290963 -50 44946568;84400380769629 -52 44946566;9076\
    209066111 -50 44946565;18241779616459 -51 44946564;44415422496107 -52 44946509;36712677427\
    387 -52 44946505;1882465127311 -50 44946504;1167389612985 -52 44946502;-3274939570813 -50 \
    44946501;-14099733202587 -51 44946500;-72813208880981 -52 44946447;-21443067063385 -50 449\
    46445;20573162739179 -52 44946441"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 1556).take 283) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.rows.drop 20).take 283
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 20 283 (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 7209).take 502) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows).drop 41).take
        502 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 41 502 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 785
    (certificateNumeral% "119846208990821060515286864017010215828770455759137426721298299247096\
    2588838218435175777163402262630564989886720282689821845439738823194687010924904484881133\
    6041537172001567019860012015081210458291367182036623433639335135589963808001563282649830\
    1477557023923730321358618499167856571938945694074710017086674261")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 1556).take 283)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 7209).take 502) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-26030711371729 -52 44946440;-3016283\
    1745749 -52 44946438;-51139664426887 -52 44946437;-36136757662169 -52 44946436;30800986181\
    851 -52 44946434;18970276455111 -51 44946432;-25227766004361 -51 44945839;27692267424175 -\
    52 44945837;7129112309251 -52 44945773;-13040523920895 -51 44945711;57023339399417 -52 449\
    45709;203203892227 -50 44945707;6785938151591 -51 44945705;-3239677690435 -51 44945679;967\
    8569848835 -49 44945677;9516943625559 -51 44945675;4543354729655 -52 44945673;491579388835\
    21 -52 44945672;14592000617033 -52 44945615;24738772359183 -52 44945613;40561831257701 -5\
    2 44945611;20418987978351 -51 44945609;30420668562753 -52 44945608;-10222721973757 -51 449\
    45606;13882321418395 -52 44945583;3416846354211 -51 44945581;882946093199 -50 44945579;112\
    02070108879 -51 44945577;118517084535 -46 44945576;329535451071 -52 44945574;568190132537 \
    -50 44945551;-36096777634939 -52 44945549;3078152265609 -50 44945547;-19102600071869 -52 4\
    4945545;3748763128495 -51 44945544;-2925741934975 -51 44945542;-8417069113771 -52 44945541\
    \x3b-9372387835825 -52 44945540;7506792437513 -51 44945485;-26520676937 -46 44945481;54751\
    69937861 -52 44945480;24650493805829 -52 44945478;-23340502175983 -52 44945477;21221444009\
    671 -51 44945476;-6604514768013 -49 44944687;389991955729 -48 44944685;2808986716755 -51 4\
    4944681;81909617792653 -52 44944655;11886121379411 -50 44944653;32414352657891 -51 4494465\
    1;34076096297717 -52 44944649;-40054254967575 -52 44944648;-13525325781595 -52 44944591;-1\
    308901851087 -51 44944585;10681416591379 -52 44944584;-5341124556957 -52 44944582;-5568601\
    6177205 -52 44944559;13099376809221 -49 44944553;-93251555730045 -52 44944552;352465660035\
    9 -52 44944550;-68403732322565 -52 44944549;-9869260111837 -50 44944527;39752224458743 -5\
    2 44944521;23130006951289 -51 44944520;-4782727131 -52 44944518;15290374316841 -52 4494451\
    7;3339288911189 -51 44944516;17929042511737 -50 44944399;68929757069469 -52 44944397;95672\
    6568821 -46 44944395;-10256570800095 -52 44944393;34447238820913 -52 44944392;-98120070594\
    77 -52 44944390;-5605360505763 -52 44944389;-19041260905225 -52 44944388;21327210819213 -5\
    2 44944385;2675665213557 -51 44944384;-3826529376025 -52 44942767;-18837121958159 -52 4494\
    2639;4865282978179 -48 44942637;41303484791655 -52 44942633;-5047465089423 -52 44942607;86\
    33557778069 -52 44942605;-14254919609499 -50 44942601;-11332685889369 -51 44942600;1318039\
    895611 -49 44942543;2242544193065 -49 44942537;10249192337709 -52 44942536;4084299550541 -\
    50 44942511;-4231047514903 -50 44942509;53859570165423 -51 44942505;-10703984356693 -50 44\
    942504;22730834202349 -51 44942502;20181288458491 -50 44942501;-14322526840849 -52 4494247\
    9;-4448054729303 -49 44942477;-6620420408589 -52 44942473;-8572837982133 -52 44942472;1981\
    727190465 -49 44942470;-10333021882649 -52 44942469;13279258023993 -50 44942468;1186361758\
    1135 -51 44942351;13108672577217 -52 44942349;-64494299667811 -52 44942345;-4300948619183 \
    -51 44942344;-10957589049969 -51 44942342;-182189316003 -51 44942341;-41943508962585 -52 4\
    4942340;-1428709949995 -52 44942336;-39111962900265 -52 44941615;15911992489117 -52 449416\
    13;4559546810751 -51 44941609;-7262313206883 -50 44941583;-5308977519167 -52 44941581;-118\
    68807370301 -51 44941579;-44301852167775 -52 44941577;-15438680545245 -52 44941576;8299440\
    88291 -51 44941519;-10983232604677 -51 44941513;-1894179103275 -52 44941512;70485133097 -5\
    0 44941510;11096886948679 -52 44941487;21095157323251 -52 44941481;13605330433407 -52 4494\
    1480;1507112545631 -48 44941478;-1333800883789 -48 44941455;2079950107361 -52 44941449;526\
    49696987257 -52 44941448;-57458605884391 -52 44941446;-19977621503273 -52 44941445;3881347\
    7240725 -52 44941444;81065295367107 -52 44940591;40403467034979 -52 44940589;2027470631161\
    3 -52 44940585;-10352795138851 -51 44940559;-22403347150759 -52 44940557;23973754321747 -5\
    2 44940553;-18117139604845 -52 44940552;-113345419651 -50 44940495;-1211795274591 -52 4494\
    0489;-21259767116907 -52 44940488;23260365454963 -52 44940463;-7218937582043 -52 44940457;\
    1816725530097 -51 44940456;-14523145149191 -52 44940454;18203760995111 -52 44940453;150142\
    22133897 -51 44940367;5146757285973 -52 44940365;34299215847205 -52 44940363;3547748045374\
    9 -52 44940361;3505743627535 -52 44940360;5128357081157 -51 44940358;-51655653816045 -52 4\
    4940357;-3266082897079 -50 44940355;1502284410141 -50 44940354;-10402032550533 -51 4494030\
    3;3465350835323 -50 44940301;-3865325988673 -52 44940299;-63405343172717 -52 44940297;7570\
    851816993 -51 44940296;11912853712163 -51 44940294;4331951308487 -51 44940293;15570867454\
    3 -45 44940291;-2910437181751 -52 44940290;1708748709837 -49 44940289;22610387802117 -52 4\
    4940288;1383117711593 -51 44938735;22958813819 -51 44938671;-29008545301 -45 44938607;-421\
    369378341 -51 44938605;-754604523699 -47 44938603;54493241602921 -52 44938543;130307281160\
    59 -52 44938541;-24744614691347 -51 44938539;5705918096709 -49 44938537;92996319920269 -5\
    2 44938511;-17789084600507 -50 44938509;11906188412063 -51 44938507;-1991848995495 -49 449\
    38505;26032740024043 -52 44938504;128002858581787 -52 44938447;4958077940359 -49 44938445;\
    -12225627901931 -50 44938443;32978332916973 -52 44938441;-20762810342645 -51 44938440;-450\
    7362666875 -50 44938438;1904837239423 -52 44938415;-11751659420529 -52 44938413;1536852406\
    7061 -51 44938411;16197002195107 -52 44938409;-48926125121041 -52 44938408;40946379522077 \
    -52 44938406;21562551079239 -51 44938405;21206535142515 -52 44938351;8226153325669 -52 449\
    38349;-2964311125845 -49 44938347;25618832192413 -51 44938345;8363210164325 -51 44938344;9\
    450204949679 -52 44938342;4771950660595 -51 44938341;24275474467681 -52 44938339;-23059267\
    34151 -48 44938319;43181495711977 -52 44938317;-398272210525 -46 44938315;-16768248981763 \
    -52 44938313;-82258644015621 -52 44938312;9045601830989 -52 44938310;3007981765583 -51 449\
    38309;865327368427 -51 44938307;23126026793713 -51 44938306;-28450630685691 -51 44938255;-\
    55105395564235 -52 44938253;23289612230913 -51 44938251;-40287211800657 -52 44938249;-1144\
    83950554525 -52 44938248;1625677725037 -48 44938246;20845496368113 -51 44938245;9806247446\
    81 -50 44938243;-7115432965669 -52 44938242;16007134745577 -52 44938240;-6842679385585 -4\
    9 44937711;-7670446442609 -50 44937519;13186565812923 -49 44937487;-4421030087485 -50 4493\
    7485;19233858705857 -51 44937483;792812953691 -48 44937481;4959461484575 -51 44937480;7120\
    591790293 -50 44937423;6421842453007 -51 44937417;9573077094155 -51 44937416;-111960773763\
    65 -51 44937391;22535869125661 -51 44937385;-7592307910249 -50 44937384;-3702373491643 -5\
    0 44937382;18688265722177 -51 44937381;13297259763661 -51 44937295;-12220234887447 -51 449\
    37293;-2543259679433 -49 44937291;-4343840622473 -50 44937289;51545226434323 -51 44937288;\
    -4829795855471 -49 44937286;-24499346797255 -51 44937285;14189935008825 -49 44937283;-9153\
    781442119 -50 44937282;4116878919851 -52 44932591;-3758248824845 -50 44932527;391167975969\
    1 -50 44932525;-97048504766963 -52 44932463;-58173168119491 -52 44932461;31553803191791 -5\
    2 44932459;13741690396207 -49 44932399;67603945601361 -52 44932397;-4627214386005 -52 4493\
    2395;-22996155986647 -50 44932367;-68653346603753 -52 44932365;3743230378311 -52 44932363;\
    -36504754348191 -52 44932361;-8294046332609 -51 44932360;-299901656621 -45 44932303;-20739\
    209098755 -51 44932301;11353514709033 -52 44932299;26002710424447 -51 44932297;22210352586\
    1 -51 44932296;7778702529655 -52 44932294;78328114702651 -51 44932271;-345454546113145 -5\
    1 44932269;-5715449239535 -47 44932267;-67393134028897 -51 44932265;-74979957947289 -51 44\
    932264;-59827830922371 -51 44932262;-73694406659831 -51 44932261;278078321521361 -52 44932\
    175;-48302351173379 -51 44932173;-45400929573693 -51 44932171;-24162380594823 -52 44932169\
    \x3b-35153005579531 -52 44932168;-162365254689 -46 44932166;276546561569137 -52 44932165;4\
    689513107651 -52 44932162;119073652146435 -51 44932143;-54437719628423 -52 44932141;-22629\
    815688981 -51 44932139;-1184004364177 -52 44932137;19803197903309 -51 44932136;-2063974417\
    5149 -51 44932134;-26023504586331 -52 44932133;53519229162687 -51 44932130;-1534808240036\
    5 -50 44932129;85563141404459 -52 44932111;-1097624262179 -47 44932109;4925642205043 -52 4\
    4932107;-23808108979005 -51 44932105;15843575738455 -52 44932104;-35920830577363 -52 44932\
    102;75902506850583 -52 44932101;36947344529351 -51 44932098;67069730742065 -52 44932097;87\
    83259990865 -50 44932096;-30133222611283 -52 44931567;-255834944499831 -52 44931503;-21070\
    297997945 -50 44931501;150128353220949 -52 44931439;-61203993207537 -51 44931437;-90463712\
    51269 -49 44931435;47838540190983 -52 44931375;88036202010285 -52 44931373;46935163883867 \
    -52 44931371;1565197217689 -51 44931369;22141827218149 -52 44931343;124127623330857 -52 44\
    931341;-199678326589 -51 44931339;-39290237317431 -52 44931337;-6212564260725 -52 44931336\
    \x3b-53690832712651 -52 44931279;31063457049759 -49 44931277;-32839743712337 -52 44931275;\
    1150131066819 -50 44931273;-12078000009023 -50 44931272;22773624069523 -51 44931270;-39028\
    788267175 -51 44931247;7742613033275 -50 44931245;160272229224663 -52 44931243;-9453913019\
    627 -51 44931241;105950555865665 -51 44931240;95590332451951 -51 44931238;-20800676276205\
    9 -52 44931237;106240347577229 -52 44931151;-45753507319679 -52 44931149;59631617832227 -5\
    2 44931147;5597029568191 -51 44931145;-29777286716983 -51 44931144;6310951120633 -51 44931\
    142;-76923004564361 -51 44931141;-7827881955871 -51 44931138;170555810337309 -52 44931119;\
    128466194049793 -52 44931117;2122055458025 -52 44931115;870317471203 -47 44931113;29352041\
    754687 -52 44931112;20284309057973 -50 44931110;125721317995227 -51 44931109;-7497305437 -\
    50 44931106;27805556550039 -52 44931105;-164238672520667 -52 44875055;-27063599132657 -51 \
    44875053;-32367131884953 -51 44875049;81980915096193 -52 44875023;-6892875877501 -52 44875\
    021;21757948260193 -51 44875017;-19370094871867 -52 44875016;-31662237171065 -52 44874927;\
    -98160726268391 -51 44874921;-40579467922407 -52 44874920;7912516054625 -50 44874917;61716\
    839541433 -52 44874831;16546671935091 -52 44874829;11627513406515 -51 44874827;-9527096264\
    955 -51 44874825;55087025280083 -52 44874824;-8085346445781 -51 44874821;-37733958396321 -\
    52 44874819;-5714878193627 -50 44874818;-34592698233769 -50 44874767;-17176768954045 -50 4\
    4874765;-37040983575459 -52 44874763;-8963971550541 -49 44874761;2418803861831 -51 4487476\
    0;51735261631749 -52 44874757;-325020957825 -48 44874755;-6397683389275 -52 44874754;70947\
    31216681 -52 44874753;1337144085397 -52 44874752;-6843994053035 -49 44873005;2914059810729\
    5 -51 44873001;-37852671722665 -51 44872975;-16002974513971 -51 44872973;8498033525049 -5\
    1 44872971;-11998060579639 -51 44872969;4369228434315 -50 44872968;-952511458949 -51 44872\
    877;-12712617786927 -50 44872873;-14401651713831 -50 44872872;-8285532641539 -50 44872869;\
    -36702340901455 -52 44872813;4953559511039 -52 44872809;-96958928172591 -52 44872808;-3073\
    0116192241 -52 44872805;-4887129603565 -52 44872803;-32894139128999 -52 44872719;642683411\
    0647 -52 44872717;30841842217797 -52 44872715;-54159670313601 -52 44872713;595934466829 -4\
    9 44872712;4298849433603 -52 44872709;312544194569 -50 44872707;2897016606069 -50 44872706\
    \x3b8562887686363 -52 44872704;-802332462830371 -52 44866991;29770627999171 -51 44866989;2\
    56271675032099 -51 44866925;4839830886849 -50 44866923;-72284837754223 -50 44866831;-97351\
    097733585 -51 44866829;159475656878121 -52 44866827;-384977670670185 -52 44866733;71246627\
    953689 -52 44866731;-503607827712135 -52 44866728;44941063116923 -51 44866725;-44505788201\
    5197 -52 44866607;-1000939089823 -52 44866605;-65880659852211 -52 44866603;-8682928189981 \
    -49 44866601;347259846663 -46 44866600;5943432365651 -47 44866597;-20530307622037 -52 4486\
    6594;11539347910075 -52 44866593;28504001345873 -50 44866573;-27030892982443 -52 44866571;\
    155923896714931 -52 44866565;-733475781383 -47 44866561;-60043013605271 -52 44865967;-3081\
    136162343 -51 44865965;-82149960405529 -51 44865901;-8481749060275 -52 44865899;1200654055\
    68079 -52 44865807;-32877370421915 -51 44865805;12319015201661 -50 44865803;-2261109454929\
    3 -49 44865709;101928100996343 -52 44865707;7219228897871 -52 44865704;-2158407967559 -52 \
    44865701;-147552195837353 -52 44865583;-21658263117485 -52 44865581;-914555398905 -48 4486\
    5579;-25650281807189 -50 44865577;-55326260463727 -51 44865576;-136590414969247 -52 448655\
    73;-2435151198031 -51 44865570;-321331250563 -48 44865569;-15343016590089 -52 43507119;100\
    62133205963 -52 43506863;26856617284667 -52 43506861;1813523849079 -49 43506858;1533573384\
    1173 -52 43506853;-20158534284255 -52 43506831;1349748213533 -48 43506829;6918040328101 -5\
    2 43506826;-10853233885299 -52 43506824;3854567088537 -51 43506821;913445926787 -52 435068\
    20;247107952387 -50 43506765;2495853357395 -52 43506762;-9141306140813 -52 43506760;128294\
    35811095 -51 43506758;18269571662879 -52 43506757;8000211453929 -52 43506756;477972380859\
    7 -51 43506735;4243437765211 -52 43506730;1760289763975 -49 43506728;-79097102991 -50 4350\
    6727;-2060406436585 -51 43506725;957231316893 -50 43506724;3278095842705 -49 43506722;1201\
    8588872527 -51 43506701;140473491343 -46 43506693;-14110041006367 -52 43506692;13121656534\
    129 -52 43506690;3976173927157 -52 43506689;3011159226025 -52 43506688;198830567175 -50 43\
    441583;-5223193000447 -52 43441487;-1307453568849 -50 43441485;1324962292985 -50 43441482;\
    -393359919523 -51 43441423;-11026804933399 -52 43441421;4409650377507 -50 43441418;-180233\
    62580815 -52 43441416;-5340185062099 -52 43441389;-22435909911335 -52 43441386;54509414645\
    47 -51 43441384;6857966763419 -51 43441327;15510535162235 -52 43441325;-3114603918107 -51 \
    43441322;4837710362205 -51 43441320;16188499977587 -51 43441319;-169842911613 -48 43441317\
    \x3b-5462785062129 -52 43441229;1192170031845 -49 43441226;2677263075521 -51 43441224;1512\
    866622127 -50 43441221;-14638540096931 -52 43441199;13149820487559 -52 43441197;1414311534\
    6705 -51 43441194;-12576158699305 -52 43441192;-3258259799309 -52 43441191;429801789665 -5\
    1 43441189;12068612358151 -52 43441188;14712010340705 -52 43441186;5847351761051 -52 43441\
    185;-879946927045 -52 43441167;5794164468331 -52 43441165;-446501348073 -50 43441162;26981\
    40003585 -50 43441160;4824584545563 -51 43441159;17914285508647 -52 43441157;1379212804513\
    5 -52 43441154;-26354339180225 -52 43441153;10284139576295 -51 43441152;-7275528810179 -5\
    1 43437487;2635891903895 -51 43437231;-2712537851305 -49 43437229;-17838359066495 -52 4343\
    7226"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 1839).take 333) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows).drop 303).take
        333 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 303 333 (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 7711).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows).drop 31).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 31 512 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 845
    (certificateNumeral% "134352246891190909411707505522795767852490062977122376029449643205432\
    6127140107548712954372586511328553640158799285809413297399208205914261511119001072626420\
    1703792211640385051665962185293810992481817807020569488406509102006354779677962151514979\
    20527862101097929386")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 1839).take 333)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 7711).take 512) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice016
end
end

/- ENReplay.Coefficients.Block328Merge06Part0000Slice017 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4007504591617 -50 43437221;-31642067\
    900643 -52 43437103;-4991895823993 -50 43437101;32491708735313 -52 43437098;-768734862179\
    9 -50 43437095;-13519094648203 -51 43437093;-16251178082913 -52 43437092;324033441231 -49 \
    43437089;3639275515397 -49 43437069;1696620296351 -49 43437061;7368644070827 -50 43437057;\
    -2853974424841 -52 43437056;12002620978525 -52 43252143;10574412950315 -52 43252141;237033\
    33865311 -52 43252045;7779594057025 -50 43251919;947146996103 -51 43251917;-5837907867519 \
    -51 43251914;-3661351814605 -49 43251911;640244923825 -49 43251910;14808580451725 -52 4325\
    1885;29140052986377 -52 43251878;-36753614340837 -52 43251823;-12135404462551 -50 43251821\
    \x3b13912953644669 -51 43251818;-1734173708119 -50 43251815;4568242583045 -52 43251814;-39\
    45851629891 -50 43251813;-3817189704475 -50 43251812;-7187833640209 -52 43251811;234604338\
    22709 -52 43251759;22106186471127 -52 43251757;-7981454973619 -52 43251754;-1036741086145 \
    -51 43251751;-4545444147949 -51 43251750;5376757063629 -50 43251749;-7972902864887 -52 432\
    51748;-20186099058553 -52 43251747;2266504918025 -52 43251746;-14798435738523 -52 43251745\
    \x3b-2862793613453 -48 43249071;-7183832269371 -52 43248975;14024450344143 -51 43248973;33\
    44116596203 -49 43248970;8103495975849 -51 43248879;-8746249973573 -49 43248877;4088932114\
    429 -52 43248874;-23469856661997 -52 43248871;10781411454091 -51 43248847;7083288273475 -5\
    1 43248842;-1230313428063 -52 43248839;-21726252716067 -52 43248815;7287616892689 -51 4324\
    8813;-2317041374343 -52 43248810;-58309524184527 -52 43248807;2068133883629 -50 43248806;-\
    3654760344169 -51 43248805;1131582578651 -51 43248783;30713413997269 -52 43248781;-2782512\
    16209 -48 43248778;-6783326518437 -51 43248775;2305938680183 -52 43248774;53925859484767 -\
    52 43248773;38185449041683 -52 43248772;-3565156733213 -52 43248749;-2979255390539 -50 432\
    48746;17821947043911 -52 43248743;1429728453487 -52 43248742;14919342848827 -52 43248741;-\
    14349051222713 -52 43248740;-18091588256865 -52 43248687;-19003322180237 -52 43248682;-452\
    1704312137 -52 43248679;-3186137591599 -51 43248677;-5789859224825 -51 43248676;1961415136\
    255 -51 43248675;4603223200883 -51 43248655;-8152558130103 -51 43248653;210751203329 -48 4\
    3248650;-28907799694695 -52 43248647;192833063101 -52 43248646;14540193064837 -52 43248645\
    \x3b-8744279116349 -50 43248644;-2491171074873 -51 43248643;5404889442457 -50 43248641;107\
    38421082919 -52 43248640;-7760048902419 -51 43248047;4775932448535 -52 43248045;-329275286\
    41989 -51 43247951;8804447888315 -52 43247949;4643340553967 -51 43247853;-54112181501309 -\
    52 43247850;-93781871447897 -52 43247823;-2154170905781 -50 43247821;531640401983 -45 4324\
    7818;-44671200472019 -52 43247815;15977971425603 -51 43247814;14604013409593 -51 43247791;\
    1958363496381 -50 43247789;19094092356197 -52 43247783;-3721517929369 -50 43247782;5572166\
    934051 -52 43247759;-5396979898085 -50 43247757;2132002065521 -50 43247754;-1859984864859\
    5 -52 43247751;28225873504693 -52 43247750;-8548014023023 -52 43247749;85032442935 -47 432\
    47748;10040566532773 -52 43247727;-13905053568817 -52 43247725;-45588955480681 -52 4324772\
    2;-41185184143579 -52 43247719;-26732407753401 -50 43247718;19060175966069 -52 43247717;51\
    57167694399 -51 43247716;4875748615201 -51 43247715;8805881566847 -52 43247663;-1579889865\
    1217 -52 43247661;2004885764817 -51 43247658;685435633367 -49 43247655;-10077481566185 -5\
    2 43247654;-3029977353089 -52 43247653;33610368220345 -52 43247652;-10397461269713 -52 432\
    47651;7692868542851 -52 43247649;5191004798189 -49 43247023;-22261141950121 -50 43246765;-\
    7892886677585 -52 43246762;30023022344027 -52 43246757;33282681626027 -51 43246703;-733933\
    01802881 -52 43246701;-97171220539723 -52 43246698;2638271025457 -50 43246695;135837503559\
    55 -50 43246694;32577303065215 -51 43246693;9891721210657 -52 43246692;-1369568511943 -49 \
    43246691;21343066862623 -52 43246605;-218084745965 -48 43246597;17003221848151 -51 4324659\
    5;23373257090811 -52 43246592;24570765137583 -52 43236783;-13980830773127 -52 43236781;361\
    19848936733 -52 43236687;5714187372567 -50 43236685;39763520302243 -52 43236589;1782161781\
    109 -45 43236586;5785623805697 -51 43236559;-2664489642393 -51 43236557;70407371219985 -5\
    2 43236554;114680250975 -49 43236551;5816654147787 -52 43236550;12283460621061 -52 4323652\
    7;-16639761660583 -52 43236525;3287203459193 -49 43236519;-11354699992915 -51 43236518;-86\
    23338887337 -51 43236463;113092489992911 -52 43236461;13425388455871 -52 43236458;-1915202\
    0595337 -52 43236455;-25890021389679 -52 43236454;-6419304063867 -50 43236453;279372335574\
    45 -52 43236451;16004484596583 -52 43236429;-47620598760571 -52 43236426;6421642978143 -5\
    0 43236422;-229138047699 -50 43236421;1070947362111 -52 43236419;-789992832511 -50 4323639\
    9;-31509504891215 -52 43236397;-40237152386697 -52 43236394;18225515845123 -52 43236391;65\
    16715009197 -51 43236390;17247172877683 -52 43236389;18456373257631 -52 43236387;-15298043\
    357925 -51 43236386;-39026845509393 -52 43236385;842270396183 -47 43236367;-1844575248768\
    5 -51 43236365;171106739915 -51 43236362;85226151934301 -52 43236359;27691487930689 -52 43\
    236358;2886725287993 -52 43236357;27329368767295 -52 43236355;-40687845610895 -52 43236354\
    \x3b-22040226096311 -52 43236353;18674953560339 -52 43236352;-5137155031427 -52 43234735;1\
    1657253832671 -51 43234639;2607101538619 -49 43234637;-1942883176443 -51 43234634;60769728\
    01527 -50 43234541;-10581705170979 -52 43234538;330456111401 -48 43234511;-2751185818895 -\
    50 43234509;-23995439046027 -52 43234506;-5011522328997 -51 43234503;1953226392405 -51 432\
    34502;-15965849015523 -52 43234479;-5950697601481 -52 43234477;4786887240211 -51 43234474;\
    -469450150831 -48 43234471;15683395448179 -51 43234470;1065634122109 -51 43234469;28891498\
    75377 -51 43234415;1113604104939 -52 43234413;-1111365424687 -52 43234410;5766461206133 -5\
    2 43234407;-5712976935323 -50 43234406;3027323784981 -51 43234405;8866470390809 -52 432344\
    03;9932443603425 -52 43234381;-3383056656701 -52 43234378;-3934450894081 -52 43234374;-251\
    6956687037 -51 43234373;5805960485803 -52 43234371;9758991107807 -52 43234319;337883067138\
    83 -52 43234317;988894284711 -51 43234314;-1948926220319 -52 43234311;-14335198584161 -52 \
    43234310;511893545231 -49 43234309;-8952934894467 -51 43234307;27726643101 -50 43234306;-1\
    3432928335459 -52 43234304;68423418081989 -52 43232687;16288273655959 -50 43232685;1385062\
    79836259 -52 43232431;92508697190385 -52 43232429;-18884452034355 -52 43232367;34291810691\
    079 -52 43232365;-33254780039389 -52 43232362;-91905495295241 -52 43232359;17458775327819\
    1 -52 43232357;6248900972831 -51 43232355;11240741572179 -52 43232303;-3600152852185 -50 4\
    3232301;-71343697810775 -52 43232298;7696926973499 -51 43232295;-987089491955 -51 43232294\
    \x3b26111742104697 -50 43232293;21130258512771 -51 43232291;77611476344771 -52 43232289;80\
    39113551787 -51 43232271;-22853143797833 -50 43232269;-5456431896155 -48 43232261;38878096\
    527951 -52 43232259;2381538681617 -51 43232257;-42073066919313 -52 43232256;-577299579130\
    1 -51 43120047;-32747660029801 -52 43119951;-64087051675133 -52 43119949;-430897442779 -5\
    2 43119946;-36350655292571 -52 43119823;-16550166616785 -52 43119821;-21391022327263 -50 4\
    3119818;-1269689659247 -49 43119814;-2325856775039 -52 43119791;-100387293811 -48 43119789\
    \x3b9456397159125 -52 43119786;-7324321537975 -52 43119782;2090362542367 -51 43119781;-497\
    2292716165 -51 43119759;-3380135914059 -52 43119754;-361891955969 -52 43119750;12950806037\
    687 -52 43119749;9037013691921 -50 43119695;-393539225699 -49 43119693;89501700890467 -52 \
    43119690;-2842112152063 -52 43119686;-2764726239979 -50 43119685;-2729913502659 -50 431196\
    84;3763384247495 -50 43119683;2749026089179 -49 43119682;4746818994457 -52 43119631;120170\
    59669707 -51 43119629;11105279605699 -52 43119626;19543067566339 -51 43119622;-43926338589\
    45 -51 43119621;796328100555 -52 43119620;-3543621929355 -49 43119618;-2592697081267 -50 4\
    3119616;19855456745691 -52 43111855;-4134320383817 -49 43111759;2089494803023 -49 43111757\
    \x3b-8098523426121 -52 43111754;8708050169121 -52 43111631;-9089520657957 -52 43111629;510\
    12106319327 -52 43111626;35516054799499 -52 43111622;975785721145 -50 43111599;44662668114\
    973 -52 43111597;5413695029127 -51 43111594;-2714919415539 -51 43111590;-4458889113191 -5\
    0 43111589;-121951193013 -50 43111567;-1272249171909 -48 43111562;-1787770179407 -52 43111\
    558;-5717736719489 -51 43111557;-4802806846909 -52 43111503;38522717011049 -52 43111501;82\
    312023404699 -52 43111498;36900137420935 -52 43111494;1033933189737 -52 43111493;-85368854\
    84813 -52 43111492;9542586919575 -52 43111490;20908024848573 -52 43111439;9003156773117 -5\
    2 43111437;15745242130051 -52 43111434;-22872125871 -45 43111430;-2499544373755 -52 431114\
    29;4144847325179 -50 43111428;-9962370106579 -50 43111426;-2178233075815 -51 43111424;-177\
    828690703 -51 42974639;152316363699 -47 42974511;-207804124285 -48 42974509;-2526780836917\
    5 -52 42974505;25160535218601 -52 42974447;-13635838101347 -51 42974445;-20121375763759 -5\
    1 42974441;2574580111943 -50 42974440;-3648481309175 -50 42974439;-1071895226303 -51 42974\
    415;-24123182702423 -51 42974409;-1472615332523 -52 42974407;242417102531 -47 42974383;-40\
    01783013237 -51 42974381;19772316167339 -51 42974377;-339422683707 -47 42974375;4245200234\
    607 -49 42974374;-9558986748455 -52 42974373;-9429246570853 -52 42974287;-38232102486451 -\
    52 42974285;9290741852157 -51 42974281;10300608586989 -51 42974280;-22969175829305 -52 429\
    74279;-42584279938521 -52 42974278;34439818078575 -52 42974277;-38615307340571 -52 4297427\
    5;-6997091725189 -51 42974274;-4328841803059 -51 42974255;-833684496153 -49 42974249;-1124\
    2811635271 -51 42974247;-9240112750871 -51 42974245;-6204945500971 -50 42974242;-590343544\
    31203 -52 42974223;-8804563825113 -52 42974221;650493920067 -51 42974217;6486685995921 -5\
    0 42974215;6370393564501 -52 42974214;-1139079470353 -51 42974213;-602388641161 -52 429742\
    10;1259778804281 -50 42974209;10621170464615 -51 42974208;-5982991790207 -52 42972591;3325\
    486155151 -52 42972399;-136090631783 -45 42972397;-1344032729191 -48 42972392;-15929671634\
    835 -52 42972391;9099519431161 -52 42972367;-40472880145689 -52 42972365;-11486480601953 -\
    50 42972361;2010644765711 -48 42972359;10767277172293 -52 42972358;-870258265409 -52 42972\
    335;17693367208941 -51 42972333;2700713657929 -50 42972327;27315494496845 -52 42972326;242\
    17408851381 -51 42972325;-1323810217219 -50 42972239;-5512714737671 -52 42972237;-73866837\
    78717 -50 42972232;24102190903243 -52 42972231;-33432351289997 -51 42972230;-176369648733\
    3 -51 42972229;4569517952431 -52 42972227;-5819138357431 -51 42972226;581251860835 -50 429\
    72175;-1254316139825 -50 42972173;15822467348573 -52 42972167;-6072432935115 -51 42972166;\
    -35876012258843 -52 42972165;-30591503259481 -52 42972162;14682507268851 -51 42972160;2774\
    9424560661 -51 42966447;-9392365907189 -52 42966287;679896074053 -49 42966285;-10775764935\
    245 -52 42966281;25696982379679 -52 42966280;-939869097457 -51 42966223;-36173221717901 -5\
    2 42966221;-1241206570239 -50 42966217;-9604829535241 -51 42966216;13567168644697 -51 4296\
    6215;12653892960425 -52 42966214;22740399941221 -52 42966189;-8749441613729 -51 42966184;6\
    410953681341 -52 42966182;43875979214483 -52 42966181;20872382048259 -50 42966063;11802856\
    998495 -52 42966061;3449965427579 -50 42966057;26369981021769 -51 42966056;11008088519817 \
    -52 42966055;23929754515499 -52 42966054;7611822868909 -52 42966053;154386133741 -50 42966\
    050;-614670007105 -52 42966049;64316635340791 -52 42966029;4956524020575 -51 42966024;1540\
    1704974813 -51 42966022;-13195688370597 -52 42966021;7281832260057 -50 42966017;1699053617\
    39 -44 42966016;-9429742507731 -51 42965423;10152928231069 -52 42965421;-5409347718831 -5\
    0 42965263;18450724348655 -52 42965261;-3627514151989 -50 42965257;11428802688789 -52 4296\
    5256;3743369940693 -52 42965199;-10816420630947 -52 42965197;-4297752030925 -50 42965193;-\
    14808262885915 -51 42965192;903789276967 -51 42965191;2328454485163 -52 42965190;-27870939\
    71617 -51 42965165;24781117860065 -52 42965160;-13466851749195 -51 42965158;1793667094333\
    5 -52 42965039;-16828138139251 -52 42965037;-512910011249 -51 42965033;-9725410307967 -50 \
    42965032;-9785260284703 -52 42965031;2102051650227 -49 42965030;-5979158759233 -50 4296502\
    9;8355161490635 -52 42965026;518505381681 -48 42965025;-11721802980979 -50 42962351;275052\
    3327565 -51 42962223;14570544111871 -51 42962159;-31007781453661 -52 42962157;110625984153\
    21 -51 42962153;-16160377206003 -51 42962152;214294433975 -46 42962151;7540429929531 -52 4\
    2962127;3166663111499 -48 42962125;8872929528695 -50 42962121;-9799938504013 -52 42962119;\
    27057993912639 -52 42962118;760799012115 -52 42962095;-41432866448805 -51 42962093;-645249\
    93903169 -52 42962089;-119862268708809 -52 42962087;-1454867623235 -51 42962086;-661842295\
    90107 -52 42962085;8757015810875 -52 42961967;-46362864502861 -52 42961965;27090346230283 \
    -52 42961961;7664860532619 -49 42961959;-1141594733637 -49 42961958;-1426920415681 -52 429\
    61957;5348118017923 -50 42961953;342669722675 -49 42961935;24096225030165 -52 42961933;-58\
    65681597369 -51 42961929;-5452985075211 -51 42961927;5074932437983 -50 42961926;2576381194\
    6247 -52 42961925;-4009408422229 -49 42961921;2752108308867 -52 42961920;6029422488827 -5\
    1 42961327;7631881379061 -50 42961325;-9727016634083 -52 42961199;-11768069079271 -51 4296\
    1197;3979833652355 -51 42961193;2947135061235 -52 42961135;9664722224369 -50 42961133;-357\
    12062724943 -52 42961129;8034102590321 -50 42961128;326093681815 -50 42961127;239998392785\
    53 -52 42961103;-2802316325949 -52 42961101;-18311792014095 -52 42961097;-22452555512303 -\
    52 42961095;3404568582991 -52 42961094;12091069054959 -51 42961071;-10813595107563 -52 429\
    61069;-9623028490317 -51 42961065;10062016024061 -52 42961063;9454277648181 -51 42961062;-\
    14060836936257 -52 42960943;29784650660039 -52 42960941;23796187311295 -52 42960937;297076\
    7373781 -49 42960935;-3851557666009 -52 42960934;4455282894889 -51 42960933;-329379618552\
    5 -50 42960929;11160168097275 -50 40885647;1050453733503 -49 40885548;119605133633 -44 408\
    85545;2809813059101 -50 40885516;2833124504953 -51 40885513;32170684604787 -52 40885512;-1\
    73958853745 -51 40885455;3380552810077 -51 40885449;-289018725553 -48 40885448;60198789596\
    19 -50 40885447;-6200803416999 -51 40885420;-2626927707365 -51 40885417;3035493766041 -51 \
    40885416"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 2172).take 190) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows.drop 124).take 190
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 124 190 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 8223).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows).drop 31).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 31 512
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 702
    (certificateNumeral% "991344605651855375191990719755374185149341357892590854656419629191347\
    1212062893058170077955337970688565163491533413419790612253345356189829678196466697151677\
    1136345334416463681891376889866721397985887727186080414823662460768294897517321605072486\
    932677982124060996448144801990454891861")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 2172).take 190)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 8223).take 512) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-15550406147713 -51 40885414;13866025\
    642333 -51 40885413;3584930203373 -50 40885388;-4716976416549 -49 40885385;-1100638537596\
    5 -51 40885384;71630949119 -47 40885382;1900094519585 -51 40885381;23778658585049 -51 4088\
    5380;591516868205 -47 40885295;-1668795596051 -50 40885289;1055205187665 -50 40885288;1170\
    610212193 -50 40885287;-776699405285 -48 40885285;9006964866139 -51 40885284;1774258813233\
    5 -51 40885282;2374285581947 -51 40885260;-5454395072629 -50 40885257;-3505635296961 -51 4\
    0885256;1551682806583 -51 40885254;-43825679573 -47 40885253;5425904681643 -51 40885252;12\
    011873848627 -51 40885249;63713312797687 -52 40885248;2269038101745 -50 40881519;144173686\
    67505 -51 40881455;8082429208085 -51 40881451;-6228736733521 -50 40881449;-513996240075 -4\
    7 40881391;16896743362037 -51 40881388;442256236253 -51 40881387;-2137250466377 -49 408813\
    85;-833458690363 -50 40881384;4033406138755 -51 40881383;13131880649175 -51 40881359;-3657\
    38648643 -48 40881353;8772373187641 -51 40881351;-10785901900089 -51 40881327;23083127387 \
    -49 40881323;13285225406875 -51 40881321;-2962170111955 -50 40881319;6897851232595 -51 408\
    81318;-12400246152455 -51 40881317;5041319377 -44 40881295;-1713879513 -46 40881291;122200\
    93869505 -51 40881289;10487186027975 -50 40881287;-634507031795 -49 40881286;-80690154308\
    1 -47 40881285;1182991856923 -50 40881284;-1108161905019 -51 40881199;-419594478521 -49 40\
    881193;134279436617 -44 40881191;2938317405227 -50 40881189;-1714897332501 -50 40881188;18\
    75883747331 -51 40881167;2857710564311 -50 40881163;205828680013 -50 40881161;-64416618500\
    05 -50 40881159;2109973965215 -50 40881158;-519579618147 -47 40881157;-11405353254577 -51 \
    40881156;1487597832781 -49 40881153;3341578777737 -50 40881152;19678561202489 -51 40879468\
    \x3b-7530148313061 -51 40879403;17220749766217 -51 40879401;137466311225 -48 40879311;-842\
    781513561 -48 40879307;10218625625215 -51 40879305;6340488685935 -49 40879303;237013579436\
    43 -52 40879302;-153321584313 -50 40879275;4502266975519 -51 40879273;4880914200043 -49 40\
    879270;44892532667037 -52 40879269;5281035498837 -50 40879243;-54174378033 -49 40879241;81\
    41661826167 -51 40879238;56282907837 -49 40879237;26041378196489 -52 40879236;160897186054\
    9 -51 40879115;-1903323042331 -51 40879113;-16120250644135 -51 40879110;-3153120765419 -4\
    9 40879109;-13006901722139 -51 40879108;19375251173743 -51 40879104;14035408521859 -51 408\
    77420;-4332933926473 -49 40877227;-1910538924123 -47 40877225;118173377462153 -52 40877221\
    \x3b3860454840693 -50 40877103;219248445397 -50 40877099;9511383096553 -49 40877097;-36425\
    114573 -47 40877095;-148185544741 -47 40877094;-41825428832343 -51 40877093;3458989168074\
    1 -51 40877090;61955055682439 -52 40877089;999052430093 -49 40877067;-13116799935019 -51 4\
    0877061;22674583672259 -51 40877057;22283241697143 -52 40877056;-5394910529759 -51 4063067\
    1;1502204375739 -51 40630668;-369615343485 -47 40630636;-25454971314527 -51 40630572;75264\
    8459757 -51 40630571;5296122279481 -50 40630479;-716159369325 -47 40630476;-2129631021581\
    5 -52 40630475;2646883334987 -52 40630473;24882419877621 -52 40630471;21188745318917 -52 4\
    0630470;52203264044669 -52 40630444;3751210875023 -51 40630443;-1719218241117 -50 40630441\
    \x3b-5614715125793 -48 40630438;629871259777 -49 40630437;-190758473117 -45 40630412;-8856\
    738886433 -52 40630411;-11210384732031 -51 40630406;2643782777049 -49 40630405;24604964054\
    141 -52 40630380;4338635588663 -51 40630379;-4942078265109 -49 40630377;-63154054481715 -5\
    2 40630374;4625492901775 -51 40630373;139529841467 -46 40630372;-2660413499477 -51 4063037\
    1;-160737129413 -50 40630319;6384762286221 -50 40630316;-1570731114679 -52 40630315;229183\
    6608823 -47 40630313;-4220831353157 -50 40630311;5015105428423 -52 40630310;1500443693471 \
    -48 40630309;-3296331394701 -48 40630308;-22155912182367 -51 40630307;-11776810338103 -50 \
    40630306;-7792146789383 -50 40630305;-7284139091725 -51 40627567;3621070394947 -48 4062750\
    3;5152863255611 -51 40627499;9531617875399 -50 40627497;1829778213517 -51 40627439;-100116\
    08021757 -49 40627435;23794198992187 -51 40627433;6859198053259 -50 40627431;660306756445\
    9 -51 40627407;5220437266379 -51 40627401;6493343159975 -51 40627399;-2533561585573 -50 40\
    627375;-8068569616929 -51 40627371;-2506829522855 -50 40627369;-26565926760537 -51 4062736\
    7;-12873728393093 -51 40627366;17914780176649 -50 40627365;-18624449094281 -51 40627343;-1\
    102614805249 -49 40627339;-2983300801047 -49 40627337;-11112714163553 -49 40627335;-344929\
    564483 -49 40627334;3777907252801 -49 40627333;16646100894107 -51 40627332;1492396684137 -\
    47 40627307;1887593166089 -49 40627305;-4321341184303 -51 40627303;3952099852313 -49 40627\
    302;-8374478958939 -50 40627301;2447260770107 -50 40627300;424053660299 -49 40627247;21934\
    80895005 -51 40627241;-9297039235683 -51 40627239;-4268009023141 -51 40627237;-6378895170\
    9 -51 40627236;1336307879989 -48 40627235;-7132423972747 -51 40627215;9083006917021 -51 40\
    627211;-15927904080641 -50 40627209;-15623881484283 -50 40627207;709628364459 -51 40627206\
    \x3b-3280039832229 -51 40627205;13538493640155 -51 40627204;-1797873086487 -50 40627203;41\
    62818855285 -50 40627201;4930251932279 -49 40627200;321796004579 -47 40626575;-21252533352\
    05 -49 40626572;-13240462596709 -51 40626540;-40862419858033 -50 40626479;-8171263076215 -\
    49 40626476;8951039886165 -51 40626475;-17577350047585 -51 40626412;-504106466331 -50 4062\
    6409;-124789972766595 -51 40626383;-16285733131877 -50 40626380;24289254312401 -51 4062637\
    9;-7630944948933 -51 40626377;-18108272352191 -50 40626375;-2214982195085 -50 40626374;306\
    11751111283 -51 40626351;-11756468146711 -51 40626348;8560578090047 -50 40626347;124586568\
    81885 -51 40626345;16234297073201 -50 40626343;11718428020385 -50 40626342;-5205983174947 \
    -49 40626341;18581410678707 -50 40626319;4531274933133 -51 40626316;-21242937642257 -51 40\
    626315;5063176026755 -50 40626311;-5360206275591 -51 40626310;-463206524933 -47 40626309;1\
    558926009475 -51 40626287;17838436269353 -51 40626284;5169580005211 -49 40626283;-29510720\
    83297 -48 40626281;911221532733 -48 40626279;-24584689919083 -51 40626278;7465335562107 -5\
    1 40626277;1786006350773 -50 40626276;-467221689589 -46 40626275;-4615924737407 -51 406262\
    23;-8981359356419 -50 40626220;444888382931 -47 40626219;15770977472309 -50 40626217;78108\
    8234379 -47 40626215;-463976531163 -51 40626214;-24379690088815 -51 40626213;853473892519\
    7 -50 40626212;4026579358549 -50 40626211;-206932972645 -50 40626209;18162376944521 -51 40\
    625516;-5430071651035 -51 40625452;2664996704271 -49 40625451;-7067027428301 -50 40625449;\
    918055612809 -51 40625359;24618335115215 -51 40625356;1223844167361 -50 40625355;-13257882\
    244537 -51 40625353;-4951931090445 -49 40625351;25447716131637 -51 40625350;-376083781068\
    3 -51 40625324;-1930680246383 -51 40625323;11711242043847 -51 40625321;-1285409885399 -48 \
    40625318;-1790284131481 -48 40625317;21997377354441 -51 40625292;-472222180121 -50 4062529\
    1;18316133732613 -51 40625289;608091969013 -49 40625286;-21339964395377 -51 40625285;24088\
    14994111 -50 40625284;20293053391133 -51 40625259;1969669016469 -51 40625257;-19619663499\
    5 -51 40625254;3507478631599 -51 40625253;2249677087313 -51 40625252;520450389733 -50 4062\
    5164;891679141343 -49 40625163;-1295827836751 -48 40625161;-14289501031925 -51 40625158;78\
    58967627317 -50 40625157;-22800865299121 -51 40625156;9222845774527 -51 40625155;573386395\
    4447 -51 40625152;-5332503645033 -52 40623503;11412551972619 -52 40623500;4921934888399 -5\
    0 40623468;-11146901341823 -51 40623404;924721489325 -47 40623403;-29205701767901 -52 4062\
    3311;-1380070390765 -48 40623308;-13271717287917 -52 40623307;-29708091412437 -51 40623305\
    \x3b1472859368237 -49 40623303;7478469888823 -52 40623302;8404714625237 -50 40623276;96207\
    35594513 -52 40623275;47170179535387 -52 40623273;1896124503017 -50 40623270;846479968131\
    5 -52 40623269;-16631665768315 -51 40623244;-29599314029195 -52 40623243;-18742431712171 -\
    51 40623238;-13378001918787 -52 40623237;19810940645903 -52 40623151;487789977821 -49 4062\
    3148;-12818617743003 -52 40623147;48368499328903 -52 40623145;2008515735907 -49 40623143;-\
    14956900899853 -51 40623142;-48310088000417 -52 40623141;-6375835981811 -52 40623140;15477\
    120784731 -51 40623138;-5050850463351 -52 40623137;-40411113217473 -52 40623116;-778402501\
    775 -52 40623115;12523745164545 -51 40623113;-1639590784271 -47 40623110;-21137561657985 -\
    52 40623109;-17152682588227 -51 40623108;7888413785655 -52 40623105;-1009283392075 -50 406\
    23104;-2290618977641 -51 40619407;-15677141416803 -51 40619404;-8066205717241 -50 40619375\
    \x3b1529887887817 -50 40619372;-81893113237993 -52 40619311;-262747847227 -47 40619308;-48\
    76630312691 -49 40619307;-4924441978987 -51 40619305;6043658918839 -51 40619247;-152609625\
    78031 -52 40619244;1121357379057 -50 40619243;-8346594811731 -51 40619241;-11878238194391 \
    -51 40619239;-24469406719675 -52 40619215;-141282714801 -51 40619212;40199945358111 -52 40\
    619211;-7492717859581 -49 40619209;-30362952159133 -51 40619207;-5895533529251 -51 4061920\
    6;55106765448961 -52 40619183;-2106748708285 -49 40619180;-3301438698303 -51 40619179;1178\
    95613578697 -52 40619177;22329501088181 -50 40619175;11715859607711 -51 40619174;323834035\
    01115 -52 40619173;-11360023811061 -52 40619151;-2404573085017 -50 40619148;7233318832709 \
    -50 40619147;3623678441701 -50 40619145;-1162503733427 -51 40619143;-22977541899299 -51 40\
    619142;-5884149052291 -52 40619141;3455162392717 -50 40619140;-22315623002623 -52 40619055\
    \x3b5428681670457 -52 40619052;-36973378563285 -52 40619051;-12617557569777 -50 40619049;2\
    2437620780133 -52 40619047;-38748497200307 -52 40619046;1693374802479 -48 40619045;9136608\
    402851 -52 40619044;-2297410470205 -50 40619041;-19012250734703 -52 40619023;589400985999\
    3 -50 40619020;-2600830335889 -50 40619019;10636458120785 -51 40619017;-25771124211517 -5\
    1 40619015;-50062691177723 -52 40619014;15529724761105 -52 40619013;-60287724457741 -52 40\
    619012;24528847285453 -52 40619009;1459423124665 -51 40619008;-4253261960661 -51 40617324;\
    -2521159327447 -50 40617260;4459840846811 -51 40617259;13556154547 -44 40617257;-220470612\
    2345 -50 40617167;-2787488704399 -50 40617164;3187886215165 -50 40617163;-38274467930453 -\
    51 40617161;5956385709109 -51 40617159;59193147077 -51 40617158;-7725448155035 -51 4061713\
    2;1566573981565 -48 40617131;-3501772289193 -51 40617129;-35859884041917 -51 40617126;-294\
    392289965 -48 40617125;-4366325908259 -51 40617100;2985219857053 -50 40617099;-61045352062\
    63 -51 40617097;906883696251 -50 40617094;1382674465887 -49 40617093;5116755261913 -50 406\
    17092;363528639487 -46 40616972;-14788558092099 -51 40616971;-4326020285089 -51 40616969;-\
    5235114875621 -49 40616966;1380282085383 -51 40616965;-1534632639055 -50 40616964;56962849\
    78977 -50 40616960;-8934047589509 -51 40615276;-12043187063773 -51 40615212;4894119116761 \
    -50 40615211;-2304952023367 -47 40615209;-9326594314969 -51 40615119;-6854199740407 -50 40\
    615116;6500897895477 -50 40615115;10550273780337 -50 40615113;-10828064406133 -51 40615111\
    \x3b3485193855725 -50 40615110;52125751638419 -51 40615084;-16602890609833 -51 40615083;39\
    939191061315 -51 40615081;-18580052318411 -50 40615078;-14493770537635 -50 40615077;606574\
    8304243 -51 40615019;3643169231357 -50 40615017;-12842651007827 -50 40615014;462148269781 \
    -47 40615013;-47072425596313 -51 40614959;-13936740059285 -51 40614956;43556175317 -45 406\
    14955;-8837648570443 -49 40614953;4073573062301 -50 40614951;-11400579792537 -51 40614950;\
    511628435553 -49 40614949;-464476574963 -51 40614947;-25634294092721 -51 40614946;-1520234\
    091427 -49 40614945;-10767073060789 -51 40614924;-22539200560589 -51 40614923;32144056984\
    9 -46 40614921;-649967503287 -49 40614918;2446688335271 -50 40614917;-1908129642875 -48 40\
    614915;-23121046665693 -51 40614913;-7931317183039 -51 40614912;-795470706087 -49 40614287\
    \x3b20746867874445 -51 40614284;-16812110688179 -52 40614252;-6579241452339 -51 40614188;1\
    972232081045 -50 40614187;7232469818881 -51 40614095;24219088481825 -52 40614092;-89434534\
    75129 -52 40614091;10995665996701 -52 40614089;3737554324083 -51 40614087;-6170836687983 -\
    52 40614086;-2907420858621 -52 40614060;-4750353722633 -50 40614059;-1732064644921 -48 406\
    14057;22147381560795 -52 40614054;-20004524804867 -51 40614053;704928216843 -50 40613996;-\
    3176252507287 -52 40613995;4932969432911 -51 40613993;806135737609 -51 40613990;-118525852\
    53135 -51 40613989;-6243889635399 -50 40613987;-11535972476531 -51 40613935;-141167916755\
    1 -51 40613932;-11745734602925 -52 40613931;2467911977593 -49 40613929;-617512568593 -51 4\
    0613927;-1745215346851 -52 40613926;-19621026587165 -51 40613925;-1580271649681 -47 406139\
    23;3642569436415 -49 40613922;263277099355 -49 40613921;51392012739569 -51 40611180;-13024\
    119096199 -50 40610988;17894207164789 -50 40610987;-23610705185623 -51 40610985;-435782967\
    7081 -51 40610981;2059770188919 -47 40610923;-12641820561107 -50 40610921;903473518131 -5\
    1 40610919;8322478526493 -50 40610917;3748413216865 -49 40610860;-3312683398345 -48 406108\
    59;16436351918845 -51 40610857;-927108880555 -46 40610855;9095642999219 -51 40610854;-9010\
    413138011 -50 40610853;-1853113797233 -51 40610851;-5035750940991 -49 40610849;74982736077\
    59 -51 40610827;-4853957079399 -48 40610821;-11700519440135 -51 40610819;-3347278717439 -5\
    1 40610817;2565748996937 -48 40610816;29711635253723 -51 40610159;3168837538409 -51 406101\
    56;306286706515 -45 40610155;-6334240781955 -51 40609967;-6750077711531 -50 40609964;-5627\
    734771371 -49 40609963;10667603046573 -51 40609961;-11068765216309 -50 40609957;-456464987\
    0743 -50 40609903;-3404397007869 -49 40609900;29499072203367 -51 40609899;22517065480957 -\
    51 40609897;3552666860645 -51 40609895;-39925519337759 -51 40609893;164913239787 -51 40609\
    891;-32933562920311 -51 40609839;648201794677 -51 40609836;27705587919351 -51 40609835;-61\
    84534523161 -50 40609833;-17518590501179 -50 40609831;-14248119851223 -50 40609830;1504591\
    1842853 -51 40609829;20056825448047 -51 40609827;-6178264710289 -50 40609825;314820086105\
    7 -52 40607119;29611367540971 -52 40607116;-797524738581 -48 40607084;-65067671910359 -52 \
    40606892;11753323380147 -52 40606891;24696622017059 -50 40606889;-64915022629659 -52 40606\
    885;-42748730015351 -52 40606767;-522199899969 -44 40606764;2054999087641 -48 40606763;-11\
    484169551915 -50 40606761;74417929143729 -52 40606759"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 2362).take 170) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows.drop 314).take 170
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 314 170 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 8735).take 464) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows.drop 31).take 464
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 31 464
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 634
    (certificateNumeral% "119846098268264984600984492171060903013506963628233965788874334721647\
    8207931662480530096849109727131459237230708791944022496355079498909363303557303602096331\
    0901395966066735127342836836684866353353052135450467151647324034167546710492788747663123\
    3331662986651132435252635458573210241508197289802371585310807381")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 2362).take 170)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 8735).take 464) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6076485290865 -51 40606758;-120976408\
    81559 -49 40606757;6190814730583 -51 40606754;239635480091 -48 40606753;-57207441632845 -5\
    2 40606732;3652893270057 -52 40606731;38727623889335 -51 40606725;13862866987051 -52 40606\
    721;569658169011 -50 40606720;3265752092045 -48 40499567;-8632714307465 -51 40499564;-5260\
    875326983 -52 40499563;36790745725487 -52 40499503;28417193982977 -51 40499499;26139788653\
    637 -51 40499407;13451287654859 -52 40499403;-17660466763113 -52 40499401;-80196376733723 \
    -52 40499398;4458841701451 -50 40499375;4347449524777 -48 40499371;28037492678721 -52 4049\
    9369;60523322610821 -52 40499366;-35990822614841 -52 40499365;3961667094645 -51 40499343;-\
    35864303757713 -51 40499339;-11199003956543 -52 40499334;-4439854419507 -52 40499333;-1064\
    6656995981 -52 40499279;-25685474354037 -52 40499276;-461464811057 -46 40499275;2004865768\
    0919 -51 40499273;2431371312205 -47 40499270;22787365529051 -51 40499269;227027751857 -47 \
    40499268;-32397791853337 -52 40499267;12092382432229 -52 40499266;-4077788932221 -51 40499\
    247;1511307069251 -50 40499243;21759363203447 -52 40499241;-14075774049511 -51 40499238;-1\
    004550149937 -48 40499237;-22301214140929 -52 40499236;14114810214409 -51 40499234;3886769\
    629669 -50 40499233;43553131252487 -50 40498540;-14117334528575 -51 40498475;7876670400917\
    5 -52 40498473;55835494122539 -50 40498379;14536551844779 -51 40498377;235146781365601 -5\
    2 40498374;-7407408146561 -49 40498347;-20086584161655 -51 40498345;-73853803320975 -51 40\
    498342;105560770206115 -52 40498341;1056071490073 -50 40498315;-14386019797497 -50 4049831\
    3;-21807105519869 -51 40498310;19256086649559 -51 40498309;46446307441799 -52 40498308;-15\
    59559689843 -47 40498252;26120289812277 -51 40498249;-4220755639973 -48 40498246;-88802106\
    44809 -50 40498245;-3109783838079 -49 40498244;53479116816573 -52 40498243;-1891265437013 \
    -49 40498187;-6966313922539 -51 40498185;23841886741445 -51 40498182;-10239453717779 -51 4\
    0498181;-577092477135 -47 40498180;1652729987327 -49 40498178;704834741609 -46 40498176;40\
    403467034979 -52 40492431;20274706311613 -52 40492428;-1211795274591 -52 40492396;30682173\
    621293 -51 40492335;19700948124521 -52 40492332;-113345419651 -50 40492331;-2240334715075\
    9 -52 40492239;23973754321747 -52 40492236;-21259767116907 -52 40492235;-10352795138851 -5\
    1 40492233;-18117139604845 -52 40492230;5638468902857 -52 40492207;-3214351621225 -50 4049\
    2204;-14523145149191 -52 40492203;23260365454963 -52 40492201;1816725530097 -51 40492198;1\
    8203760995111 -52 40492197;3378489167895 -52 40492175;-2161939407129 -52 40492172;-1345875\
    9245163 -52 40492171;3505743627535 -52 40492166;-3561013868481 -52 40492165;-780305166881\
    1 -52 40492108;4238478814715 -50 40492105;-3865325988673 -52 40492102;-7705315886799 -51 4\
    0492101;58842045801797 -52 40492100;21664455010103 -52 40492079;-63405343172717 -52 404920\
    76;11912853712163 -51 40492075;-18878990179963 -51 40492073;7570851816993 -51 40492070;601\
    8633597643 -50 40492069;-8902064162779 -52 40492068;1708748709837 -49 40492066;22610387802\
    117 -52 40492065;18819709930439 -51 40492047;884134059039 -51 40492044;23715473407477 -52 \
    40492043;15014222133897 -51 40492041;34299215847205 -52 40492038;-12023659986891 -50 40492\
    037;-3266082897079 -50 40492036;1497906745257 -50 40492034;-38911335460293 -52 40492033;15\
    02284410141 -50 40492032;39542402492177 -52 40491375;1604776188295 -50 40491372;1243864588\
    3313 -52 40491371;-152867184052623 -52 40491311;17875146465085 -51 40491308;-653639323967\
    9 -49 40491307;-180063169434107 -51 40491215;-34347519143431 -52 40491212;-19793870321723 \
    -50 40491211;6265421717613 -50 40491209;13109190876859 -50 40491206;121238330870319 -52 40\
    491183;2744246246631 -49 40491180;84955407045079 -52 40491179;13502969635021 -52 40491177;\
    -66192339189109 -51 40491174;86759442304345 -52 40491173;44415422496107 -52 40491151;11673\
    89612985 -52 40491148;36712677427387 -52 40491147;1882465127311 -50 40491142;-327493957081\
    3 -50 40491141;21717903102429 -51 40491087;84400380769629 -52 40491084;7962335095569 -52 4\
    0491083;9470304525539 -51 40491081;-395889290963 -50 40491078;9076209066111 -50 40491077;-\
    14099733202587 -51 40491076;18241779616459 -51 40491074;-21443067063385 -50 40491055;-3016\
    2831745749 -52 40491052;20573162739179 -52 40491051;-72813208880981 -52 40491049;-26030711\
    371729 -52 40491046;-51139664426887 -52 40491045;30800986181851 -52 40491044;-361367576621\
    69 -52 40491042;18970276455111 -51 40491041;3937777866233 -49 40490348;-10465649859841 -5\
    0 40490284;-9364207520311 -50 40490283;-269630265177 -45 40490281;1185135563583 -47 404901\
    88;-2614536555183 -49 40490187;-678947928119 -48 40490185;-13395821015389 -51 40490182;696\
    6186537871 -50 40490156;25440417981815 -51 40490155;22322645959749 -51 40490153;5416480378\
    3939 -51 40490150;6138614185239 -50 40490149;-66243116781 -47 40490124;11933955521885 -51 \
    40490123;4462385456367 -48 40490121;8948682927635 -49 40490118;5916256142843 -51 40490117;\
    1064907458461 -51 40490116;-19428081285603 -51 40490060;2589131294383 -51 40490057;-104312\
    47169 -48 40490054;4122195336909 -50 40490053;174567797543 -45 40490052;-238720771825 -51 \
    40489996;-997626415059 -51 40489995;-7550218955735 -51 40489993;9315077523331 -50 40489990\
    \x3b248364704781 -48 40489989;1861311954993 -50 40489988;-14329141521837 -51 40489986;4671\
    34611005 -47 40489984;-332676368041 -47 40489455;12439518390941 -52 40489359;650714145174\
    3 -51 40489356;-3111140534529 -49 40489327;-443122813497 -46 40489324;-1046787424945 -52 4\
    0489323;3569557038025 -51 40489263;-23416973127773 -52 40489260;-726380538963 -48 40489259\
    \x3b12266465153265 -51 40489167;2991506856463 -49 40489164;-4445407484405 -51 40489163;-23\
    295666046157 -52 40489161;-3071112489249 -51 40489158;-3528409861569 -52 40489135;-3107331\
    754979 -52 40489132;3208342777085 -52 40489131;-7603813614133 -51 40489129;-5005173459689 \
    -51 40489126;-8755058414751 -51 40489103;-18309734685443 -52 40489100;-533848850571 -48 40\
    489099;-20064942612017 -51 40489094;-4044818998607 -50 40489093;-26964746680179 -52 404890\
    39;-2078056552971 -52 40489036;-8665470970695 -50 40489035;-2207057196729 -52 40489033;141\
    475498381 -47 40489030;2282651023225 -51 40489029;-19896272703363 -52 40489028;-3670225489\
    2265 -52 40489026;13030728116059 -52 40488303;31456883309571 -52 40488300;5705918096709 -4\
    9 40488299;-12104944384013 -51 40488239;3831222744195 -47 40488235;-14291347077425 -50 404\
    88143;-2303654551079 -49 40488139;73098735224145 -52 40488137;6055020679395 -52 40488134;-\
    3950788568691 -52 40488111;-2785117774061 -49 40488107;2436717632011 -52 40488105;-1449073\
    531399 -52 40488102;-17537750825015 -51 40488101;-1950006201015 -52 40488079;448960343519 \
    -47 40488075;-11461926213631 -52 40488070;10133275433637 -51 40488069;-32154039482987 -52 \
    40487983;13380532769037 -52 40487979;-28462272234525 -51 40487977;-33484539992351 -52 4048\
    7974;19685899265527 -50 40487973;-8184427870561 -52 40487972;8039695475031 -52 40487969;10\
    322227967603 -52 40487951;71327910230085 -52 40487947;54241599193577 -52 40487945;-1560220\
    260261 -51 40487942;6357945375533 -51 40487941;-8357643897255 -50 40487940;7264167919133 -\
    51 40487937;14228593935719 -52 40487936;10514417705923 -50 40486252;1789516274909 -51 4048\
    6187;52872454702841 -52 40486185;-28661165795053 -51 40486091;-5474337327461 -51 40486089;\
    3313072162965 -48 40486086;8788314809479 -51 40486059;34579799329593 -51 40486057;-1219094\
    9404923 -51 40486054;69297916973269 -52 40486053;-246128319835 -49 40486027;-16699741665 -\
    44 40486025;6032609166967 -51 40486022;3396365135435 -48 40486021;63293055993709 -52 40486\
    020;1155917020973 -48 40485899;-5145001912845 -51 40485897;5788913277007 -51 40485894;-124\
    63276589649 -51 40485893;912543792535 -50 40485892;41598488037703 -52 40485888;13384567955\
    0671 -51 40484204;61407872085183 -51 40484139;136044016841813 -52 40484137;15473025382413 \
    -51 40484043;-1697236367151 -49 40484041;69496866903161 -52 40484038;-43795308420107 -51 4\
    0484011;9045581364519 -51 40484009;-2351729034639 -50 40484006;27774205313 -40 40484005;13\
    108909323143 -50 40483916;708395989237 -50 40483913;16435537342931 -51 40483910;-216072681\
    5445 -47 40483909;106835524538221 -52 40483907;34506020293373 -51 40483883;1953354065143 -\
    48 40483881;-823862883587 -48 40483878;-3490909910091 -49 40483877;8390031221587 -51 40483\
    874;88222974935017 -52 40483873;4739040710697 -49 40483851;-140515343155 -50 40483849;-115\
    5165249977 -48 40483846;-2739017592007 -50 40483845;-4287681238105 -51 40483842;8692335319\
    611 -51 40483841;97140800706853 -52 40483840;389991955729 -48 40483183;-10086707712751 -5\
    2 40483180;2808986716755 -51 40483179;-33741182405459 -52 40483119;5380158970907 -51 40483\
    115;23437003467731 -51 40483023;50420147693133 -52 40483019;14692162954659 -51 40483017;-1\
    3476265255207 -51 40483014;5732626211541 -49 40482991;-48642247442405 -52 40482987;-908828\
    4298847 -51 40482985;1140932979015 -47 40482982;-83712969832717 -52 40482981;213304930267\
    3 -48 40482895;56933808771823 -52 40482892;5623435615975 -52 40482891;8048018880071 -52 40\
    482889;3339417308797 -52 40482886;29783552509967 -51 40482885;2025855943219 -49 40482883;3\
    339288911189 -51 40482882;5533842297765 -52 40482863;2273117393689 -51 40482859;7368277129\
    779 -52 40482857;22239008501629 -52 40482854;-31693818841983 -52 40482853;1085371190209 -5\
    2 40482850;3483500412093 -50 40482849;-7629735350919 -50 40476047;27110672651115 -52 40476\
    044;235844736648463 -51 40476012;66528387501529 -51 40475951;198516100602019 -52 40475948;\
    256123671097173 -52 40475947;406550328185 -50 40475945;-2029706614561 -48 40475855;-243824\
    93431469 -52 40475852;21331788774593 -51 40475851;-80790250269511 -52 40475849;-2913779772\
    5727 -52 40475846;-11248220826135 -51 40475823;-43656094088479 -51 40475820;837840063025 -\
    52 40475819;15497573269275 -49 40475817;-163419391160309 -52 40475814;158466866380569 -51 \
    40475813;98716918766237 -51 40475724;79261297773779 -50 40475721;24644713980649 -52 404757\
    18;101724148045339 -51 40475717;18709384135039 -52 40475695;-5436905243785 -50 40475692;-1\
    6740037391389 -50 40475691;37506916661075 -50 40475689;8754773821935 -51 40475686;-1377570\
    3115111 -49 40475685;14149639838249 -50 40475682;-55287927462723 -52 40475681;-11950015425\
    525 -52 40475663;21357423580537 -50 40475660;38583172009479 -52 40475659;343648138978045 -\
    52 40475657;-25389269139213 -52 40475654;68240841291291 -50 40475653;45935846075499 -52 40\
    475650;-36868370842585 -52 40475649;14015981826063 -52 40475648;4865282978179 -48 40474991\
    \x3b2242544193065 -49 40474988;41303484791655 -52 40474987;-3826529376025 -52 40474927;131\
    8039895611 -49 40474924;-18837121958159 -52 40474923;8633557778069 -52 40474831;1024919233\
    7709 -52 40474828;-14254919609499 -50 40474827;-5047465089423 -52 40474825;-1133268588936\
    9 -51 40474822;-4231047514903 -50 40474799;22730834202349 -51 40474796;53859570165423 -51 \
    40474795;4084299550541 -50 40474793;-10703984356693 -50 40474790;20181288458491 -50 404747\
    89;-4448054729303 -49 40474703;1981727190465 -49 40474700;-6620420408589 -52 40474699;-143\
    22526840849 -52 40474697;-8572837982133 -52 40474694;-10333021882649 -52 40474693;13279258\
    023993 -50 40474690;13108672577217 -52 40474671;-10957589049969 -51 40474668;-644942996678\
    11 -52 40474667;11863617581135 -51 40474665;-4300948619183 -51 40474662;-182189316003 -51 \
    40474661;-41943508962585 -52 40474658;-1428709949995 -52 40474657;-22731381656359 -52 4047\
    2975;2147992222607 -51 40472972;7060063577115 -51 40472940;-16788285149547 -52 40472939;24\
    871942053565 -52 40472751;-24711616585057 -52 40472748;666370908671 -50 40472747;620227122\
    23 -44 40472745;-14474302563485 -51 40472655;41226495853451 -52 40472652;32599503254077 -5\
    2 40472651;6777824042753 -52 40472649;-6292491567113 -52 40472646;-18721604579391 -51 4047\
    2645;8444494401427 -50 40472642;45455940439017 -52 40471919;421200973485207 -52 40471916;-\
    21680047734615 -51 40471915;-13559861596689 -51 40471727;100935010325431 -50 40471723;-159\
    32936386107 -51 40471721;462799747877199 -52 40471717;-3869863384595 -51 40471599;28791654\
    057865 -52 40471595;-45913821371825 -52 40471593;2939290872943 -48 40471590;4103757251558\
    5 -50 40471589;76993885942799 -52 40471585;3093914432845 -49 40471567;4206609900115 -52 40\
    471563;-29844731007551 -51 40471557;2591056080455 -50 40471553;-3033330884125 -50 40471552\
    \x3b9562558639405 -52 16252237;-5026933058347 -50 16252234;3058185234681 -49 16252141;1964\
    144500231 -52 16252140;13380360785827 -52 16252139;-5536393592199 -49 16252138;-3048543544\
    697 -52 16252136;-28942403414351 -52 16252135;2086224590545 -52 16252106;-29866866792883 -\
    52 16252103;-5302326656881 -52 16252102;2913558291677 -51 16252045;6712281959811 -52 16252\
    043;1444073137379 -49 16252042;-542212834603 -48 16252039;2846455876091 -51 16252038;21142\
    338680563 -52 16251978;-10236998126655 -52 16251976;-3922516588359 -51 16251975;7018708310\
    97 -49 16251974;4299592608859 -51 16251917;-16795102282949 -51 16251915;-94149351143 -52 1\
    6251914;37404265432525 -52 16251911;-1899383005547 -52 16251910;-1050653765501 -48 1625028\
    5;71682026111 -46 16250221;1188218776705 -49 16250220;-2707966193885 -52 16250219;22978638\
    32761 -50 16250189;-23822432552799 -52 16250187;-17356816180391 -52 16250186;-69556954017\
    9 -52 16250093;-536790645611 -49 16250092;-15545767612737 -52 16250091;-40363201870347 -5\
    2 16250090;-11628116923 -42 16250088;-6097818376865 -52 16250087;-2437794376027 -51 162500\
    61;-17632888393355 -52 16250059;10719124783073 -52 16250058;-2286227741205 -48 16250055;81\
    19091745485 -52 16250054;8452277338921 -51 16250029;-135949444475 -50 16250027;-6290026527\
    891 -51 16250026;-24642478031 -50 16250023;-4373859713671 -51 16250022;-13562453532723 -5\
    1 16249997;-2275639477715 -49 16249995;-856258043579 -49 16249994;37298949144347 -52 16249\
    991;2129340631157 -52 16249990;-32534572458909 -52 16249933;-28708640152899 -52 16249932;-\
    35311283621575 -52 16249931;8400763500855 -51 16249930;22637989137813 -52 16249928;1810367\
    0195049 -52 16249927;9469522110593 -52 16249926;5787206386893 -52 16249869;-2528069412053\
    3 -51 16249867;-19801736846065 -52 16249866;10680458641311 -52 16249863;4633074824291 -51 \
    16249862;-12155988178553 -51 16249165;50763838187221 -51 16249162;-5113063495965 -48 16249\
    069;-8408217552303 -52 16249068;-10140290153565 -52 16249067;23162591727401 -50 16249066;2\
    0972192664961 -52 16249064;16540740949465 -51 16249063;27890604351163 -52 16249034;-736759\
    76955607 -52 16249031;-2246327968105 -51 16249030"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 2532).take 371) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows).drop 484).take
        371 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 484 371
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 9199).take 408) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows).drop 495).take
        408 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 495 408 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 779
    (certificateNumeral% "209925385765958387748230155860813754371523433730935754786890181148965\
    5870753903736607459907916153349785633725505286362571050492083470607723464028897119340027\
    6086224975775842737929163084139980067126727243922282688020793153393003814382248506504577\
    348237767484025514")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 2532).take 371)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 9199).take 408) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-81930682988653 -52 16248973;32062909\
    079975 -52 16248971;2287555797219 -47 16248970;-43715541698455 -52 16248967;1531057474007\
    3 -52 16248966;-199519119391 -49 16248906;-30572537092379 -52 16248904;1945077601583 -50 1\
    6248903;-1004854527125 -49 16248902;-26714831201369 -52 16243853;25742900075383 -51 162438\
    50;32906474353931 -52 16243848;-9503642795105 -52 16243845;-6079252768167 -52 16243844;220\
    4236277555 -48 16243786;-34194453543615 -52 16243784;5535327609109 -52 16243783;-565225541\
    7997 -52 16243780;-28942403414351 -52 16243778;30013813116097 -52 16243724;-5048871851477 \
    -52 16243723;-24949766828103 -52 16243717;356555943491 -46 16243716;-4306567041941 -49 162\
    43714;-12835247792623 -52 16243713;-10938059905499 -52 16243712;2331971838177 -50 16178509\
    \x3b-1341089254861 -52 16178506;-3191551497605 -52 16178445;-25119100700087 -51 16178444;-\
    9037001281737 -52 16178442;-44450216162349 -52 16178440;-4997864346717 -50 16178413;-25207\
    275616647 -52 16178412;-35311283621575 -52 16178411;17029099027223 -52 16178410;1829491768\
    3519 -52 16178408;-2707966193885 -52 16178407;-11472096831563 -51 16178317;-1790030707712\
    1 -51 16178316;4843934820497 -49 16178315;-31040144342849 -52 16178314;35527583877763 -52 \
    16178312;-2723017139567 -50 16178311;-545019095343 -51 16178309;-12079394105331 -52 161783\
    08;-2610604982809 -52 16178250;-18479524792073 -51 16178248;319737822789 -49 16178247;-481\
    8046131051 -50 16178244;-6097818376865 -52 16178242;-21432088880801 -52 16178189;530199374\
    1629 -52 16178188;-4639904944367 -51 16178187;12267537702233 -52 16178186;7866648551483 -5\
    1 16178184;26291860485883 -52 16178183;-2297605736275 -47 16178181;4754177417337 -51 16178\
    180;-25318661070293 -52 16178178;-779963828669 -52 16178177;-1898835980667 -51 16178176;19\
    856353423997 -51 16176301;-30365297335729 -52 16176300;-30572537092379 -52 16176299;-12136\
    359862891 -51 16176298;-4229726248987 -52 16176293;-3211851936695 -50 16176269;35306721726\
    139 -52 16176268;-199519119391 -49 16176267;-51253001487463 -52 16176266;-12371685682965 -\
    50 16176264;65805824653723 -52 16176261;22503559769647 -49 16176260;-3509534965497 -50 161\
    76205;-1486577486421 -47 16176204;1945077601583 -50 16176203;-26188680635095 -52 16176202;\
    -40674913571075 -52 16176200;-10140290153565 -52 16176199;19393197419675 -51 16176197;4983\
    2368086593 -51 16176196;16540740949465 -51 16176194;35975129490615 -52 16176140;-100485452\
    7125 -49 16176139;-16893473986511 -51 16176133;2119672476855 -47 16176132;-5575388928607 -\
    51 16176130;-1859758192917 -50 16176128;18223738350177 -52 15711533;4593091424779 -51 1571\
    1529;-13973729639189 -52 15711469;-9695369237931 -52 15711468;-17420288373539 -51 15711467\
    \x3b1270246111397 -51 15711465;-1145244923465 -48 15711464;-9876925086137 -50 15711463;597\
    7898928305 -52 15711433;-1061179270093 -49 15711431;-11864343962809 -51 15711401;137839356\
    80747 -49 15711399;694001536471 -49 15711398;6882733716867 -52 15711397;-66513698091937 -5\
    2 15711305;-3468702755919 -51 15711304;31842590825755 -52 15711303;7316794079015 -52 15711\
    302;-1369530016521 -49 15711301;19638508067367 -52 15711299;-17839884438065 -52 15711298;3\
    957122696375 -52 15711245;9024686294041 -51 15711243;17153670413777 -52 15711241;798143991\
    5647 -50 15711239;2552266362371 -50 15711238;-16457826277783 -52 15711237;17332985800177 -\
    50 15711234;5592887756771 -51 15711233;-65620205465 -49 15711232;-34194524919013 -52 15709\
    485;-36466473542621 -51 15709483;11126140217037 -51 15709481;-9736725856531 -51 15709421;-\
    39585242741455 -52 15709420;-3766777761347 -51 15709419;-17440602397659 -51 15709417;55585\
    12199451 -50 15709416;-9188464945819 -50 15709415;-14392766547791 -51 15709385;-2536690143\
    0133 -51 15709383;26545894512253 -51 15709357;45713635024963 -52 15709355;-9209180772055 -\
    52 15709353;9158993658835 -50 15709351;37863778335903 -52 15709350;1372977636493 -52 15709\
    349;2018782364039 -51 15709261;-1284489967577 -48 15709260;8455259574725 -51 15709259;-527\
    822233269 -51 15709257;-4463405623457 -51 15709256;19220401329065 -51 15709255;11057730797\
    225 -50 15709254;2394074476157 -47 15709253;13459236047385 -52 15709251;-11053885289223 -5\
    1 15709250;13900397894339 -52 15709197;5373335576229 -51 15709195;12896381910529 -50 15709\
    193;27114409826801 -51 15709191;6733300196609 -52 15709190;14788754633421 -52 15709189;-72\
    21831022935 -52 15709186;1591972407309 -51 15709184;39923955408611 -51 15660396;4505342257\
    8425 -52 15660395;-3743371766057 -50 15660268;-12773511394731 -51 15660267;6365769768917 -\
    49 15660264;32128825373777 -52 15660263;3415220365627 -49 15660203;-3343591129827 -50 1566\
    0199;121669637805365 -52 15660197;34525917615569 -51 15660108;16834297682225 -51 15660107;\
    -11341794639791 -51 15660104;-7557703659779 -50 15660103;45139687489935 -51 15660101;20725\
    328823539 -49 15660099;33037496083307 -51 15660098;9274413810469 -51 15660043;-15028326162\
    21 -50 15660039;6374214992729 -49 15660037;41425862909195 -51 15660034;10582562473449 -50 \
    15660032;937003662135 -51 15645997;-317946337987 -49 15645993;32792877565335 -51 15645933;\
    -10826588472749 -52 15645932;10371031998559 -52 15645931;3565689164547 -51 15645929;174877\
    4051441 -51 15645928;-3658520667105 -51 15645927;134392150167947 -52 15645865;767126632188\
    71 -52 15645863;-80111233258345 -52 15645861;50944507771839 -52 15645769;-54966506572189 -\
    52 15645768;35934444205961 -51 15645767;-2447496332955 -52 15645765;-8978487766493 -52 156\
    45763;-5487860002099 -49 15645762;-24586230764091 -52 15645709;29268634340527 -52 15645707\
    \x3b-5747587306739 -49 15645705;6204182965179 -51 15645703;-64099515739295 -52 15645701;-2\
    3140109219847 -52 15645698;-4348350432025 -52 15645697;-9454805048841 -52 15645696;-836842\
    2527989 -51 15644013;-17982052611565 -51 15644012;8693806909187 -51 15644011;-610746407894\
    25 -52 15643949;-143591967900919 -52 15643947;255415375843 -52 15643945;-21228207637945 -5\
    1 15643885;-103014571574555 -52 15643884;-37261573830583 -52 15643883;-32241183732305 -51 \
    15643881;7573902986933 -52 15643880;2684336143525 -52 15643879;-27265721444683 -51 1564382\
    1;248748264560653 -52 15643819;-19279984938083 -51 15643817;247085369425 -45 15643815;-745\
    3302279459 -49 15643813;5930201451085 -49 15643725;49007217842731 -51 15643724;51194691865\
    171 -52 15643723;7707865348353 -50 15643721;19958171005563 -50 15643720;-605443407179 -49 \
    15643719;122561770861347 -52 15643717;102279332659343 -52 15643715;64193561997441 -52 1564\
    3714;-24969543408683 -52 15643661;-23070513947655 -52 15643659;59135243901545 -52 15643657\
    \x3b9172589155881 -49 15643655;-181918685428035 -52 15643653;-95499545404261 -52 15643650;\
    -2123684319777 -50 15643648;14477165495483 -52 8125836;-228888232823 -46 8125804;-24309548\
    215083 -52 8125803;-12586048149537 -52 8125740;641761735929 -51 8125739;-335089225473 -51 \
    8125738;13285930379823 -52 8125737;-185997712667 -51 8125676;13475202393969 -52 8125675;-2\
    0057113270097 -52 8125673;4896538107251 -51 8125671;-7693546390787 -52 8125644;-1679080508\
    1575 -52 8125643;-28252331304019 -52 8125641;4849777123889 -51 8125639;-4304690137423 -52 \
    8125638;-2047486797203 -50 8125580;-19077198047839 -52 8125579;11760423788393 -51 8125578;\
    42963975459001 -52 8125577;-3020387622349 -52 8125575;-12541362823311 -52 8125574;36568342\
    60671 -51 8125548;1387057140451 -51 8125547;14865212221973 -51 8125545;3348624553615 -50 8\
    125543;-1317564378547 -50 8125542;7422734364895 -52 8125516;-20207669910221 -52 8125515;-4\
    931174788275 -51 8125513;2024063966093 -49 8125511;-1154833527275 -50 8125510;463677641757\
    1 -51 8125484;-939367824843 -50 8125483;1411219871605 -48 8125481;-4295740660543 -52 81254\
    79;-4707694999511 -51 8125478;4051942529449 -51 8125452;-694000304549 -49 8125451;31194479\
    67361 -51 8125449;73590025893 -45 8125447;12251006848587 -52 8125446;-29530399757375 -52 8\
    124812;1083411318875 -50 8124780;-1064367486331 -51 8124779;-630352737599 -47 8124716;-273\
    5265302125 -49 8124715;3349819308183 -51 8124714;25101814382855 -52 8124713;-4230652409948\
    5 -52 8124652;4976642066227 -51 8124651;10591426359785 -50 8124649;464441756237 -48 812464\
    7;-11705302007113 -52 8124620;-761244082087 -52 8124619;-17918767880099 -51 8124617;354888\
    8942235 -50 8124615;-8702984380791 -52 8124614;36035038943043 -52 8124556;24157051339033 -\
    52 8124555;-169989711623 -46 8124554;-6411223895283 -51 8124553;-4596531574285 -51 8124551\
    \x3b268276330675 -52 8124550;11688062978227 -51 8124524;-1699770109003 -51 8124523;-846678\
    230765 -52 8124521;4920944795347 -52 8124519;1764313003797 -52 8124518;11390355691933 -51 \
    8124492;12591579959047 -52 8124491;-7093374612081 -50 8124489;-1914164356325 -50 8124487;-\
    10229808775725 -52 8124486;27954041420295 -52 8124460;-4361611806125 -51 8124459;-17548349\
    900839 -52 8124457;-16355547397779 -52 8124455;-1302394171695 -49 8124454;7322863708967 -5\
    2 8123788;-10334049351341 -52 8123756;5034794183427 -51 8123755;14603845882061 -51 8123692\
    \x3b15001882731829 -51 8123691;-2096180632609 -52 8123690;-8376019014007 -52 8123689;-1100\
    8061917567 -49 8123628;1467704366195 -49 8123627;577885472589 -48 8123625;-1451719098815 -\
    52 8123623;-4463993746689 -50 8123596;-1936473464915 -51 8123595;-30241909140979 -52 81235\
    93;-2280096446061 -51 8123591;-11976503785091 -52 8123590;-7460618498181 -52 8123532;-7080\
    02344349 -49 8123531;2234572650313 -51 8123530;12051684135743 -50 8123529;-3712503279825 -\
    51 8123527;121769554679 -47 8123526;-19245132608383 -51 8123500;4167405253621 -51 8123499;\
    27801908896789 -51 8123497;-5047482000221 -50 8123495;-1271172937935 -51 8123494;-78444584\
    57999 -51 8123468;8218450426057 -52 8123467;-941906582983 -48 8123465;-612015611679 -48 81\
    23463;1037836201067 -50 8123462;-58170901168961 -52 8123404;11242700704581 -51 8123403;-30\
    795791696441 -52 8123401;10791376039791 -52 8123399;-500428075419 -52 8123398;593029365446\
    53 -51 8122764;-5581070424255 -50 8122732;-1706261063197 -51 8122731;-66690049301757 -51 8\
    122668;-279990816155 -47 8122667;-29852524926203 -52 8122666;-16652117240445 -51 8122665;8\
    4085830526457 -52 8122604;411544639577 -50 8122603;-35260529427205 -51 8122601;20121327043\
    899 -52 8122599;-46247335272327 -52 8122572;-9590876179837 -52 8122571;-5265390137561 -47 \
    8122569;40045953313553 -52 8122567;-12962294694577 -51 8122566;-7527398692067 -50 8122508;\
    -15322449930077 -52 8122507;47536059047957 -52 8122506;-9085260191135 -51 8122505;-1461636\
    1490209 -51 8122503;-1042994665273 -49 8122502;7840794642541 -49 8122476;20496707630321 -5\
    1 8122475;-35410745054719 -52 8122473;-56865707833609 -52 8122471;-34416841828429 -52 8122\
    470;1983431374143 -51 8122444;-43859399395133 -52 8122443;-46880055637955 -51 8122441;8143\
    549365159 -51 8122439;-1984565304849 -48 8122438;-22095382476187 -52 8121708;4335628734405\
    5 -52 8121707;13361408615341 -52 8121484;-11687714285007 -52 8121483;18825232822549 -52 81\
    21482;-3801073192277 -51 8121481;-652470639403 -50 8121477;-175066895761 -47 8121476;-6891\
    3945667613 -52 8121452;4428297774427 -50 8121451;-17837825852315 -52 8121449;-425402914548\
    7 -52 8121447;26572661056101 -52 8121444;29056215999433 -51 8121443;1298192426103 -51 8121\
    388;-68118278569307 -52 8121387;15312504569097 -52 8121385;6745013444909 -51 8121383;35465\
    5789037 -49 8121382;-89356317072479 -52 8121380;2284387019023 -50 8121379;9302021661895 -5\
    2 8121377;-755379452973 -47 8121355;-42456073092745 -52 8121348;33295961738699 -52 8121347\
    \x3b-10219100286839 -52 8121345;-2817866624309 -51 8121344;-10952921784237 -52 8120684;165\
    56721628073 -52 8120683;-2165468455571 -51 8120460;8703195451155 -52 8120459;353325264647 \
    -47 8120458;-14536708951971 -51 8120457;12980930378875 -51 8120453;11153051037045 -51 8120\
    452;-24405108705517 -52 8120428;-29134531558383 -52 8120427;35765049850757 -52 8120425;197\
    55985326421 -52 8120423;9933862316939 -52 8120420;6631338312193 -51 8120419;-497428748301\
    7 -50 8120364;-38304452315711 -52 8120363;22760831088959 -51 8120361;3999448382961 -51 812\
    0359;15086174050181 -52 8120358;9843669223781 -49 8120356;5185866857819 -52 8120355;310296\
    1115001 -50 8120353;-66193239133927 -52 8117644;-12364022848953 -51 8117612;-764358631221\
    9 -52 8117611;21840058472355 -52 8117388;-11727808865889 -51 8117387;20907506344937 -52 81\
    17386;13229600447771 -52 8117385;-5417250952451 -51 8117381;-5199743644553 -51 8117380;659\
    65272846635 -52 8117324;9641904098563 -50 8117323;-300194904433 -49 8117321;-497963947523\
    9 -52 8117319;-61671407372377 -52 8117316;12214372257119 -51 8117314;11358620396585 -50 81\
    17292;-9721861404211 -52 8117291;13725596183857 -51 8117289;-20552682347367 -51 8117287;-1\
    0179729363125 -52 8117286;17428941013403 -52 8117284;-43352815911593 -52 8117282;-50390778\
    08503 -52 8117281;-10708510129915 -51 8117260;9284651866401 -51 8117259;-20384654189849 -5\
    2 8117252;12829025642031 -52 8117250;4661498022527 -52 8117249;80287035756191 -52 8116620;\
    -25967165040469 -51 8116588;5397873363401 -52 8116587;68167338156897 -51 8116364;-14820877\
    5349243 -52 8116363;-1406437764501 -48 8116362;-33011801916395 -52 8116361;53975982507 -5\
    2 8116357;4124245811631 -48 8116356;-12731390831625 -52 8116300;3449358232725 -51 8116299;\
    -20631471476411 -51 8116297;-346227005003 -47 8116295;-1384484198225 -48 8116292;-13934553\
    30457 -51 8116290;-118318039510243 -52 8116268;-13390175522797 -52 8116267;34183855818569 \
    -52 8116265;-338749581279 -50 8116263;22630680916355 -52 8116262;2268704681979 -48 8116260\
    \x3b-3111814564659 -50 8116258;44355418807375 -52 8116257;-8121240011855 -52 8056204;33987\
    316319541 -52 8056172;-7658229368593 -52 8056171;1309168331013 -49 8056108;35011353408187 \
    -52 8056107;7523348813583 -52 8056106;-1341089254861 -52 8056105;-7713847693343 -52 805604\
    4;-21133858860451 -52 8056043;2335133365339 -51 8056041;-27639755914333 -52 8056039;603086\
    0607873 -50 8055948;-5635136411029 -52 8055947;40171536296117 -52 8055946;43155713438169 -\
    52 8055945;-1292170268959 -49 8055943;23342677718967 -52 8055941;-7419491027179 -51 805594\
    0;-10797362320523 -51 8055916;-4751574827549 -51 8055915;-12760010087183 -50 8055913;-5127\
    911364461 -50 8055911;25217112110721 -51 8055908;-93003933759 -49 8055907;-603382064559 -4\
    9 8055852;2101315247633 -48 8055851;10185825220637 -51 8055849;-915355662503 -49 8055847;6\
    013887029857 -51 8055844;9752992388691 -51 8055843;4882405492301 -52 8055841"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 2903).take 488) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows).drop 343).take
        488 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 343 488 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 9607).take 174) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows).drop 391).take
        174 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 391 174 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 662
    (certificateNumeral% "259875040303996286036135757650617393141126910508334129036419122197881\
    6044128111011197087225665675242300704623614241600888652356436328708003533244055480764405\
    3585149850020970557612153566142623750407665632144106020008403393876991714246674330742922\
    286877509894331543308034522210745809897521152")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 2903).take 488)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 9607).take 174) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1489448317503 -49 8055820;33571888228\
    45 -51 8055819;56192286581471 -52 8055817;5152221463755 -50 8055815;-865424462155 -52 8055\
    812;-8233195492115 -51 8055811;-12397405256309 -52 8055809;-11916763706819 -52 8055808;128\
    7867853451 -51 8055180;-29793905790543 -52 8055148;-13230042693859 -51 8055147;17109665368\
    643 -52 8055084;-4828551193163 -52 8055083;17933828239975 -51 8055020;-73102100691065 -52 \
    8055019;6939877614297 -51 8054924;1166562162219 -46 8054923;-11993578202503 -52 8054922;-5\
    1921689813513 -51 8054921;-81615394400143 -52 8054919;-22274493348437 -51 8054917;-4991486\
    4018239 -52 8054916;-3747191976041 -50 8054892;43474919562737 -52 8054891;-483731530705 -5\
    1 8054889;3495248883065 -50 8054887;-68032087401197 -52 8054884;-5239121455485 -51 8054883\
    \x3b3409904213031 -50 8054828;-303021616193 -47 8054827;5299057830119 -52 8054825;14343029\
    729091 -52 8054823;884888304153 -50 8054820;2060348089123 -50 8054819;11290632588581 -51 8\
    054817;-6388342093969 -52 8053900;-17110117601373 -51 8053899;-2222557885349 -49 8053898;-\
    12136359862891 -51 8053897;17814202174389 -52 8053893;-4229726248987 -52 8053892;690832752\
    41873 -52 8053868;-37895063784869 -52 8053867;-5059449561549 -51 8053865;-12587383187377 -\
    51 8053863;72820193917305 -52 8053860;39250400891367 -51 8053859;10332277375271 -51 805377\
    1;28738251125371 -52 8053764;39938914908197 -52 8053763;-1473188417729 -51 8053760;-402023\
    92972725 -52 8052108;-34613885248625 -52 8052076;-599488566163 -47 8052075;-5709009868667 \
    -52 8052012;4007611416293 -50 8052011;-91230582593333 -52 8051948;840735506907 -52 8051947\
    \x3b12214265319389 -49 8051852;31268102189037 -51 8051851;791541191785 -51 8051850;-398389\
    4301123 -51 8051849;-30530590911163 -51 8051847;-17786910735193 -52 8051845;-255162905564\
    7 -52 8051844;-11847754171311 -52 8051788;12467978932827 -51 8051787;13301966529395 -52 80\
    51785;45860908012925 -52 8051783;-2079107010269 -52 8051780;5168130084957 -49 8051778;8089\
    144142193 -52 8051756;21131309334715 -52 8051755;-301199714101 -52 8051753;354040131663 -4\
    9 8051751;-7723308782363 -52 8051748;1169052896333 -49 8051746;43932795056093 -52 8051745;\
    47684209808233 -52 8051724;3160236968603 -49 8051723;15886510211875 -52 8051716;-545221932\
    0103 -52 8051714;-34569936787635 -52 8051713;172946805720363 -52 8051084;-109735704160955 \
    -52 8051052;50401402685273 -52 8051051;-34275900296505 -52 8050988;2333808885021 -52 80509\
    87;61672704830797 -52 8050986;-39771080257791 -51 8050924;-18548282796907 -52 8050923;-962\
    641052351 -50 8050921;44161205104947 -52 8050919;39725899779117 -50 8050828;2441312457419\
    7 -50 8050827;24228586492293 -50 8050826;-8619358128931 -49 8050825;26266564268519 -51 805\
    0823;81904143384987 -52 8050821;510370653667 -47 8050820;-175052853878953 -52 8050764;4129\
    7899910701 -52 8050763;-27796308927377 -52 8050761;28705358892863 -51 8050759;147244526267\
    75 -51 8050756;8335808175393 -50 8050754;13980083164349 -50 8050732;-45305980906205 -52 80\
    50731;29441744689907 -52 8050729;-1383462115281 -50 8050727;65553661001459 -52 8050724;124\
    36502275083 -52 8050722;81821140304475 -52 8050721;11160168097275 -50 7337324;105045373350\
    3 -49 7337259;119605133633 -44 7337257;-173958853745 -51 7337196;3380552810077 -51 7337193\
    \x3b6019878959619 -50 7337192;2809813059101 -50 7337163;2833124504953 -51 7337161;-2890187\
    25553 -48 7337159;32170684604787 -52 7337158;-6200803416999 -51 7337131;-2626927707365 -5\
    1 7337129;-15550406147713 -51 7337127;3035493766041 -51 7337126;13866025642333 -51 7337125\
    \x3b3584930203373 -50 7337099;-4716976416549 -49 7337097;71630949119 -47 7337095;-11006385\
    375965 -51 7337094;1900094519585 -51 7337093;23778658585049 -51 7337092;591516868205 -47 7\
    337036;-1668795596051 -50 7337033;1170610212193 -50 7337032;1055205187665 -50 7337030;-776\
    699405285 -48 7337029;9006964866139 -51 7337028;17742588132335 -51 7337027;2374285581947 -\
    51 7336971;-5454395072629 -50 7336969;1551682806583 -51 7336967;-3505635296961 -51 7336966\
    \x3b-43825679573 -47 7336965;5425904681643 -51 7336964;12011873848627 -51 7336962;63713312\
    797687 -52 7336960;-4724523170905 -51 7331212;-6362017602497 -50 7331180;-19936448159125 -\
    52 7331179;39932242059807 -52 7331116;-14386283642885 -51 7331115;11776998889575 -51 73311\
    13;48296895929013 -52 7331084;27320376115 -51 7331083;14991732977545 -51 7331081;529132359\
    3367 -52 7331080;-1875416500535 -49 7331052;-16218376856831 -50 7331051;-44573762553795 -5\
    2 7331049;6940254459227 -52 7331048;-9876925086137 -50 7331047;5604176063931 -51 7331020;-\
    14214531374467 -52 7331019;144996373099 -46 7331017;1273092654209 -48 7331016;-87650278552\
    03 -52 7331015;408231765219 -47 7330988;56211999025173 -52 7330987;-1174127429123 -50 7330\
    985;-18355519498591 -50 7330984;21557356933183 -51 7330983;-35732400721101 -52 7330982;224\
    04376544817 -52 7330981;-14226417323329 -51 7330956;-23531354547151 -52 7330955;-153283471\
    13631 -52 7330953;-32935433772325 -52 7330952;-4568411591975 -51 7330951;49090040287965 -5\
    2 7330950;15839004047481 -50 7330949;13601876521429 -52 7330948;-60572757668961 -52 733089\
    2;623218138681 -46 7330891;-21579426880777 -51 7330889;-5810002799431 -49 7330888;58185860\
    55663 -50 7330887;-55773394279791 -52 7330886;-31773102325403 -52 7330885;6034282736429 -5\
    1 7330884;-3592208944781 -50 7330882;1206434703443 -52 7330860;-13021208083771 -52 7330859\
    \x3b488067676933 -50 7330857;-2292841508407 -51 7330856;5032120732983 -50 7330855;-2338796\
    815985 -49 7330854;-384545819695 -46 7330853;16101895988059 -51 7330852;199401677515 -48 7\
    330850;-791983404405 -51 7330849;14039848196705 -52 7330828;22178315637393 -52 7330827;-44\
    75840142973 -52 7330825;-3832973726107 -52 7330824;-15908011028077 -52 7330823;15333597808\
    715 -52 7330822;-26832949906823 -52 7330821;826150333177 -46 7330820;14563570180453 -50 73\
    30818;68832705591353 -52 7330817;9343753143665 -50 7330816;-9235238187269 -51 7330188;4504\
    5935179689 -52 7330156;600420597641 -51 7330155;36035038943043 -52 7330092;24157051339033 \
    -52 7330091;58175860455315 -51 7330060;1024978499115 -50 7330059;33818379114111 -52 733002\
    8;29163742773835 -52 7330027;9557213514701 -50 7329996;-4657289721835 -51 7329995;-6468533\
    004849 -51 7329964;873044918367 -46 7329963;-169989711623 -46 7329961;257608867059 -49 732\
    9960;-70780242765603 -52 7329959;27640368053927 -52 7329958;27983363263879 -52 7329957;-34\
    40542105229 -49 7329932;-40783155781323 -52 7329931;-6411223895283 -51 7329929;25570948293\
    833 -52 7329928;-3462026985547 -50 7329927;-25148536171305 -52 7329926;54301160136627 -52 \
    7329925;25101814382855 -52 7329924;-12851317168027 -51 7329868;10270363732617 -52 7329867;\
    -4596531574285 -51 7329865;-2064759326535 -48 7329864;-9569643791719 -51 7329863;-20318964\
    965033 -51 7329862;3196439514825 -52 7329861;41004233826787 -52 7329860;8313041622329 -51 \
    7329858;16301326003257 -52 7329836;-42807900504743 -52 7329835;268276330675 -52 7329833;-1\
    3527217485763 -51 7329832;-58920292736117 -52 7329831;-26206382246249 -52 7329830;50302792\
    05175 -52 7329829;-35675564501085 -52 7329828;1075565291963 -52 7329826;-3148046797767 -5\
    0 7329825;2269038101745 -50 7329132;24593856776527 -52 7329068;-23420384325285 -52 7329067\
    \x3b-44346263397369 -52 7329065;37701938779921 -52 7329036;-2446216272573 -48 7329035;3883\
    6947311057 -52 7329033;28657667230663 -51 7329032;3969888206259 -49 7329004;-376677776134\
    7 -51 7329003;-8175873866063 -52 7329001;-28358083007501 -52 7329000;-9188464945819 -50 73\
    28999;-513996240075 -47 7328972;442256236253 -51 7328971;-662517584551 -48 7328969;-115873\
    7094471 -48 7328968;-2125557195053 -51 7328967;4033406138755 -51 7328966;-43785709398883 -\
    52 7328940;45898300044059 -52 7328939;51041921658161 -52 7328937;4638375603823 -52 7328936\
    \x3b50255619659467 -52 7328935;7766052470187 -52 7328934;-19883608850107 -51 7328933;-5276\
    543300495 -50 7328908;-1291345485629 -48 7328907;28118931780421 -50 7328905;9162613158444\
    7 -52 7328904;9250970939073 -51 7328903;-11390428791749 -52 7328902;-65948840728313 -52 73\
    28901;-15477614857437 -52 7328900;-25839656724855 -52 7328844;8455259574725 -51 7328843;-3\
    3095958603269 -52 7328841;32827304427805 -52 7328840;19220401329065 -51 7328839;4921782834\
    59 -49 7328838;33037868357507 -52 7328837;-13575619417879 -51 7328836;-11053885289223 -51 \
    7328834;3500666795941 -52 7328780;11088756704851 -51 7328779;45660259611819 -52 7328777;20\
    501831261683 -51 7328776;5774900866691 -51 7328775;1517824694707 -50 7328774;1774888568621\
    1 -51 7328773;-85896819514951 -52 7328772;16985433901241 -51 7328770;239798787511 -47 7328\
    768;35980720068351 -52 7327019;-3454952531457 -50 7327017;-16546286808705 -52 7326956;-248\
    60714001359 -51 7326955;-9251766819865 -52 7326953;3735986562329 -52 7326952;-120421676114\
    41 -52 7326951;7183464807177 -52 7326921;-1027828672589 -49 7326919;-4215810993977 -49 732\
    6891;15431663260939 -51 7326889;3033842126419 -49 7326887;-25999633362961 -51 7326886;7468\
    14207157 -47 7326885;-2035093534959 -49 7326859;-4222135872543 -52 7326857;-8810497940462\
    3 -52 7326855;7443275480591 -52 7326854;-48864858042427 -52 7326853;8291500000473 -50 7326\
    852;-8530555323255 -52 7326761;4779966310775 -50 7326759;-832216164689 -51 7326757;1372819\
    894143 -50 7326756;180390055555 -46 7326731;-41065636175803 -52 7326729;-8274825574163 -5\
    2 7326727;1538790874679 -50 7326726;-85783928171929 -52 7326725;460918698559 -50 7326724;-\
    34914983639 -46 7326721;30125839331131 -52 7326720;19678561202489 -51 7325036;408147007105\
    1 -50 7324971;47621740121461 -52 7324969;-3153098619093 -50 7324908;-3346434137919 -51 732\
    4907;22328516110653 -52 7324905;34835899665829 -52 7324904;-159487950033 -51 7324903;-8427\
    81513561 -48 7324875;12068047653479 -51 7324873;-9405456366041 -52 7324871;23701357943643 \
    -52 7324870;-4625213279275 -51 7324843;-2990285213435 -52 7324841;19428959627051 -51 73248\
    39;-82752681605153 -52 7324838;3968650316553 -50 7324837;27735770429065 -52 7324811;633699\
    4257797 -50 7324809;-33737105936371 -52 7324807;11522452983377 -52 7324806;8775008826333 -\
    50 7324805;60276222150527 -52 7324804;-10676483842569 -52 7324683;-20284855001689 -52 7324\
    681;4933830974345 -51 7324679;-15938546140547 -51 7324678;-19937608277349 -51 7324677;-323\
    83262852153 -51 7324676;35904184179555 -52 7324672;14035408521859 -51 7322988;-13818836873\
    355 -50 7322795;-7698710436259 -51 7322793;77883795410083 -52 7322789;3981852805349 -50 73\
    22700;-11392228078447 -51 7322699;13157714729303 -49 7322697;8688850602299 -51 7322696;-51\
    71176401991 -50 7322695;-21717813013817 -51 7322693;35599218188097 -51 7322691;75668739433\
    55 -51 7322690;219248445397 -50 7322667;700210892247 -47 7322665;-2578040644303 -50 732266\
    3;-148185544741 -47 7322662;2870407806773 -50 7322661;-10173520295119 -51 7322658;61955055\
    682439 -52 7322657;-8120149983817 -51 7322635;-7679655069833 -51 7322629;-5911882255815 -5\
    1 7322626;1018388236117 -48 7322625;29191129620189 -52 7322624;456101109777 -50 7272812;-1\
    6651437950795 -51 7272811;6501546318623 -49 7272747;-16690052871161 -50 7272684;1999032756\
    407 -49 7272683;-6028330982995 -50 7272681;-106670305159 -43 7272680;10230343190893 -51 72\
    72679;9259204200591 -49 7272619;45009136060153 -51 7272617;86392675130723 -51 7272615;-105\
    77784557407 -49 7272613;9491694840793 -51 7272587;14479452646071 -51 7272583;614796258302\
    9 -51 7272581;5884866419381 -49 7272524;-4387379631409 -51 7272523;-86291548029177 -51 727\
    2521;-6694338944427 -49 7272520;21967059227787 -51 7272519;-8928025898085 -51 7272517;4243\
    9542956309 -51 7272516;31761718860055 -51 7272515;17640657489179 -50 7272514;258069236009\
    5 -48 7272491;16133470768949 -51 7272489;-7886197488065 -50 7272487;-60931377511005 -51 72\
    72485;7337491828379 -51 7272484;-6422117353707 -51 7272482;-14390016023959 -51 7272481;-30\
    009943154173 -52 7271788;-12464164878493 -51 7271787;-221619980815793 -52 7271723;-6369648\
    034323 -50 7271660;-19583327015785 -51 7271659;-11059413400587 -52 7271657;-5545270722837 \
    -52 7271656;-3044121492715 -52 7271655;-21267805399045 -50 7271595;-6023381706569 -47 7271\
    593;-68570629081733 -52 7271591;-13040730804473 -51 7271589;19116652988259 -52 7271563;144\
    1016886143 -52 7271559;57180875131633 -52 7271557;-12700118419161 -51 7271500;-10838614855\
    043 -50 7271499;-8437510051095 -47 7271497;-53063987939557 -52 7271496;-65186472647943 -5\
    2 7271495;3176163624815 -47 7271493;23026347790521 -52 7271492;-3263961779557 -50 7271491;\
    18205308673455 -51 7271490;-43034292336451 -52 7271435;-35750169298607 -52 7271433;8599659\
    306871 -50 7271431;12813020048589 -52 7271429;-3497664023377 -51 7271428;-73832549690689 -\
    52 7271426;727353049651 -48 7271424;55700979791957 -52 7265676;-7389714459005 -52 7265644;\
    -1301882510171 -50 7265643;63346074259405 -52 7265580;-16490607227541 -52 7265579;33809040\
    06709 -48 7265577;30462827937053 -50 7265548;59893743262719 -52 7265547;54269199123657 -5\
    2 7265545;17916742205293 -50 7265544;81910529322213 -51 7265516;-2799530860265 -51 7265515\
    \x3b6072985320307 -52 7265513;62871439163289 -52 7265512;-3658520667105 -51 7265511;858606\
    68356909 -52 7265452;76708362192965 -52 7265451;-93643401554649 -51 7265449;-1045553388860\
    7 -50 7265448;-156082489094235 -52 7265447;19784458728161 -49 7265445;-4357514286447 -50 7\
    265420;-318798921187 -50 7265419;-12207396066725 -51 7265417;-43421212147103 -51 7265416;1\
    0575221983401 -52 7265415;92345094031503 -52 7265413;5425547989965 -49 7265412;-5441680412\
    9575 -51 7265356;2088343168585 -51 7265355;-38068440946479 -52 7265353;67270455896173 -52 \
    7265352;42524341558083 -52 7265351;24273839157727 -52 7265349;-11000744339991 -50 7265348;\
    -17956048318541 -50 7265346;-45712869959905 -52 7265324;59799995212111 -52 7265323;2413280\
    2676987 -51 7265321;-19172820870171 -51 7265320;21263523283313 -52 7265319;17008179621947 \
    -50 7265317;-19083212399027 -50 7265316;-133211889873219 -52 7265314;6086527010963 -50 726\
    5313;-37177725332617 -52 7265292;9170154591139 -49 7265291;-78007983419687 -52 7265289;-81\
    634011268889 -51 7265288;-5485855165767 -51 7265287;12427565142107 -50 7265285;14543179429\
    1 -52 7265284"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 3391).take 434) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows).drop 319).take
        434 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 319 434 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 9781).take 442) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows.drop 53).take 442
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 53 442 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 876
    (certificateNumeral% "119846208990821060515287012719268315574531798596153130874183996104068\
    7566663764601420205512754779683365418502738439953005485789064481712842894449626876545264\
    0154222824634032966047696025402549390657409606583760564205837568932189504434012030500907\
    8278164418957740172756302932476958480437644081594823806222860288")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 3391).take 434)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 9781).take 442) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-18065096905723 -50 7265282;-11094349\
    664221 -52 7265281;-4678390962599 -52 7265280;116068535304829 -52 7264652;-75207707879181 \
    -52 7264620;5396400574683 -51 7264619;-2674401333085 -46 7264556;-11888761859043 -52 72645\
    55;4977918204167 -51 7264524;30157239469655 -52 7264523;-3177550918245 -47 7264521;-125756\
    517515979 -52 7264492;-30820181603549 -52 7264491;3323469108019 -49 7264489;-6770065576696\
    1 -51 7264488;16997360933721 -50 7264487;158458813750143 -52 7264428;839894611839 -52 7264\
    427;108779939882253 -52 7264425;3735610860305 -49 7264424;7754473528871 -50 7264423;933168\
    82917553 -52 7264421;-36384594036521 -51 7264396;249523615397 -51 7264395;-9085260191135 -\
    51 7264393;-7559344020227 -51 7264392;-32200368664037 -50 7264391;-13213480328943 -52 7264\
    389;-16652117240445 -51 7264388;8329497607961 -50 7264332;49864229589459 -51 7264331;-1843\
    1012948839 -51 7264329;-38407259234401 -51 7264328;34803114523763 -50 7264327;-66028439935\
    09 -51 7264325;6180527988981 -50 7264324;104138787802545 -52 7264322;-51715940465103 -52 7\
    264300;3513879749897 -51 7264299;-3717025212751 -51 7264297;10798317184591 -52 7264296;-63\
    970491862093 -51 7264295;2249864607997 -48 7264293;-93300878671653 -51 7264292;-3505941079\
    9047 -51 7264290;24346225359555 -52 7264289;-16228868466999 -51 7263596;-13754776437673 -5\
    2 7263595;-48210309424671 -52 7263532;-70542401858205 -51 7263531;-23630011856423 -51 7263\
    529;-17532622337949 -50 7263500;-159658350843223 -52 7263499;-80176634807561 -51 7263497;-\
    7546104207149 -52 7263496;-107089416802007 -52 7263468;-39828533831407 -52 7263467;-321185\
    51471385 -52 7263465;35530446185439 -52 7263464;23797205482633 -52 7263463;17944429130367 \
    -50 7263404;170879357459595 -52 7263403;15599145899451 -49 7263401;97179176418461 -52 7263\
    400;64360029281417 -52 7263399;-61640716637785 -52 7263397;-8751051229279 -52 7263372;2195\
    3500266175 -51 7263371;134065070730705 -52 7263369;-45620851494181 -52 7263368;-2699012739\
    757 -51 7263367;8803558658233 -49 7263365;-42974848541689 -51 7263364;38807420487277 -51 7\
    263308;2658498065331 -52 7263307;-4759210632117 -50 7263305;-17709561759469 -51 7263304;-7\
    5041495165987 -52 7263303;-66009495709885 -52 7263301;-7017181004559 -51 7263300;212412798\
    72419 -51 7263298;3620036441263 -51 7263244;-8173716061841 -50 7263243;57728693135653 -52 \
    7263241;-19163321423051 -51 7263240;5866787259549 -49 7263239;-86009175060915 -51 7263237;\
    -55856626700085 -52 7263236;-46091611447615 -52 7263234;-65406188672817 -52 7263232;-90806\
    74346175 -49 7261483;-566295766819 -48 7261481;-39023778361179 -52 7261420;91256868824819 \
    -52 7261419;-77544191434173 -52 7261417;-54695892117583 -51 7261416;160575878000225 -52 72\
    61415;54457711006665 -51 7261355;-19595157828187 -51 7261353;47454617504281 -52 7261351;21\
    402401780647 -51 7261349;5059574137377 -52 7261323;-2775253540755 -51 7261321;-20948982520\
    059 -52 7261319;2196971267101 -52 7261317;23773819735529 -51 7261316;49995929463339 -52 72\
    61225;-1233501377725 -51 7261223;-95008102067547 -52 7261221;-7754531607193 -51 7261220;71\
    6177771021 -49 7261195;-77099537066999 -52 7261193;22837837201321 -52 7261191;-13559338858\
    8991 -52 7261189;27377062022387 -52 7261188;10927220435051 -52 7261185;7320645696765 -51 7\
    261184;-17753496995997 -51 7259435;8860961911403 -51 7259433;-28814067297895 -52 7259372;-\
    13305610070739 -51 7259371;24512367259477 -51 7259369;13849346887955 -51 7259368;197686503\
    32615 -51 7259367;1415942820087 -49 7259307;95500218626713 -52 7259305;-30048943179641 -5\
    2 7259303;94516337311515 -52 7259301;21662388351739 -52 7259275;472842316005 -51 7259273;-\
    68489699366163 -52 7259271;-2506037548673 -50 7259269;-9817138950461 -50 7259268;245459965\
    01755 -52 7259147;-64880457847655 -52 7259145;-23882626835431 -51 7259143;22393154477753 -\
    51 7259141;-52895582315357 -52 7259140;-11864088736263 -51 7259136;2927519040969 -47 72573\
    87;-7519562679761 -51 7257385;-3651512959289 -51 7257324;19379638931515 -50 7257323;101030\
    21336547 -50 7257321;-1766150062599 -51 7257320;-5301530103607 -49 7257319;-4129304727991\
    3 -51 7257259;-57342246856365 -51 7257257;-431215932919 -48 7257255;41863317887257 -51 725\
    7253;-11903024298005 -50 7257164;4074845693901 -49 7257163;-1345271617577 -50 7257161;-190\
    7023348367 -48 7257160;9033607388669 -50 7257159;-11968858961221 -51 7257157;-104478312308\
    05 -50 7257155;-2603857020379 -51 7257154;799285331107 -51 7257129;32264074112821 -51 7257\
    127;-31452582661563 -51 7257125;17475421434397 -51 7257122;19336002938653 -51 7257099;-830\
    8411562881 -50 7257097;-1785510868747 -49 7257095;-1799780559313 -49 7257093;-157455996460\
    77 -51 7257090;1458854704489 -51 7257089;7652659362705 -50 7257088;-4495921626741 -50 7256\
    428;1383117711593 -51 7256427;-4072915865869 -51 7256363;26023939845407 -51 7256300;-29008\
    545301 -45 7256299;2383683782311 -49 7256297;-2751481840183 -48 7256296;-754604523699 -47 \
    7256295;2472908788909 -50 7256235;-3791265541993 -49 7256233;20099200243481 -50 7256231;16\
    540815170733 -51 7256229;-20917238148943 -51 7256140;-2305926734151 -48 7256139;-285339223\
    8887 -50 7256137;6509993888171 -51 7256136;-398272210525 -46 7256135;7945618077097 -51 725\
    6133;-8766223514683 -51 7256131;23126026793713 -51 7256130;-2090769326033 -48 7256107;-485\
    794917855 -49 7256105;-4317143423077 -49 7256103;-1309587823433 -51 7256101;1462831632229\
    5 -50 7256098;10087456097531 -51 7256097;-104293456496833 -52 7255404;4715516791111 -51 72\
    55403;-199207964605937 -51 7255211;-872088145004553 -52 7255209;-65038447492289 -52 725520\
    5;-136381175096495 -52 7255116;-2335920391095 -51 7255115;-742307141473005 -52 7255113;-60\
    2677414337 -50 7255112;-62831642854639 -51 7255111;63605000681495 -50 7255109;385535390547\
    55 -52 7255107;25294358774285 -51 7255106;62362512141683 -51 7255051;-31928722996409 -49 7\
    255045;13120562522461 -50 7255042;-16523795946535 -52 7255040;-7284139091725 -51 7075180;3\
    621070394947 -48 7075116;5152863255611 -51 7075115;9531617875399 -50 7075113;660306756445\
    9 -51 7075052;5220437266379 -51 7075049;1829778213517 -51 7075020;-10011608021757 -49 7075\
    019;23794198992187 -51 7075017;6493343159975 -51 7075015;6859198053259 -50 7075014;-253356\
    1585573 -50 7074988;-8068569616929 -51 7074987;-2506829522855 -50 7074985;-12873728393093 \
    -51 7074983;-26565926760537 -51 7074982;17914780176649 -50 7074981;-18624449094281 -51 707\
    4956;-1102614805249 -49 7074955;-2983300801047 -49 7074953;-344929564483 -49 7074951;-1111\
    2714163553 -49 7074950;3777907252801 -49 7074949;16646100894107 -51 7074948;1492396684137 \
    -47 7074923;1887593166089 -49 7074921;3952099852313 -49 7074919;-4321341184303 -51 7074918\
    \x3b-8374478958939 -50 7074917;2447260770107 -50 7074916;424053660299 -49 7074892;21934808\
    95005 -51 7074889;-9297039235683 -51 7074886;-4268009023141 -51 7074885;-63788951709 -51 7\
    074884;1336307879989 -48 7074883;-7132423972747 -51 7074828;9083006917021 -51 7074827;-159\
    27904080641 -50 7074825;709628364459 -51 7074823;-15623881484283 -50 7074822;-328003983222\
    9 -51 7074821;13538493640155 -51 7074820;-1797873086487 -50 7074819;4162818855285 -50 7074\
    818;4930251932279 -49 7074816;-2146679833809 -50 7073068;-10930259686585 -52 7073065;-1246\
    088520915 -51 7073004;-29238247742137 -52 7073003;-17784999049031 -52 7073001;447080656446\
    91 -52 7072999;-31009952860685 -52 7072969;9457167298829 -51 7072967;-4427317641845 -52 70\
    72937;-41040741870617 -52 7072935;-7165839579561 -51 7072934;-31549984211879 -52 7072933;1\
    082466702865 -52 7072876;-20541877933947 -51 7072875;54052110355617 -52 7072873;-250618785\
    96775 -52 7072871;355967084075 -49 7072870;-32458684097575 -51 7072869;-4605841866431 -52 \
    7072868;2703726568293 -49 7072867;9171332034987 -52 7072780;-3179157632177 -48 7072779;-23\
    3790644795 -48 7072777;-24969595490437 -52 7072775;4626873952947 -52 7072774;-111219511378\
    39 -51 7072773;8532249957607 -52 7072772;-1425404606027 -47 7072771;-1455595876625 -52 707\
    2769;8773336367021 -51 7072768;18162376944521 -51 7071084;3978625204773 -51 7071020;311564\
    3335713 -49 7071019;-45454546573209 -52 7071017;-22593872548269 -52 7070956;-787742706226\
    9 -52 7070955;5083464117211 -50 7070953;18075442547965 -51 7070951;24618335115215 -51 7070\
    924;1223844167361 -50 7070923;-82725007174687 -52 7070921;-8175322677885 -50 7070919;25447\
    716131637 -51 7070918;1892366423669 -51 7070892;-6619636001787 -51 7070891;3227681328773 -\
    51 7070889;5845698720805 -51 7070887;-21306352903377 -50 7070886;-9552417005977 -49 707088\
    5;15330440910621 -50 7070860;739321701625 -50 7070859;6396861331511 -50 7070857;-265451180\
    89809 -50 7070855;30422915164199 -52 7070854;-17607658350879 -51 7070853;-1842238213631 -5\
    1 7070852;-14536708951971 -51 7070828;79330954208555 -52 7070827;13119640573083 -52 707082\
    5;9973327994637 -50 7070823;40043248308749 -52 7070822;-36493867575421 -52 7070821;3931548\
    0434255 -52 7070820;11153051037045 -51 7070819;793576861059 -48 7070732;2142138709437 -51 \
    7070731;-3999575968905 -51 7070729;-55818150948995 -52 7070727;-3797835698837 -51 7070726;\
    7508087463527 -51 7070725;-36879295951599 -52 7070724;16869064286935 -51 7070723;157743248\
    0027 -48 7070720;-8934047589509 -51 7060844;6023874166763 -52 7060780;15322666989917 -51 7\
    060779;-217398568779633 -52 7060777;-27371060329761 -52 7060716;-2937708917537 -48 7060715\
    \x3b32269496819179 -51 7060713;-11452548207111 -52 7060711;-6854199740407 -50 7060684;6500\
    897895477 -50 7060683;76899093244901 -52 7060681;-55072799430053 -52 7060679;348519385572\
    5 -50 7060678;125159009621775 -52 7060652;13442277023737 -52 7060651;182380296920529 -52 7\
    060649;-7566299359437 -49 7060647;9264971106089 -52 7060646;-72850340757891 -51 7060645;13\
    229600447771 -52 7060588;349519462799 -47 7060587;17082315379285 -52 7060585;-416894812973\
    1 -52 7060583;-28895995456033 -51 7060582;15629052805939 -51 7060581;-5199743644553 -51 70\
    60579;-104410817602349 -52 7060556;11843604393927 -52 7060555;-10104466418157 -52 7060553;\
    22003390703091 -51 7060551;-31809651396985 -52 7060550;3510833045295 -51 7060549;-63620164\
    171225 -52 7060547;2836290622461 -50 7060546;-13936740059285 -51 7060524;43556175317 -45 7\
    060523;-5194525151415 -51 7060521;-2492592507287 -51 7060519;-11400579792537 -51 7060518;3\
    0091433302383 -51 7060517;-16719105043521 -52 7060515;-56607967911091 -52 7060514;-1520234\
    091427 -49 7060513;-26629761782873 -52 7060492;-96420782191437 -52 7060491;77985378740739 \
    -52 7060489;1719216783193 -50 7060487;-23570043237157 -52 7060486;58121015526045 -52 70604\
    85;-2592821553907 -49 7060483;-52525000184985 -52 7060482;-31929444690347 -52 7060481;-338\
    35976539161 -52 7060480;-4924441978987 -51 7059852;-4880527081043 -51 7059820;-41532887960\
    9 -49 7059756;2608125438517 -51 7059755;-14911187753699 -51 7059692;-8066205717241 -50 705\
    9689;3713831012967 -51 7059660;-8183263329745 -51 7059659;6043658918839 -51 7059657;112135\
    7379057 -50 7059655;-11878238194391 -51 7059654;7245919289381 -49 7059628;-3442911747263 -\
    51 7059627;3905580144091 -50 7059625;-569159944191 -47 7059623;764655610991 -49 7059622;91\
    98460585065 -51 7059621;3623678441701 -50 7059564;-4315841746979 -51 7059563;-583875239733\
    3 -51 7059561;6853345624601 -50 7059559;3422971796009 -50 7059558;-7149595490659 -50 70595\
    57;3455162392717 -50 7059555;-14864294327 -42 7059532;531732068593 -50 7059529;87068525392\
    5 -50 7059526;-115532575903 -51 7059525;1982006901523 -49 7059523;1284444160803 -48 705950\
    0;-11692291379523 -51 7059499;6315460167633 -50 7059497;-2428666788093 -51 7059495;-419684\
    806225 -51 7059494;-6031391134603 -51 7059493;-16776010536679 -50 7059491;-138105675041 -4\
    7 7059490;12742900956859 -51 7059489;80840999240693 -52 7058732;-72649638559429 -52 705873\
    1;28548214167671 -52 7058729;-60232988674377 -52 7058668;4741738028657 -50 7058667;4735089\
    748891 -49 7058665;-8511923139213 -52 7058663;-3729649959729 -48 7058633;-49357283653097 -\
    52 7058631;-1406437764501 -48 7058604;-53148878491209 -51 7058603;-94806471809481 -52 7058\
    601;-97234819140973 -52 7058599;1557143446297 -48 7058598;34429339845653 -51 7058597;-3301\
    1801916395 -52 7058540;35693871168833 -52 7058539;56434090175393 -51 7058537;-800317322232\
    89 -52 7058535;52352531357673 -51 7058534;35254490863929 -52 7058533;4124245811631 -48 705\
    8531;20683153931231 -52 7058508;17434462308811 -51 7058507;1631067237475 -50 7058505;76544\
    29465353 -50 7058503;-30661388469463 -52 7058502;52037111771165 -52 7058501;2734222165112\
    9 -52 7058499;-773778919941 -47 7058498;25086618436019 -52 7058444;-53709838230833 -52 705\
    8443;-76491519763437 -52 7058441;-911861411829 -47 7058439;1188724604861 -52 7058438;-5607\
    3715801467 -52 7058437;77740626068517 -52 7058435;-23251226689299 -51 7058434;820642076620\
    91 -52 7058432;21594426658737 -50 7057772;-6842679385585 -49 7057771;-209055156765 -47 705\
    7708;-11196077376365 -51 7057707;18688265722177 -51 7057705;9492843349185 -50 7057644;-320\
    3495359581 -50 7057643;11127799572465 -51 7057641;606643691499 -51 7057639;-1532730281481\
    7 -51 7057612;19704250482823 -51 7057611;-4453393296215 -48 7057609;14189935008825 -49 705\
    7607;-18914206575737 -51 7057606;-4421030087485 -50 7057580;-7670446442609 -50 7057579;225\
    35869125661 -51 7057577;-12220234887447 -51 7057575;-4343840622473 -50 7057574;71205917902\
    93 -50 7057515;-3702373491643 -50 7057513;203891668389 -49 7057511;-1258421880965 -47 7057\
    510;6421842453007 -51 7057509;19233858705857 -51 7057484;4778704967109 -50 7057483;-591986\
    6656129 -50 7057481;5154264097085 -51 7057479;32559539735953 -51 7057478;792812953691 -48 \
    7057477;9573077094155 -51 7057475;4959461484575 -51 7057474;51392012739569 -51 7056748;-13\
    024119096199 -50 7056556;17894207164789 -50 7056555;-23610705185623 -51 7056553;-435782967\
    7081 -51 7056549;2059770188919 -47 7056491;-12641820561107 -50 7056489;903473518131 -51 70\
    56487;8322478526493 -50 7056485;3748413216865 -49 7056428;-3312683398345 -48 7056427;16436\
    351918845 -51 7056425;-927108880555 -46 7056423;9095642999219 -51 7056422;-9010413138011 -\
    50 7056421;-1853113797233 -51 7056419;-5035750940991 -49 7056417;7498273607759 -51 7056395\
    \x3b-4853957079399 -48 7056389"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 3825).take 362) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows).drop 241).take
        362 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 241 362
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 10223).take 449) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows).drop 495).take
        449 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 495 449
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 811
    (certificateNumeral% "217998984209445662639671152149946065654373595895025227071016261437404\
    1010421358844014427926886197909666291346672130762520858213980602471943528511586952253544\
    9607036100413497479801024303949858107606527222918613292064580815077906270692584665481194\
    7522093301118927966390814105996906819133257402722986")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 3825).take 362)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 10223).take 449) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-11700519440135 -51 7056387;-33472787\
    17439 -51 7056385;2565748996937 -48 7056384;-24144702659015 -51 7055724;13556154547 -44 70\
    55723;-7911184533883 -51 7055532;-33255196108815 -51 7055531;-7725448155035 -51 7055529;-2\
    94392289965 -48 7055525;-6104535206263 -51 7055468;1303002561617 -48 7055467;816626594426\
    1 -51 7055465;2985219857053 -50 7055463;1277435902887 -51 7055461;5116755261913 -50 705545\
    9;407591356005 -49 7055404;-26620410627707 -51 7055403;996477468897 -49 7055401;-946948517\
    2861 -50 7055399;-8449814146215 -51 7055398;-4194695323415 -51 7055397;826626788055 -49 70\
    55395;11451763105031 -51 7055393;4503512216885 -50 7052457;-15095532683531 -50 7052453;-55\
    103323719589 -51 7052361;-10924049910987 -51 7052357;-18905198615019 -50 7052300;164137259\
    46615 -51 7052299;-31874592774691 -50 7052293;23385567158901 -51 7052290;-21415455753377 -\
    51 7052289;1568033405323 -49 7052288;-27063599132657 -51 7009644;-32367131884953 -51 70096\
    43;-34262993030069 -52 7009580;-64987839745299 -51 7009579;-6892875877501 -52 7009516;2175\
    7948260193 -51 7009515;81980915096193 -52 7009513;-19370094871867 -52 7009511;-53632514133\
    235 -51 7009452;-11132053033789 -49 7009451;-31662237171065 -52 7009449;-40579467922407 -5\
    2 7009447;7912516054625 -50 7009445;19301587665071 -51 7009420;19787957838571 -52 7009419;\
    55087025280083 -52 7009415;-3580284192729 -50 7009413;26995741636287 -52 7009387;-23837613\
    8257 -50 7009385;-37040983575459 -52 7009383;6290380393865 -52 7009381;17728790469025 -52 \
    7009380;-95702817452467 -52 7009356;-8963971550541 -49 7009355;-4294290261939 -47 7009353;\
    2418803861831 -51 7009351;11361220309471 -50 7009349;-12218067819257 -51 7009348;709473121\
    6681 -52 7009347;1337144085397 -52 7009346;-38842150368481 -52 7009292;-22056503395051 -5\
    2 7009291;61716839541433 -52 7009289;11627513406515 -51 7009287;-924778060323 -51 7009285;\
    -37733958396321 -52 7009284;18038452249239 -52 7009283;-22929125794225 -52 7009282;-571487\
    8193627 -50 7009280;-8115521248535 -52 7007532;2654313023295 -51 7007529;-19063491383873 -\
    52 7007468;46628114007747 -51 7007467;-44929710342449 -52 7007465;-47850460811533 -51 7007\
    463;-2364953901831 -52 7007401;371765550645923 -52 7007399;-51089316099213 -51 7007397;704\
    5215632453 -50 7007340;5807763873455 -50 7007339;7809990743159 -52 7007337;-2257765047824\
    1 -52 7007335;57079223624623 -52 7007333;23498576855063 -51 7007332;-49126084651907 -52 70\
    07331;-69372304355 -47 7007244;9769370050427 -52 7007243;998944507613 -52 7007241;33236283\
    543275 -50 7007239;-29225592331079 -52 7007237;-2574323588051 -52 7007236;-12882562786281 \
    -51 7007235;-14017457980601 -51 7007233;22100436875585 -52 7007232;17109665368643 -52 7005\
    484;12351618793569 -50 7005483;-2665841702043 -50 7005481;-4828551193163 -52 7005420;-7401\
    5897231939 -51 7005419;-1583715399941 -51 7005417;37040033355967 -52 7005415;-119935782025\
    03 -52 7005356;-4763406911299 -49 7005355;-1940851286111 -47 7005353;15484888171111 -50 70\
    05351;2101186235823 -47 7005349;-483731530705 -51 7005324;3773115304087 -50 7005323;-12437\
    268041305 -51 7005321;11546947574187 -51 7005319;-923044575137 -47 7005317;-1975229510355\
    1 -51 7005316;-51921689813513 -51 7005292;-72852023980695 -52 7005291;-4543409637317 -51 7\
    005289;5285082618121 -49 7005287;-58800249794079 -52 7005285;-68231606723831 -52 7005284;-\
    49914864018239 -52 7005283;5299057830119 -52 7005196;44528099458463 -52 7005195;2866503825\
    2085 -52 7005193;-23076023803445 -50 7005191;-11588290621535 -52 7005189;32908554325003 -5\
    2 7005188;4376818609153 -52 7005187;17337422578637 -51 7005184;-5709009868667 -52 6995244;\
    -170729722189307 -52 6995243;117710593754945 -52 6995241;4007611416293 -50 6995180;-273504\
    27658077 -52 6995179;-53478909293491 -52 6995177;-2628002199547 -49 6995175;791541191785 -\
    51 6995116;-97917094047901 -52 6995115;-5704653802859 -49 6995113;10565873738795 -49 69951\
    11;-6181395231539 -51 6995109;-3983894301123 -51 6995052;40265446290835 -52 6995051;341683\
    63536437 -51 6995049;22052086485475 -51 6995047;-63780284342009 -52 6995045;-255162905564\
    7 -52 6995043;13301966529395 -52 6995020;67336498163933 -52 6995019;-68814448645689 -52 69\
    95017;13287524229839 -51 6995015;-8287834999783 -49 6995013;-33164857980859 -52 6995011;41\
    011621883337 -51 6995010;80876285390029 -52 6994985;28228355343093 -51 6994983;71964796041\
    17 -49 6994981;10748864748163 -52 6994979;29100664339441 -52 6994978;-301199714101 -52 699\
    4956;-17693692324657 -51 6994955;-166750583579817 -52 6994953;56184434881995 -52 6994951;-\
    32436760272505 -51 6994949;-38018595143357 -52 6994947;8990515981215 -50 6994946;-25389994\
    884583 -52 6994945;57104436001779 -52 6994944;-37852671722665 -51 6994284;4369228434315 -5\
    0 6994283;-34013941815793 -52 6994220;2007992787851 -52 6994219;8498033525049 -51 6994156;\
    -11998060579639 -51 6994155;-6843994053035 -49 6994153;29140598107295 -51 6994151;-1052948\
    11743363 -52 6994092;47688204888039 -52 6994091;-952511458949 -51 6994089;-12712617786927 \
    -50 6994087;-8285532641539 -50 6994085;-10463138854839 -52 6994027;-6940322945615 -51 6994\
    025;30841842217797 -52 6994023;7891564737147 -52 6994021;-1401937517135 -48 6993996;595934\
    466829 -49 6993995;20307480001877 -52 6993993;-54159670313601 -52 6993991;-449089412943 -4\
    9 6993989;2897016606069 -50 6993987;8562887686363 -52 6993986;-24570497762699 -51 6993964;\
    -47817932647193 -52 6993963;-36702340901455 -52 6993961;4953559511039 -52 6993959;-3073011\
    6192241 -52 6993957;23756905632711 -52 6993955;-22506728854435 -52 6993954;-4887129603565 \
    -52 6993953;-66597695404435 -51 6993260;39444734777571 -51 6993259;-24030130121435 -51 699\
    3196;-600626993406369 -52 6993195;-333722029917885 -52 6993193;161565090328565 -52 6993132\
    \x3b350615165897725 -52 6993131;80461692809007 -52 6993129;-1454003907945 -52 6993127;-110\
    361509849437 -51 6993068;-321863241827435 -51 6993067;53847531063703 -50 6993065;109846611\
    249995 -52 6993063;25876946698041 -51 6993061;-8619358128931 -49 6993004;157032236429371 -\
    52 6993003;564486266768277 -52 6993001;19607655219379 -49 6992999;18028272964549 -48 69929\
    97;510370653667 -47 6992995;-22530518271271 -52 6992972;66204436204175 -51 6992971;4159425\
    3883193 -51 6992969;43289636466095 -52 6992967;61795755893989 -52 6992965;-5735822210923 -\
    50 6992963;-39335444346575 -52 6992962;-3377405855295 -51 6992908;-194981856033213 -52 699\
    2907;273792081297565 -52 6992905;-11755634924747 -50 6992903;317954241707305 -52 6992901;1\
    01618843584853 -52 6992899;5190253658287 -50 6992898;26832540561285 -52 6992896;3050936765\
    7849 -52 6985068;-9027649042199 -52 6985067;14210884847219 -52 6984876;830299173659 -46 69\
    84875;-30505409057343 -51 6984873;-2158407967559 -52 6984869;-238218300337 -49 6984780;-16\
    600318308471 -50 6984779;214833570544723 -52 6984777;-13179601859163 -52 6984775;293111644\
    40253 -52 6984773;21999286236803 -52 6984770;-1957154257953 -49 6984716;18585948826425 -5\
    1 6984715;-94389348464665 -52 6984709;59350973458103 -52 6984706;-17078002885943 -51 69847\
    04;-27472394173697 -52 6806796;-23926211837293 -52 6806792;-5502860064547 -50 6806764;-982\
    5260770025 -52 6806763;-2699805877329 -50 6806760;2186550027979 -51 6806759;120924955795 -\
    48 6806728;-10457060075095 -52 6806727;33505013065851 -51 6806664;37257137424113 -52 68066\
    63;279338754919 -47 6806662;17635121220585 -51 6806661;-20771682061921 -51 6806660;6736856\
    691751 -52 6806600;206250018721 -49 6806599;-22198668746431 -52 6806598;-7125604242597 -5\
    1 6806596;-6322027555561 -52 6806594;1493697502945 -51 6806540;28410447516969 -52 6806539;\
    4449990547115 -51 6806536;942399249451 -50 6806535;-4647492264429 -51 6806534;-25536845854\
    649 -52 6806532;21473355656907 -51 6806530;860135837207 -51 6806529;2720723328613 -52 6806\
    528;1452743671159 -46 6804748;11037667730245 -52 6804747;11059923382837 -52 6804744;374972\
    7107233 -51 6804716;4143040703697 -50 6804715;40712289904189 -52 6804712;416197020993 -49 \
    6804711;10274812638509 -52 6804680;-147838957855 -50 6804679;14239248730535 -51 6804620;-5\
    6254852259467 -52 6804619;-10145057624181 -51 6804616;36973841411165 -52 6804615;200401817\
    83461 -52 6804614;47601521520261 -52 6804613;27983363263879 -52 6804612;-37957094019907 -5\
    2 6804556;-5741315079069 -51 6804555;16603889763431 -52 6804552;317079600163 -52 6804551;-\
    24282382532287 -52 6804550;229370987809 -49 6804548;4597507572433 -51 6804546;-28818747975\
    323 -52 6804492;-6086310495049 -49 6804491;14003314005185 -51 6804488;-164244751651 -44 68\
    04487;-15787228872689 -52 6804486;162257827009 -47 6804484;-13119990476977 -52 6804482;-38\
    89202810277 -52 6804480;24967781643585 -52 6741260;24189058041495 -51 6741256;336448718476\
    77 -51 6741228;-12094272072573 -51 6741227;184020930771 -48 6741224;-7638559203769 -51 674\
    1223;5166575745993 -48 6741128;41838399915501 -52 6741127;-56112772630591 -52 6741125;1280\
    34996504415 -52 6741124;-1275920249639 -51 6741064;-27117245659365 -52 6741063;12492247020\
    999 -51 6741060;-26469594158557 -52 6741058;26382285652873 -52 6741004;8073843040523 -51 6\
    741003;-27856894973149 -52 6741000;63672942141941 -52 6740999;26900299312745 -50 6740996;-\
    59408360035333 -52 6740994;20513726946707 -52 6740993;36322611828943 -52 6740992;-26385260\
    365997 -51 6739212;76885757441397 -52 6739211;-2537337784477 -52 6739208;9141236898341 -5\
    2 6739180;16997290551345 -52 6739176;4307430174075 -51 6739175;-41664546302449 -52 6739084\
    \x3b79086030108481 -52 6739080;10380795467389 -52 6739079;26404610709759 -51 6739077;71308\
    391837331 -52 6739076;12599582083983 -52 6738956;-99059544257341 -52 6738955;-603830854096\
    7 -50 6738952;20469082168399 -52 6738951;18353597919507 -49 6738948;-50576768197343 -52 67\
    38946;53906871714861 -52 6738944;58961819248149 -52 3140875;-26249843778355 -52 3140873;11\
    776998889575 -51 3140872;50231883231191 -52 3140843;34383228191523 -52 3140840;-3894859256\
    191 -52 3140839;9004174183877 -52 3140808;14391583539039 -52 3140807;-4881343959569 -49 31\
    40779;-25168339057615 -50 3140776;-53630639666685 -52 3140775;-1084534585897 -49 3140774;3\
    566562934487 -48 3140773;-103046655188817 -52 3140715;-4129540411893 -49 3140713;-72865403\
    21579 -49 3140712;-46743039348127 -52 3140711;-6454029136581 -49 3140710;59031651608975 -5\
    2 3140709;-95133525163 -44 3140708;157973070803 -51 3140707;20511948540809 -52 3140648;-13\
    261705393383 -52 3140647;-2444365985485 -49 3140645;-14406425026457 -52 3140643;1293772532\
    6299 -52 3140619;-26154805416819 -51 3140616;-5246661034971 -50 3140615;5124532359231 -52 \
    3140614;2108363700027 -49 3140613;44783057229441 -52 3140611;21837825777405 -51 3140609;94\
    74993554595 -50 3140608;20727915506301 -52 3138827;-24558104285579 -52 3138825;-1943131646\
    3285 -52 3138824;35948231849467 -51 3138763;5049733348247 -48 3138760;6789787172749 -51 31\
    38759;8765763506813 -50 3138758;-75305694623211 -52 3138731;6073853350837 -50 3138728;-220\
    0744521009 -51 3138726;-16339703031797 -52 3138725;-50057648605387 -52 3138667;27656066043\
    19 -52 3138665;44017769691337 -51 3138664;-2499125120039 -52 3138662;-47726887925073 -51 3\
    138661;-33750885553139 -52 3138660;-20209582285129 -52 3138659;-3537874648265 -50 3138571;\
    -6281968889313 -52 3138568;14522780863489 -52 3138566;37335564519705 -52 3138565;-84485492\
    10657 -50 3138563;-4438349362607 -51 3138560;-5152969020409 -50 3128491;-36033936872251 -5\
    1 3128489;149943074579763 -52 3128485;7587372791 -46 3128427;-1496169428063 -47 3128425;-1\
    6651974955399 -50 3128424;23223046762229 -50 3128421;30085058956131 -50 3128419;-113922280\
    78447 -51 3128363;-6117081581113 -49 3128361;-17041153225 -45 3128360;-13699418748927 -50 \
    3128359;-5171176401991 -50 3128358;27858039812995 -50 3128357;22654094726335 -51 3128355;1\
    1346646765225 -49 3128354;7566873943355 -51 3128353;-12116359704189 -51 3128331;1995449513\
    4281 -51 3128325;-316782389969 -48 3128323;-16607105358621 -51 3128321;34352157420745 -52 \
    3128320;78766704009175 -52 3012971;-14117334528575 -51 3012875;43553131252487 -50 3012873;\
    14536551844779 -51 3012811;55835494122539 -50 3012808;235146781365601 -52 3012806;-2008658\
    4161655 -51 3012779;-7407408146561 -49 3012776;-73853803320975 -51 3012774;10556077020611\
    5 -52 3012773;26120289812277 -51 3012715;-1559559689843 -47 3012713;-4220755639973 -48 301\
    2710;-8880210644809 -50 3012709;53479116816573 -52 3012708;-14386019797497 -50 3012683;105\
    6071490073 -50 3012680;-21807105519869 -51 3012678;19256086649559 -51 3012677;-31097838380\
    79 -49 3012675;46446307441799 -52 3012674;-6966313922539 -51 3012651;-1891265437013 -49 30\
    12648;23841886741445 -51 3012646;-10239453717779 -51 3012645;1652729987327 -49 3012643;-57\
    7092477135 -47 3012642;704834741609 -46 3012641;169000102247463 -52 3011851;2575437217425 \
    -52 3011849;3380904006709 -48 3011848;133499787997123 -52 3011787;27502314989463 -50 30117\
    84;18552634881267 -50 3011782;-73745467230561 -52 3011755;-356451127044569 -52 3011752;-26\
    656164757453 -49 3011750;55175953289609 -51 3011749;-24855290222615 -52 3011691;-727008652\
    6457 -51 3011689;-36310764338211 -51 3011688;-15977070540183 -51 3011686;132223948413339 -\
    52 3011685;-24203716824847 -52 3011684;51780402933727 -52 3011683;16735168245417 -50 30116\
    56;-14213847406137 -51 3011654;-8980147284589 -51 3011653;-100523419616769 -52 3011651;295\
    5379973841 -50 3011595;-101388059681579 -52 3011592;-58643662041933 -51 3011590;5323960086\
    9175 -52 3011589;-2409648745847 -51 3011587;-6689824525871 -50 3011586;2388207043121 -51 3\
    011584;136044016841813 -52 3009899;61407872085183 -51 3009803;133845679550671 -51 3009801;\
    -1697236367151 -49 3009739;15473025382413 -51 3009736;69496866903161 -52 3009734;904558136\
    4519 -51 3009707;-43795308420107 -51 3009704;-2351729034639 -50 3009702;27774205313 -40 30\
    09701;708395989237 -50 3009643;13108909323143 -50 3009641;16435537342931 -51 3009638;-2160\
    726815445 -47 3009637;106835524538221 -52 3009636;-140515343155 -50 3009579;4739040710697 \
    -49 3009576;-1155165249977 -48 3009574;-2739017592007 -50 3009573;-4287681238105 -51 30095\
    71;97140800706853 -52 3009569;1953354065143 -48 3009547;34506020293373 -51 3009544;-823862\
    883587 -48 3009542;-3490909910091 -49 3009541;8390031221587 -51 3009539"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 4187).take 464) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows).drop 91).take
        464 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 91 464 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 10672).take 457) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows).drop 432).take
        457 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 432 457 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 921
    (certificateNumeral% "266112041271295973040993140804540722358904886508867655618983379147950\
    7955739898958516067973264757742048333303170648992332884158169355425649798520261288792876\
    2445068205593277031704733787969310499830161162928329808221752894904433372423074231089630\
    512265862224776092182159595652017172720844625216")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 4187).take 464)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 10672).take 457) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8692335319611 -51 3009537;88222974935\
    017 -52 3009536;-60996247692623 -52 3007755;-17586869924137 -52 3007753;-23630011856423 -5\
    1 3007752;-9055848562371 -52 3007691;-95134056722379 -52 3007688;-487594973937 -48 3007686\
    \x3b4262263776863 -52 3007659;47711106005869 -51 3007656;-70146067386143 -52 3007654;66503\
    04192373 -50 3007653;38647315020801 -52 3007595;1264720256109 -51 3007593;134065070730705 \
    -52 3007592;-17213674499211 -52 3007590;-31491226024437 -52 3007589;-7537826554739 -50 300\
    7588;-42974848541689 -51 3007587;7410180336117 -52 3007499;-37899804689371 -52 3007496;-29\
    182686760131 -52 3007494;-23085662671793 -52 3007493;-4399354790327 -51 3007491;-100390147\
    78167 -51 3007488;7494265169899 -49 2997547;-3681451627999 -49 2997545;-11791887099125 -5\
    1 2997515;-22591262540343 -52 2997513;41061926697181 -51 2997512;19379638931515 -50 299745\
    1;23524797942059 -50 2997449;-7024125455 -46 2997448;-5301530103607 -49 2997446;-991323813\
    68531 -52 2997419;838477800415 -50 2997417;-106807502623381 -52 2997416;20070494521527 -4\
    9 2997414;15686078599849 -50 2997413;-11631377123669 -52 2997355;5312971115705 -50 2997353\
    \x3b-41497618073013 -52 2997352;-40272054242773 -52 2997350;1612776570515 -52 2997349;-137\
    4059575321 -49 2997347;-24860714001359 -51 2997323;7893853298981 -50 2997321;-90813556261\
    3 -50 2997320;39549673485663 -51 2997318;-101787255776813 -52 2997317;4832975915057 -50 29\
    97315;-12042167611441 -52 2997314;4074845693901 -49 2997291;-5673861323655 -51 2997289;-12\
    981807108227 -52 2997288;9033607388669 -50 2997286;10451679922147 -51 2997285;-43718380361\
    661 -52 2997283;11515647180795 -50 2997282;-2603857020379 -51 2997281;25108484716413 -51 2\
    997259;-67671502981215 -52 2997257;2425209627499 -51 2997256;4014001187855 -51 2997254;-64\
    762577259861 -52 2997253;-35295348756421 -52 2997251;11524636514255 -51 2997250;2892453807\
    9409 -51 2997249;61286826665911 -52 2997248;-269630265177 -45 2996587;-10465649859841 -50 \
    2996523;-9364207520311 -50 2996491;3937777866233 -49 2996489;-678947928119 -48 2996427;118\
    5135563583 -47 2996425;-2614536555183 -49 2996424;-13395821015389 -51 2996422;223226459597\
    49 -51 2996395;6966186537871 -50 2996393;25440417981815 -51 2996392;54164803783939 -51 299\
    6390;6138614185239 -50 2996389;2589131294383 -51 2996331;-19428081285603 -51 2996329;-1043\
    1247169 -48 2996326;4122195336909 -50 2996325;4462385456367 -48 2996299;-66243116781 -47 2\
    996297;11933955521885 -51 2996296;8948682927635 -49 2996294;5916256142843 -51 2996293;1745\
    67797543 -45 2996291;1064907458461 -51 2996290;-7550218955735 -51 2996267;-238720771825 -5\
    1 2996265;-997626415059 -51 2996264;9315077523331 -50 2996262;248364704781 -48 2996261;-14\
    329141521837 -51 2996259;1861311954993 -50 2996258;467134611005 -47 2996257;6989164365215\
    1 -52 2995371;42600901955867 -51 2995369;103878528705915 -51 2995365;-67585820632023 -52 2\
    995307;-59186590515929 -52 2995305;-6317165530227 -51 2995304;15174550201205 -51 2995301;-\
    1793133891787 -48 2995299;91256868824819 -52 2995275;408848647597 -46 2995273;488959235989\
    27 -52 2995272;-7035556933089 -52 2995270;-195663672328961 -52 2995269;-241393426067 -44 2\
    995267;160575878000225 -52 2995266;716177771021 -49 2995211;-76103603981107 -51 2995205;-4\
    0518986556771 -51 2995203;80285988318009 -52 2995202;3292471879227 -49 2995200;24101279582\
    93 -50 2993515;3473924693473 -50 2993323;-212375019824295 -51 2993321;24573690181687 -48 2\
    993317;78869237512943 -50 2993259;55781815541203 -51 2993257;136191368050047 -50 2993253;7\
    2200019935551 -51 2993195;-43202652601393 -50 2993193;15136124494637 -50 2993192;-15987114\
    459235 -51 2993190;112418216430667 -51 2993189;51222165529465 -51 2993187;10572234877913 -\
    50 2993185;9181638923279 -49 2993163;-118548481075543 -51 2993157;26503435960891 -51 29931\
    55;-1880021904053 -47 2993153;-1678898476587 -49 2993152;-4318570110649 -51 2932011;105213\
    375562495 -51 2932009;6611628433717 -52 2931979;2900713546419 -50 2931977;3155938337097 -4\
    7 2931976;-3702963863993 -50 2931883;209372379109 -52 2931881;-15088454236177 -51 2931880;\
    47855019292467 -50 2931877;15693088455163 -51 2931819;-45935831488441 -52 2931817;11281524\
    20519 -47 2931816;10629139048665 -52 2931813;21867881050935 -50 2931811;-3346434137919 -5\
    1 2931755;-6981366048189 -48 2931753;-11557622944029 -50 2931752;2426298538027 -51 2931749\
    \x3b-15759018577229 -50 2931747;72294414810885 -52 2931746;-159487950033 -51 2931745;-1389\
    4427563667 -52 2931723;-19399321401767 -50 2931721;-1042480398937 -50 2931720;-12000893194\
    01 -52 2931717;-9497785981667 -52 2931715;7097998711743 -52 2931713;28538805396863 -51 293\
    1712;1415942820087 -49 2927915;94516337311515 -52 2927913;21662388351739 -52 2927883;-2506\
    037548673 -50 2927881;-9817138950461 -50 2927880;-28814067297895 -52 2927787;-595650066796\
    5 -49 2927785;-6172622860501 -50 2927784;-17753496995997 -51 2927723;95500218626713 -52 29\
    27721;472842316005 -51 2927720;6169280400371 -50 2927717;8860961911403 -51 2927715;-133056\
    10070739 -51 2927659;17603062164079 -52 2927657;-43799207924159 -52 2927656;1384934688795\
    5 -51 2927653;12173806458735 -51 2927651;19768650332615 -51 2927649;24545996501755 -52 292\
    7627;22393154477753 -51 2927625;-52895582315357 -52 2927624;1667078703151 -50 2927621;-648\
    80457847655 -52 2927619;-27216784241733 -51 2927617;-11864088736263 -51 2927616;-630327465\
    8871 -51 2616587;-5655300856897 -52 2616584;2620475327455 -52 2616555;1077595856789 -50 26\
    16552;-980795132263 -50 2616551;-7952262428481 -52 2616520;360692773899 -47 2616519;-14927\
    991623051 -52 2616459;-8984581868899 -52 2616456;17790667233999 -52 2616455;-711993317707\
    5 -52 2616454;21706698014181 -52 2616453;-31549984211879 -52 2616452;-718084718645 -51 261\
    6427;13197887900717 -52 2616424;-35617504112611 -52 2616423;11649593764689 -52 2616422;-10\
    376111563133 -49 2616420;-16851999322949 -52 2616419;15788045759013 -52 2616360;1637199319\
    433 -49 2616359;19060725231323 -52 2616356;-10633273778251 -52 2616355;-52576740220395 -5\
    2 2616331;258782665991 -50 2616328;10045496323333 -51 2616327;1789627640651 -52 2616326;-1\
    1838854719247 -52 2616324;-6323256376789 -51 2616323;-1086180188431 -51 2616321;8244651072\
    147 -52 2616320;-4977866078037 -50 2614539;-23564070418297 -52 2614536;10019892992501 -51 \
    2614475;-26671292536955 -52 2614472;38508635021517 -52 2614471;25971797026149 -52 2614470;\
    5464447499163 -51 2614411;-6971466438187 -50 2614408;321182731541 -49 2614406;-69470685596\
    369 -52 2614405;-5971848743015 -49 2614404;-14909809799437 -52 2614379;-1819615810117 -49 \
    2614376;-16764654586131 -51 2614374;16173438015843 -51 2614372;-6645603257023 -50 2614371;\
    -1322466832651 -50 2614283;1036766372777 -52 2614280;-4933856956433 -51 2614278;-399383061\
    73823 -51 2614276;442070973603 -49 2614275;679673655767 -51 2614272;8445347509909 -51 2612\
    491;-38723432448981 -51 2612488;-31237236894155 -51 2612427;30428136191861 -50 2612424;-11\
    295644305393 -51 2612423;-952240473723 -50 2612422;18918388635113 -51 2612363;566408715368\
    55 -51 2612360;-2672305751653 -51 2612358;6825965720947 -50 2612357;-43862799682621 -51 26\
    12356;8411621934583 -51 2612267;-40604562819 -50 2612264;-8921312295601 -50 2612263;653446\
    753739 -47 2612262;32878625354169 -51 2612260;-141940666935 -45 2612258;-6541791012197 -5\
    1 2612257;-23105099793343 -51 2612235;3557798344109 -50 2612232;-1208613658877 -51 2612230\
    \x3b20346411513151 -51 2612228;14967698285 -47 2612225;-3233566091145 -50 2612224;-3330090\
    4988825 -51 2608395;-6467352698565 -49 2608392;6719840710659 -50 2608360;15283604034981 -5\
    1 2608331;44907524036033 -51 2608328;-27037106588907 -51 2608327;-6954898251307 -51 260832\
    6;-2164447232383 -50 2608267;-9357992132949 -50 2608264;30130530118387 -50 2608263;-223226\
    91172349 -50 2608262;17600257440711 -51 2608261;34429339845653 -51 2608260;22974094388859 \
    -51 2608171;6603915599873 -51 2608168;-23748751889665 -51 2608167;3029686360157 -50 260816\
    6;50765540296947 -51 2608164;-10987007388599 -51 2608161;-17759362297925 -51 2608139;-2236\
    3621225747 -51 2608136;-10720978155747 -51 2608135;-5536230065507 -51 2608134;-73161823223\
    07 -51 2608132;-17027597559981 -51 2608129;9427197213679 -50 2608128;52872454702841 -52 26\
    07467;34579799329593 -51 2607371;69297916973269 -52 2607368;-16699741665 -44 2607339;33963\
    65135435 -48 2607336;63293055993709 -52 2607335;-5145001912845 -51 2607307;-1246327658964\
    9 -51 2607304;912543792535 -50 2607303;41598488037703 -52 2607302;1789516274909 -51 260724\
    3;8788314809479 -51 2607240;-246128319835 -49 2607239;1155917020973 -48 2607238;1051441770\
    5923 -50 2607237;-5474337327461 -51 2607147;-12190949404923 -51 2607144;6032609166967 -51 \
    2607143;5788913277007 -51 2607142;-28661165795053 -51 2607140;3313072162965 -48 2607137;-2\
    0462345305091 -51 2487563;13429866058445 -52 2487560;91276792541217 -52 2487499;-394585133\
    30995 -51 2487496;-88042692254473 -52 2487494;176143601167687 -52 2487435;-24825429367211 \
    -52 2487432;249971444930573 -52 2487430;-5659915852529 -52 2487429;-51089316099213 -51 248\
    7428;-25583968651499 -52 2487403;-3744266874655 -52 2487400;-58301678556821 -52 2487398;33\
    933781065739 -51 2487396;-28265649052417 -52 2487395;-7689731966189 -51 2487368;1444664556\
    3941 -52 2487366;14216103950811 -52 2487364;-7314114754845 -51 2487363;-6683361135601 -52 \
    2487307;5826001024085 -52 2487304;24831022552743 -50 2487302;-30003719074355 -51 2487300;-\
    2053103552821 -47 2487299;-200653313923 -45 2487298;4304507845821 -50 2487296;-39749569797\
    987 -51 2481419;78956493363835 -51 2481416;-3523895395623 -49 2481355;-9432512022433 -51 2\
    481352;-230047934895 -49 2481350;852383516315 -50 2481291;-37507312952555 -51 2481288;1652\
    3739625809 -50 2481286;-1437292925213 -47 2481285;-6181395231539 -51 2481284;829801889544\
    9 -50 2481224;15587407468681 -51 2481222;6554273921153 -49 2481220;671112192219 -47 248119\
    5;-28483347237189 -51 2481192;204886324253 -49 2481190;-48694215484427 -51 2481188;4319110\
    457443 -49 2481186;20339101543509 -51 2481185;-19109852851309 -51 2481163;-87419863861005 \
    -51 2481160;2190820346705 -48 2481158;-23792201726501 -50 2481156;2294985475763 -50 248115\
    4;6652410188549 -50 2481153;6585820472843 -51 2481152;-6619551257537 -51 2480491;676940934\
    7163 -51 2480395;26626474990661 -52 2480331;-74929693772813 -52 2480328;63500118743685 -5\
    2 2480326;-21268453914695 -50 2480267;-916996402217 -47 2480264;7390058811849 -50 2480262;\
    -14251263097205 -52 2480261;2101186235823 -47 2480260;-4942884089223 -51 2480203;138933210\
    511 -49 2480200;-20381024414363 -52 2480198;-14868472863509 -51 2480196;-7256586824033 -5\
    0 2480194;15025421399961 -52 2480171;7546267432343 -50 2480168;-20651850873901 -50 2480166\
    \x3b-5375512614497 -51 2480164;24667161968511 -52 2480162;755848748757 -48 2480161;1434900\
    63133 -48 2477323;234387735923413 -52 2477320;15262046924255 -51 2477256;-371176193433 -4\
    8 2477254;147357777783967 -50 2477192;45856453313929 -50 2477190;198877141280719 -51 24771\
    89;-9532058209441 -50 2477188;11921741774073 -51 2477067;97496924831911 -51 2477064;-70383\
    7737663 -48 2477062;146244340753219 -51 2477060;1409152578649 -50 2477057;24706388234063 -\
    50 2477056;-7362981152745 -48 1031337;190232656631833 -52 1031333;-18548934495103 -49 1031\
    209;-32605042451115 -51 1031207;-16651974955399 -50 1031206;9539217714797 -48 1031205;3860\
    2437787499 -50 1031202;30085058956131 -50 1031201;14517350269095 -51 1031173;129799556076\
    5 -51 1031169;27444269497699 -52 1031168;-19155271146747 -51 515336;40812567126755 -51 515\
    272;-1204261740247 -51 515271;24478926696235 -51 515270;30936127609187 -50 515208;70289839\
    566147 -51 515206;-2663629813501 -48 515205;-10491160687559 -51 515204;18210594244931 -51 \
    515112;-5286671859 -40 515111;-18637741100235 -51 515110;47185950026221 -51 515108;-455526\
    0122809 -51 515106;706833380815 -50 515105;25673035721119 -51 515080;1722087046209 -48 515\
    078;-10978971795831 -51 515076;44477699685819 -51 515073;68793735495 -49 515072;2967247283\
    8011 -51 511111;1092026746719 -49 511109;20619031731317 -49 511108;-36824550977 -50 511015\
    \x3b-110684749671 -46 511014;14852166677679 -50 511012;-33588524735273 -51 511009;14953555\
    654207 -51 510980;-15657749034465 -51 510977;5849241820143 -51 510976;239444682525815 -52 \
    257255;-360108091515 -46 257223;33377591416533 -51 257222;-3568801055065 -49 257127;-18954\
    711821571 -51 257126;102440478074631 -52 257124;47855019292467 -50 257123;-265164158781 -4\
    5 257063;2579876350289 -50 257062;-9804286928429 -49 257059;74291283614713 -52 257057;-314\
    73517587861 -51 257031;4322850083035 -49 257030;-1083290390881 -50 257027;109069108365 -4\
    6 257025;59923928961657 -52 257024;170870710195 -47 27025719343186432;773124872959 -49 270\
    25719343185984;-33155000779407 -52 27025719343185921;1303520980533 -48 27025719343185920;7\
    841770835483 -52 27025719338995712;13938311937085 -52 27025719338992128;-961482962409 -50 \
    27025719338991680;-297902921829 -51 27025719338991624;14254749730177 -52 27025719338991617\
    \x3b-9948740843455 -51 27025719338991616;5794998707109 -52 27025719208972288;27687741829 -\
    52 27025719208968704;-6488949604191 -50 27025719208968256;2111008310123 -50 27025719208968\
    200;7822018861263 -52 27025719208968193;8773395100731 -52 27025719208968192;-2408583106721\
    9 -52 27025719206871552;-6269214342523 -52 27025719206871104;435047812093 -51 270257192068\
    71041;-7148430148665 -51 27025719206871040;-148146702445 -50 27025719204777984;96354009117\
    83 -52 27025719204774400;16274837908567 -51 27025719204773952;-3088105411469 -50 270257192\
    04773896;127233108571 -48 27025719204773889;-2520703785393 -49 27025719204773888;-76943131\
    86979 -52 27025719200583680;-23623819529969 -52 27025719200580096;-313610392693 -49 270257\
    19200579648;13105203955959 -52 27025719200579592;706102176167 -49 27025719200579585;-22539\
    04632243 -51 27025719200579584;-12374241218509 -52 27025719137669120;-1646343008803 -52 27\
    025719137665536;4799327279973 -50 27025719137665088;1744258357763 -52 27025719137665032;-1\
    1375082164459 -52 27025719137665025;-129494083851 -49 27025719137665024;523592123571 -52 2\
    7025719133474816;-18546608775657 -52 27025719133471232;-1131019323447 -52 2702571913347078\
    4;4004076088939 -51 27025719133470728;1370621277221 -52 27025719133470721;-10736852498195 \
    -51 27025719133470720;-3119809792381 -49 27025719131374080;-55812901417 -50 27025719131373\
    632;2054252149197 -52 27025719131373569;10426001409645 -52 27025719131373568;-146023039111\
    7 -51 27025719007645696;-4526664231779 -52 27025719007642112;10005807511679 -52 2702571900\
    7641664"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 4651).take 444) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows.drop 43).take 444
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 43 444 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 11129).take 322) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows).drop 377).take
        322 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 377 322 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 766
    (certificateNumeral% "176413386417277881163035785008705425137241478497524661752763733660337\
    7645554680747560676594189474934440354592268357841165743368675990502983322009204251792971\
    4647698863496992855015917841397834224432195829220899462941627142448405918403496323908928\
    9621837597637927589664242350569109494453004803138033996704416")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 4651).take 444)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 11129).take 322) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice025



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-4692535013281 -52 27025719007641608;\
    -5053448897655 -52 27025719007641601;16143446894187 -52 27025719007641600;-7733781042659 -\
    52 27025719005548544;-8887896760089 -50 27025719005544960;15873352295379 -52 2702571900554\
    4512;-21416664305 -44 27025719005544456;182647791341 -48 27025719005544449;-5021830225691 \
    -50 27025719005544448;-11321756013 -46 27025719003451392;1955420146427 -51 270257190034478\
    08;6676433341379 -50 27025719003447360;-904078186969 -51 27025719003447304;-1237254128599\
    3 -52 27025719003447297;24453483567617 -52 27025719003447296;356336011203 -51 270257189992\
    57088;-4873447409901 -52 27025718999253504;123419068601 -50 27025718999253056;11465762948\
    9 -48 27025718999253000;-1539255819091 -52 27025718999252993;-24503893230741 -52 270257189\
    99252992;-5908278243197 -52 27025718997159936;-7257354004231 -52 27025718997156352;2744076\
    758769 -52 27025718997155904;-3797323201649 -51 27025718997155848;3901584696341 -52 270257\
    18997155841;-21864233465611 -51 27025718997155840;5903257913909 -52 27025718936342528;-143\
    6931348859 -50 27025718936338944;6589383149451 -51 27025718936338496;-14728269575223 -52 2\
    7025718936338440;-109506263001 -49 27025718936338433;20405910086899 -52 27025718936338432;\
    -24188251491253 -52 27025718932148224;1502193858163 -51 27025718932144640;4720636785509 -5\
    0 27025718932144192;431785243849 -51 27025718932144136;196203101545 -48 27025718932144129;\
    -1008453077239 -51 27025718932144128;-19080582294209 -52 27025718930047488;-3149914995755 \
    -50 27025718930047040;-52248209477 -47 27025718930046977;-6872510100463 -51 27025718930046\
    976;29151293265979 -52 27025718806319104;131874112709 -52 27025718806315520;3831821362201 \
    -52 27025718806315072;-5496467129183 -50 27025718806315016;-671549882965 -52 2702571880631\
    5009;591763806233 -51 27025718806315008;-3442197054157 -51 27025718804221952;-52914288689\
    7 -51 27025718804218368;3377207554959 -51 27025718804217920;-140058620971 -52 270257188042\
    17864;-10974464154079 -52 27025718804217857;-3043974868613 -50 27025718804217856;-23424918\
    88733 -51 27025718802124800;4044977689717 -52 27025718802121216;-1270678203517 -50 2702571\
    8802120768;-669001550695 -51 27025718802120712;6655686669285 -51 27025718802120705;1038907\
    3838083 -52 27025718802120704;-1659203153027 -50 27025718797930496;270098067491 -47 270257\
    18797926912;-1118408031237 -52 27025718797926464;303068819935 -47 27025718797926408;294350\
    008771 -48 27025718797926401;-1141766888127 -49 27025718797926400;-19144015228583 -52 2702\
    5718795833344;2490761452905 -51 27025718795829760;-1319232158577 -50 27025718795829312;-26\
    01115770641 -52 27025718795829256;1416207935945 -52 27025718795829249;-267908441921 -51 27\
    025718795829248;88855027113 -46 27025715182440448;2468438665001 -52 27025715182436864;1087\
    5100726031 -52 27025715182436416;3790938922065 -52 27025715182436360;1036224593659 -49 270\
    25715182436353;-427855786417 -49 27025715182436352;-30259526379569 -52 27025715115331584;-\
    19622704548475 -52 27025715115328000;14796802371757 -52 27025715115327552;-3272439441237 -\
    49 27025715115327496;2283515197297 -52 27025715115327489;3094231516715 -49 270257151153274\
    88;3495431065465 -51 27025715113234432;-4387432654101 -52 27025715113230848;3081157504141 \
    -52 27025715113230400;-8953748297641 -52 27025715113230344;-1676760143115 -51 270257151132\
    30337;-636227376405 -52 27025715113230336;7462433327173 -52 27025715048222720;-95310107926\
    89 -52 27025715048219136;18570670144241 -52 27025715048218688;-3922262602581 -52 270257150\
    48218632;-14617895321681 -51 27025715048218625;31820860339753 -51 27025715048218624;-48876\
    1340081 -51 27025715046125568;-21076629126295 -52 27025715046121984;2927802653355 -52 2702\
    5715046121536;-2368151124789 -51 27025715046121480;11589202139639 -52 27025715046121473;-6\
    6919440306411 -52 27025715046121472;45051898419 -48 27025715044028416;-7157860929217 -52 2\
    7025715044024832;-12667754016581 -52 27025715044024384;-12272352944053 -52 270257150440243\
    28;3898613853645 -52 27025715044024321;-21155028798047 -52 27025715044024320;-136897140952\
    97 -52 27025714914004992;-11318269895929 -52 27025714914001408;-7857846439721 -51 27025714\
    914000960;1976106408029 -52 27025714914000904;-15800907142115 -51 27025714914000897;-28221\
    512775405 -50 27025714914000896;-376914484193 -50 27025714911907840;5749851370425 -52 2702\
    5714911904256;873875024501 -52 27025714911903808;9137138213119 -52 27025714911903752;58245\
    873881 -49 27025714911903745;11107988716791 -51 27025714911903744;480180492535 -52 2702571\
    4909810688;-4500901895421 -51 27025714909807104;-2399628752595 -52 27025714909806656;43157\
    30046733 -50 27025714909806600;-2387990987965 -52 27025714909806593;4918717321119 -52 2702\
    5714909806592;-23873896371903 -52 27025714905616384;16907223481739 -52 27025714905612800;-\
    577033680437 -50 27025714905612352;149973354921 -47 27025714905612296;445305302931 -48 270\
    25714905612289;10414322881057 -52 27025714905612288;-6812205108369 -52 27025714846896128;1\
    5175635622457 -52 27025714846892544;-517650261021 -49 27025714846892096;-2631318040799 -5\
    1 27025714846892040;-7344500902013 -52 27025714846892033;-58449183962539 -52 2702571484689\
    2032;-3001135033865 -50 27025714844798976;16957886625603 -51 27025714844795392;68765069100\
    53 -52 27025714844794944;-5298037002585 -52 27025714844794888;-11161812704973 -52 27025714\
    844794881;22311460285885 -51 27025714844794880;9026108138675 -52 27025714842701824;-550326\
    0998965 -51 27025714842698240;13280177355331 -51 27025714842697792;11480318700131 -52 2702\
    5714842697736;2303794600493 -49 27025714842697729;11542608233823 -52 27025714842697728;-15\
    07754260207 -49 27025714838507520;-3836585428205 -52 27025714838503936;133118196009 -51 27\
    025714838503488;-1692858292495 -50 27025714838503432;20399888419827 -52 27025714838503425;\
    44511388927085 -52 27025714838503424;-4105946166357 -50 27025714836410368;-1953678905973 -\
    52 27025714836406784;-6028690355253 -52 27025714836406336;3125875096577 -51 27025714836406\
    280;-89057651805 -51 27025714836406273;-21102020729637 -52 27025714836406272;2396981200619\
    5 -52 27025714779787264;4159470048647 -52 27025714779783680;20842108923651 -52 27025714779\
    783232;-10707757642435 -52 27025714779783176;16896958074767 -52 27025714779783169;84043126\
    01299 -50 27025714779783168;-16105680659835 -52 27025714777690112;-3609125183123 -51 27025\
    714777686528;7985867881327 -51 27025714777686080;-1511379102759 -52 27025714777686024;5785\
    495339703 -52 27025714777686017;-20979150622347 -51 27025714777686016;-1916307226341 -52 2\
    7025714775592960;4726590027093 -51 27025714775589376;-1602573145101 -52 27025714775588928;\
    6865311828685 -52 27025714775588872;-13723215411181 -52 27025714775588865;19962567562283 -\
    52 27025714775588864;-6206349726759 -51 27025714771398656;2695067618523 -51 27025714771395\
    072;3651619153365 -50 27025714771394624;504008749487 -52 27025714771394568;1442229703231 -\
    52 27025714771394561;-34595724688763 -52 27025714771394560;-182865830781 -49 2702571476930\
    1504;-330517912971 -46 27025714769297920;-9927119923333 -52 27025714769297472;87928281854\
    7 -50 27025714769297416;-4477131380663 -52 27025714769297409;-15124835830015 -52 270257147\
    69297408;6176388747003 -51 27025714712678400;9875848041425 -52 27025714712674816;682749527\
    1961 -52 27025714712674368;-10099412802203 -52 27025714712674312;-21004372765015 -51 27025\
    714712674305;-58842795040243 -52 27025714712674304;-1080269065041 -48 27025714710581248;15\
    525466199359 -52 27025714710577664;-1464919631973 -51 27025714710577216;-10165942509951 -5\
    2 27025714710577160;7649741247631 -52 27025714710577153;-5650451971665 -51 270257147105771\
    52;-5967361165157 -50 27025714708484096;-1523381638803 -49 27025714708480512;-211451287216\
    59 -52 27025714708480064;11726752395713 -52 27025714708480008;22556738723461 -52 270257147\
    08480001;3992700600447 -49 27025714708480000;-2693967952383 -51 27025714704289792;38398355\
    718951 -52 27025714704286208;-2306971099063 -51 27025714704285760;-137992968845 -50 270257\
    14704285704;-2132485337085 -51 27025714704285697;-6248117426043 -51 27025714704285696;1102\
    1896850275 -52 27025714702192640;-14338564369 -51 27025714702189056;4459254083409 -50 2702\
    5714702188608;-2180122806343 -51 27025714702188552;-2913343724173 -52 27025714702188545;26\
    61722786875 -52 27025714702188544;-291666422979 -51 27025714645569536;5098985681821 -51 27\
    025714645565952;766123589995 -50 27025714645565504;2205354944145 -51 27025714645565448;347\
    844159 -46 27025714645565441;-12801332642665 -50 27025714645565440;-8119924042879 -52 2702\
    5714643472384;3584378332099 -52 27025714643468800;7358394202653 -52 27025714643468352;1450\
    762717379 -51 27025714643468296;8211633291985 -52 27025714643468289;3292280280009 -51 2702\
    5714643468288;-463511603029 -52 27025714641375232;-2628298870823 -52 27025714641371648;465\
    4775237941 -51 27025714641371200;1750894762791 -50 27025714641371144;-1081203708405 -50 27\
    025714641371137;9551231148277 -50 27025714641371136;16149868219431 -52 27025714637180928;1\
    290256287041 -48 27025714637177344;2674513419303 -52 27025714637176896;-611122430669 -50 2\
    7025714637176840;-1015817935699 -49 27025714637176833;1302034406313 -50 27025714637176832;\
    -2999814851047 -52 27025714635083776;-23054114493547 -52 27025714635080192;-431010619031 -\
    48 27025714635079744;-6702212705575 -52 27025714635079688;563456145009 -50 270257146350796\
    81;366689122433 -47 27025714635079680;-5730028864345 -52 27025714511351808;-3784607068161 \
    -52 27025714511348224;1641567633015 -51 27025714511347776;-3467504469777 -51 2702571451134\
    7720;6593555973461 -52 27025714511347713;-40999856980111 -52 27025714511347712;-5555176088\
    207 -51 27025714509254656;334977338115 -52 27025714509251072;13603697199123 -52 2702571450\
    9250624;-4850283735327 -51 27025714509250568;-1503891260235 -52 27025714509250561;-3247894\
    6110583 -52 27025714509250560;1178884763003 -49 27025714507157504;-106338529389 -47 270257\
    14507153920;-11447401563019 -52 27025714507153472;-2088035582077 -50 27025714507153416;567\
    1481436987 -50 27025714507153409;5369255333753 -49 27025714507153408;-10622053500225 -52 2\
    7025714502963200;-2025171107507 -52 27025714502959616;-8013585534179 -51 27025714502959168\
    \x3b-555445492197 -52 27025714502959112;16926347953491 -52 27025714502959105;3401118049174\
    9 -52 27025714502959104;477516680229 -48 27025714500866048;-4424650947015 -51 270257145008\
    62464;363084161159 -52 27025714500862016;-3304454971561 -51 27025714500861960;116216899532\
    43 -52 27025714500861953;-7068638723607 -52 27025714500861952;30489078664839 -51 270257129\
    00735488;-53175566953015 -52 27025712900735040;14924792568117 -51 27025712900734977;-72787\
    89416343 -48 27025712900734976;-2609129459223 -52 27025712896544768;16466493135391 -52 270\
    25712896541184;88323346257 -48 27025712896540736;10157073845009 -52 27025712896540680;-546\
    1995289011 -52 27025712896540673;116288996836165 -51 27025712896540672;74713518713845 -52 \
    27025712766521344;-80430139335965 -52 27025712766517760;-13902485440411 -50 27025712766517\
    312;31007183913381 -52 27025712766517256;22178014480327 -51 27025712766517249;852347608568\
    45 -52 27025712766517248;-11123348821767 -50 27025712764420608;3964006193251 -52 270257127\
    64420160;2708193447219 -52 27025712764420097;-20454664682225 -51 27025712764420096;-659285\
    89984077 -52 27025712762327040;23093092142065 -52 27025712762323456;2121286084611 -49 2702\
    5712762323008;-48080627363371 -52 27025712762322952;10730724214901 -51 27025712762322945;-\
    10018655733481 -52 27025712762322944;-7617661519867 -51 27025712758132736;-15083543692621 \
    -52 27025712758129152;-2151215487785 -51 27025712758128704;-4783072965751 -50 270257127581\
    28648;2243145555731 -52 27025712758128641;13455388666739 -52 27025712758128640;-2407049579\
    665 -52 27025712695218176;4302356424917 -50 27025712695214592;-15310407124009 -51 27025712\
    695214144;4170050194217 -52 27025712695214088;99680595609739 -52 27025712695214081;-474964\
    75312529 -52 27025712695214080;-21610385957215 -52 27025712691023872;-2297580847995 -51 27\
    025712691020288;-23878145491981 -51 27025712691019840;-4936917027897 -50 27025712691019784\
    \x3b2768943162581 -50 27025712691019777;-4709565946375 -52 27025712691019776;-217861151414\
    85 -52 27025712688923136;-3842511433025 -51 27025712688922688;362754879503 -48 27025712688\
    922625;-4228906371089 -49 27025712688922624;-13926696767933 -52 27025712565194752;11128343\
    253847 -51 27025712565191168;-48714598143163 -51 27025712565190720;55057281962099 -52 2702\
    5712565190664;-10474836576071 -51 27025712565190657;-2675951591591 -48 27025712565190656;1\
    1917861578305 -51 27025712563097600;49692400033687 -52 27025712563094016;-5093298885419 -5\
    1 27025712563093568;11971750232551 -52 27025712563093512;9102555171873 -52 270257125630935\
    05;-390562364505 -52 27025712563093504;962747377665 -48 27025712561000448;790050426025 -4\
    7 27025712560996864;26601203916409 -52 27025712560996416;-24924072392881 -52 2702571256099\
    6360;-3433895927049 -49 27025712560996353;10792642734743 -49 27025712560996352;-4529095221\
    007 -50 27025712556806144;-4043112662199 -49 27025712556802560;3723780679149 -52 270257125\
    56802112;-6407849576949 -52 27025712556802056;4188877360681 -52 27025712556802049;-2699480\
    8888895 -51 27025712556802048;-5312247694459 -52 27025712554708992;5700606290611 -52 27025\
    712554705408;5206059487963 -52 27025712554704960;16755810844393 -52 27025712554704904;-249\
    5896784441 -52 27025712554704897;-12043957434959 -51 27025712554704896;38625818782945 -52 \
    27025712493891584;-18001951251871 -52 27025712493888000;-1653731750757 -48 270257124938875\
    52;-20522100258327 -52 27025712493887496;35654317419795 -51 27025712493887489;159010432338\
    3 -51 27025712493887488;-13021247801157 -52 27025712489697280;-21172282040627 -52 27025712\
    489693696;-9848044975373 -50 27025712489693248;-10145454505295 -52 27025712489693192;22990\
    756355369 -52 27025712489693185;9279644312131 -51 27025712489693184;280925285513 -49 27025\
    712487596544;-2710655924485 -51 27025712487596096;1672142865629 -50 27025712487596033;-222\
    99467095695 -51 27025712487596032;-2125011802143 -48 27025710417711104;-4274320888485 -50 \
    27025710417707520;-361570062225 -48 27025710417707016;-771523892483 -48 27025710417707009;\
    -20600440284017 -51 27025710417707008;-30352295387291 -52 27025710413545472;2134462328345\
    1 -52 27025710413516800;24443567294103 -52 27025710413513216;18343125810831 -52 2702571041\
    3512768;-7781226797843 -51 27025710413512712;36205470939357 -52 27025710413512705;49638855\
    84133 -49 27025710413512704;-15416714007391 -51 27025710409322496;261715102453 -52 2702571\
    0409318912;-4170536897265 -48 27025710409318408;-18604715069573 -52 27025710409318401;-534\
    60943285087 -52 27025710409318400;559216093939 -51 27025710405156864;7179368285921 -51 270\
    25710405124608;4095991295773 -50 27025710405124160;-22264478140129 -52 27025710405124097;-\
    5730363701735 -50 27025710405124096;-1617787952789 -51 27025710403059712;11091593452255 -5\
    2 27025710403031040;-21538655725419 -52 27025710403027456;416696160907 -49 270257104030270\
    08;15457623835767 -52 27025710403026952;-12031243106919 -52 27025710403026945;459916542052\
    79 -51 27025710403026944;4920148700037 -51 27025710214316032;-5801620159997 -51 2702571021\
    4287360;-9876123923357 -52 27025710214283776;-1903546384863 -50 27025710214283328;21536874\
    774785 -52 27025710214283272;-4469925432287 -51 27025710214283265;-8013170281015 -52 27025\
    710214283264;36812818682119 -52 27025710203830272;-1331634903889 -50 27025710203801600;587\
    2417388703 -52 27025710203798016;-46447657979 -50 27025710203797568;8424807116825 -52 2702\
    5710203797512;-889118439279 -49 27025710203797505;53477130775583 -51 27025710203797504;-79\
    5173173679 -52 27025710201733120;-4682537635815 -52 27025710201704448;-392174610565 -47 27\
    025710201700864;2022662031671 -52 27025710201700416;15017363919757 -52 27025710201700360;5\
    342700794917 -50 27025710201700353;-5314917489313 -51 27025710201700352;-7227124457753 -5\
    2 27025710197538816;-3659471388327 -52 27025710197506560;-3404486280529 -51 27025710197506\
    112;-10352437975 -41 27025710197506049;-44073759152907 -52 27025710197506048;256638716697\
    1 -52 27025710195412992;1086979430891 -50 27025710195408904;-2059510839911 -50 27025710195\
    408897;13751990283639 -51 27025710195408896;8280917255905 -51 27025642033807360;5206810596\
    83 -52 27025642033775104;76405361067 -51 27025642033774656;7529058117933 -51 2702564203377\
    4593;13923763617323 -52 27025642033774592;648212496389 -52 27025642029613056;-16305922894\
    7 -50 27025642029584384;635566288671 -52 27025642029580352;5726540933045 -52 2702564202958\
    0296;474267301007 -51 27025642029580289;49023799449457 -52 27025642029580288;2519312333255\
    9 -52 27025641899589632;18968251400531 -52 27025641899560960;10997575773503 -51 2702564189\
    9557376;-3202340696179 -52 27025641899556928;3021456150245 -52 27025641899556872;841351328\
    4711 -52 27025641899556865;39883810531533 -52 27025641899556864;-9414050647839 -52 2702564\
    1897492480;-24762952533367 -52 27025641897460224;1793480404073 -50 27025641897459776;19867\
    510617483 -52 27025641897459713;-4262239434839 -52 27025641897459712;11351434280841 -52 27\
    025641895395328;6330806906673 -52 27025641895366656;-2933700691349 -49 27025641895362624;6\
    169537687663 -51 27025641895362568;42428044298739 -52 27025641895362561;-2795089327101 -5\
    1 27025641895362560;-10771447618709 -52 27025641891201024"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-9535255508727 -51 2702564189117\
    2352;-2225487662995 -52 27025641891168320;11779122833867 -52 27025641891168264;-4786027523\
    961 -51 27025641891168257;-17177850773029 -52 27025641891168256;-1711280643205 -52 2702564\
    1698263040;-2210911428729 -51 27025641698234368;-7039862195907 -52 27025641698230784;12901\
    12431215 -51 27025641698230336;-31261942631617 -52 27025641698230280;-9189011366079 -52 27\
    025641698230273;-34610996546663 -51 27025641698230272;-5658841574623 -50 27025641696165888\
    \x3b1603204225911 -50 27025641696137216;-9462290063249 -52 27025641696133632;-114736302513\
    29 -52 27025641696133184;-14435221231285 -52 27025641696133128;-2298474087947 -50 27025641\
    696133121;-6807345419067 -50 27025641696133120;402850653799 -52 27025641694068736;-4424864\
    411639 -52 27025641694040064;19320642237 -51 27025641694036480;31967949330035 -52 27025641\
    694036032;12665335864857 -52 27025641694035976;19720647465243 -52 27025641694035969;-29982\
    268083809 -51 27025641694035968;9456275843709 -52 27025641689874432;-1861567464749 -51 270\
    25641689845760;-7084127944829 -52 27025641689842176;-24486180019731 -52 27025641689841728;\
    -46028038884321 -52 27025641689841672;6285969139643 -49 27025641689841665;22058864342633 -\
    52 27025641689841664;-5021547183591 -51 27025641685680128;10181862445011 -51 2702564168564\
    7872;10552464451219 -52 27025641685647424;-1135393800041 -50 27025641685647361;-1579437517\
    0165 -52 27025641685647360;-4000942349775 -51 27025641683582976;-1932957150993 -50 2702564\
    1683554304;-1985256055027 -51 27025641683550720;22352678525635 -52 27025641683550272;50165\
    98552445 -51 27025641683550216;-10250660580021 -52 27025641683550209;-5098236667337 -51 27\
    025641683550208;-1365537054551 -51 27025641496936448"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 5095).take 366) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows).drop 487).take
        366 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 487 366 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 11451).take 179) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows.drop 187).take 179
        := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 187 179 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 545
    (certificateNumeral% "719818095040409455604653627517575469788297634963824978775151170754843\
    3487771894871147531625220272772112676976065564173542354743446232503209997325263853268084\
    1998748017099300400095022272814620455757104413841170388660308509644055319815595260096193\
    57511788976689568361309919388811323256267872185796935947407365")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 5095).take 366)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 11451).take 179) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice026



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-4508432894183 -52 27025641496907776;\
    7865530203885 -52 27025641496904192;-3628563484295 -51 27025641496903744;-6095266970337 -5\
    1 27025641496903688;5057356072389 -50 27025641496903681;-2542674056231 -51 270256414969036\
    80;24659052198989 -52 27025641494839296;1765852741427 -51 27025641494810624;-856451107569\
    7 -52 27025641494807040;-26238777893183 -52 27025641494806592;11320537736399 -52 270256414\
    94806536;2131619201699 -50 27025641494806529;12815504947365 -50 27025641494806528;12164992\
    782051 -52 27025641492742144;-7830998674115 -51 27025641492713472;-1249647497701 -51 27025\
    641492709440;-19334049001139 -52 27025641492709384;215631654485 -48 27025641492709377;-324\
    35322181803 -52 27025641492709376;9784746769705 -52 27025641488547840;-16948408415735 -51 \
    27025641488519168;3956887709837 -52 27025641488515136;1789497199151 -50 27025641488515080;\
    -6066278512017 -51 27025641488515073;30006762422837 -51 27025641488515072;882702761213 -4\
    7 27025641484353536;-4841369003095 -52 27025641484324864;3990564718547 -51 270256414843212\
    80;19391301241533 -52 27025641484320832;-2395912093479 -50 27025641484320776;-108782591310\
    59 -52 27025641484320769;-29396455604625 -52 27025641484320768;-15468867161107 -52 2702564\
    1482256384;1747919387417 -51 27025641482227712;-1047528431611 -52 27025641482224128;-21130\
    886168603 -52 27025641482223680;572472948223 -52 27025641482223624;-7313145639365 -52 2702\
    5641482223617;-41072287487659 -51 27025641482223616;-3460025208033 -51 27025641478062080;-\
    3996388519161 -52 27025641478029824;2411090081273 -52 27025641478029376;-14342079434201 -5\
    2 27025641478029313;15783651132409 -52 27025641478029312;6859832077797 -51 270256414759649\
    28;2680565157247 -50 27025641475936256;2223448442799 -51 27025641475932224;2224194576309 -\
    52 27025641475932168;10673716368537 -52 27025641475932161;1495231686565 -48 27025641475932\
    160;7911609028389 -52 27025637470404608;38009577951 -49 27025637470375936;-16431612935791 \
    -52 27025637470371904;-7768649149329 -51 27025637470371848;4431188418721 -52 2702563747037\
    1841;49496786426341 -51 27025637470371840;7825851928359 -50 27025637468307456;311454592813\
    9 -50 27025637468278784;10118388416533 -52 27025637468274752;10294475905233 -52 2702563746\
    8274696;-11283856438451 -52 27025637468274689;126422473193817 -52 27025637468274688;990104\
    7986425 -52 27025637466181632;6360974885319 -50 27025637466177544;966726643333 -49 2702563\
    7466177537;362976699163 -51 27025637466177536;23427416871633 -52 27025637457821696;-318681\
    7582889 -52 27025637457793024;5347979401735 -51 27025637457788992;-3742819339301 -50 27025\
    637457788936;4512779925937 -50 27025637457788929;-4139799615795 -52 27025637457788928;-141\
    79213258623 -51 27025637403295744;-4775820227243 -52 27025637403267072;-16843818147061 -5\
    2 27025637403263040;-2453198765725 -48 27025637403262984;7837653578415 -52 270256374032629\
    77;-39673205327817 -52 27025637403262976;-46853484413359 -52 27025637401198592;-1359385211\
    9267 -52 27025637401169920;6712826953151 -52 27025637401165888;1249372429227 -49 270256374\
    01165832;-19450009205865 -51 27025637401165825;-91304276659583 -52 27025637401165824;61686\
    83887733 -50 27025637399101440;518166849753 -47 27025637399072768;6184490621121 -51 270256\
    37399068736;-4311862770483 -52 27025637399068680;-27365414184609 -52 27025637399068673;729\
    86747934377 -52 27025637399068672;-22361351017181 -52 27025637394878464;9098347447039 -51 \
    27025637394874376;-20798503925861 -50 27025637394874369;-54207066950273 -52 27025637394874\
    368;-16432586226569 -52 27025637390712832;520091010223 -47 27025637390684160;-20776208349\
    5 -47 27025637390680128;-10896598987317 -50 27025637390680072;6891099656355 -51 2702563739\
    0680065;52859925549115 -52 27025637390680064;-10122603992305 -51 27025637388615680;3113562\
    77327 -49 27025637388587008;-13505847056747 -52 27025637388582976;-7196783358565 -50 27025\
    637388582920;9330789394145 -50 27025637388582913;28233529398925 -52 27025637388582912;3088\
    086829971 -50 27025637199872000;-2254432266057 -52 27025637199843328;-252694612777 -51 270\
    25637199839296;4725332247183 -50 27025637199839240;508010821297 -52 27025637199839233;6682\
    7369728719 -51 27025637199839232;17749557404425 -52 27025637189386240;-38009291282145 -52 \
    27025637189357568;889994275665 -52 27025637189353536;8982991500331 -52 27025637189353480;-\
    34961422827701 -52 27025637189353473;52877166439887 -52 27025637189353472;-1975950103819 -\
    50 27025637187289088;50041889027801 -52 27025637187260416;29951964659559 -52 2702563718725\
    6384;-6161668307705 -50 27025637187256328;-14820615633923 -51 27025637187256321;6389430602\
    7103 -52 27025637187256320;3321389517499 -49 27025637180968960;10503471639987 -52 27025637\
    180964872;-4081360586329 -52 27025637180964865;21549755985047 -52 27025637180964864;159736\
    2276139 -50 27025427218333696;-4064001572921 -52 27025427218301440;-7015597275921 -51 2702\
    5427218300992;2908183805987 -52 27025427218300936;-2651852506363 -51 27025427218300929;-34\
    78877664709 -49 27025427218300928;3866491427257 -50 27025427212042240;983973351533 -50 270\
    25427212013568;3519983840827 -49 27025427212009536;9204001516865 -52 27025427212009480;222\
    82101463555 -52 27025427212009473;19488190638831 -51 27025427212009472;5271431287571 -51 2\
    7025427151224832;-5605146802263 -51 27025427151196160;-1387923665451 -50 27025427151192576\
    \x3b1367011952663 -49 27025427151192128;-2292032406215 -50 27025427151192072;-359060459713\
    5 -48 27025427151192065;-9819142516607 -50 27025427151192064;-24732479338207 -52 270254271\
    49127680;-12726301795225 -52 27025427149095424;-2106325573961 -52 27025427149094976;521363\
    253261 -49 27025427149094920;2389062937353 -49 27025427149094913;-12198323909657 -52 27025\
    427149094912;-5305681715575 -52 27025427144933376;35442240544773 -52 27025427144904704;-56\
    55290845463 -51 27025427144900672;11567241477403 -52 27025427144900616;-381701171569 -52 2\
    7025427144900609;-100367181308439 -52 27025427144900608;-6446301979923 -52 270254271428362\
    24;22514072848047 -52 27025427142807552;7812950352465 -52 27025427142803520;-445123277101\
    3 -50 27025427142803464;3957238452771 -50 27025427142803457;3573415980555 -50 270254271428\
    03456;-8554966005353 -52 27025427077824512;4041682484211 -51 27025427077795840;12949525355\
    063 -52 27025427077791808;1573439893561 -52 27025427077791752;1756497177423 -51 2702542707\
    7791745;7870713445307 -51 27025427077791744;2670488127625 -51 27025427075727360;2356366207\
    463 -51 27025427075698688;7105043522891 -52 27025427075694656;-14640767436541 -52 27025427\
    075694600;464725581713 -50 27025427075694593;22023153608209 -52 27025427075694592;-1911555\
    948201 -51 27025427010715648;-16918568989571 -52 27025427010686976;-3412557163379 -52 2702\
    5427010683392;439738217055 -49 27025427010682944;707303214087 -52 27025427010682888;-18900\
    1962979 -45 27025427010682881;26566582919913 -50 27025427010682880;13503489997535 -51 2702\
    5427008618496;13161162648571 -52 27025427008589824;-15589653905411 -52 27025427008586240;2\
    3551238319815 -52 27025427008585792;-2337974830119 -51 27025427008585736;-31100202999661 -\
    52 27025427008585729;176884751686627 -52 27025427008585728;-22864428103965 -52 27025427006\
    521344;-16717508676845 -52 27025427006489088;-1317943654833 -51 27025427006488640;-4390146\
    888845 -51 27025427006488584;-4500247867631 -51 27025427006488577;-29427656395287 -52 2702\
    5427006488576;-17717999261789 -52 27025427004424192;-19162941825543 -51 27025427004391936;\
    14499341589337 -52 27025427004391488;250312887953 -49 27025427004391432;13786074032795 -5\
    1 27025427004391425;-81703376761565 -52 27025427004391424;-13080911237109 -50 270254268764\
    97920;11793698645845 -52 27025426876469248;1721287672199 -52 27025426876465664;22926451349\
    9 -47 27025426876465216;120857138707 -44 27025426876465160;-853604740553 -47 2702542687646\
    5153;-22429813364001 -52 27025426876465152;-38771329038385 -52 27025426874400768;230212702\
    79645 -52 27025426874372096;22911296720325 -52 27025426874368512;9546011024121 -51 2702542\
    6874368064;-14121234077083 -52 27025426874368008;9495308559451 -52 27025426874368001;14688\
    923066311 -52 27025426874368000;1994805314521 -51 27025426872303616;40781718991 -46 270254\
    26872271360;-436840174271 -51 27025426872270912;-2815375113241 -52 27025426872270856;35729\
    37255247 -51 27025426872270849;28692727346235 -52 27025426872270848;-13459055217865 -52 27\
    025426870206464;-6657614725465 -50 27025426870174208;1186099969163 -47 27025426870173760;1\
    089803033563 -48 27025426870173704;-16008093534949 -51 27025426870173697;44034920684251 -5\
    2 27025426870173696;3041315492781 -50 27025426866012160;257348360419 -46 27025426865979904\
    \x3b16288509382299 -52 27025426865979456;-5597294010249 -51 27025426865979400;140458395004\
    5 -50 27025426865979393;18274095107823 -51 27025426865979392;-37880174190157 -52 270254267\
    48571648;9788322463869 -52 27025426748542976;12602458250839 -51 27025426748539392;81710162\
    44459 -51 27025426748538944;-7472328283067 -52 27025426748538888;13646479694829 -52 270254\
    26748538881;11125684125935 -52 27025426748538880;-370867773143 -49 27025426746474496;12877\
    83091205 -51 27025426746445824;-22223995744091 -51 27025426746442240;9338481699833 -50 270\
    25426746441792;2050475976855 -52 27025426746441736;-675671018173 -52 27025426746441729;-77\
    09725223957 -52 27025426746441728;-7798370732975 -51 27025426742280192;25870489242127 -52 \
    27025426742251520;44465391960093 -52 27025426742247488;-8877938641841 -51 2702542674224743\
    2;-996652137997 -48 27025426742247425;-139121161037 -52 27025426742247424;-26616466649071 \
    -52 27025426740183040;-28840483660051 -52 27025426740154368;4409973449709 -50 270254267401\
    50336;-8496271620989 -51 27025426740150280;-12869941300281 -52 27025426740150273;-34786283\
    38899 -52 27025426740150272;-10297450115127 -51 27025426738085888;18945613186995 -52 27025\
    426738057216;561552148661 -49 27025426738053184;3382083733775 -52 27025426738053128;983620\
    247007 -52 27025426738053121;6376350067825 -52 27025426738053120;24622971478531 -51 270254\
    26735988736;-6315085412753 -51 27025426735960064;-7369603729171 -50 27025426735956480;1169\
    9266249247 -52 27025426735956032;28572934615173 -51 27025426735955976;-5018867436749 -51 2\
    7025426735955969;22040335161427 -51 27025426735955968;37682768464873 -52 27025426731794432\
    \x3b5802774924161 -51 27025426731765760;-4494020488957 -50 27025426731762176;-442426734729\
    9 -50 27025426731761728;-2539491622097 -51 27025426731761672;-8289371947 -45 2702542673176\
    1665;679590504619 -48 27025426731761664;4812390384083 -51 27025426729697280;-664505996633\
    7 -51 27025426729665024;-2291478143391 -50 27025426729664576;-5717472563131 -50 2702542672\
    9664520;24539617458343 -52 27025426729664513;-77350545607075 -52 27025426729664512;-114931\
    18223537 -52 27025426727600128;-187992875345 -50 27025426727571456;-1376159688049 -51 2702\
    5426727567424;-2089935787417 -49 27025426727567368;5179370405981 -52 27025426727567361;-18\
    636238285765 -51 27025426727567360;17194770267085 -52 27025422923366400;45948699310483 -5\
    2 27025422923337728;-581377961493 -50 27025422923333696;15408455747439 -51 270254229233336\
    40;-31336605065325 -52 27025422923333633;-34127075735311 -52 27025422923333632;-3275446902\
    1379 -51 27025422921269248;16976134292659 -52 27025422921240576;8231698333665 -52 27025422\
    921236544;18722332645293 -51 27025422921236488;-135785632282309 -52 27025422921236481;-207\
    777100371485 -52 27025422921236480;948969729127 -48 27025422917074944;5065732983965 -51 27\
    025422917046272;33802769359973 -52 27025422917042240;-9453069156611 -51 27025422917042184;\
    -3222975806157 -49 27025422917042177;-16805286659375 -51 27025422917042176;-8268069363749 \
    -52 27025422856257536;34383342740997 -52 27025422856228864;-17046407604117 -52 27025422856\
    224832;-371778355931 -51 27025422856224776;-777889653899 -47 27025422856224769;23294903490\
    629 -51 27025422856224768;4494590608751 -52 27025422854160384;27899510710371 -51 270254228\
    54131712;-32739792421077 -52 27025422854127680;-2125395298827 -48 27025422854127624;266515\
    08885285 -52 27025422854127617;12268637847567 -48 27025422854127616;-19830624738783 -52 27\
    025422849966080;20137088341589 -52 27025422849937408;-9547352842907 -51 27025422849933376;\
    -12240374483709 -51 27025422849933320;-18061476386607 -52 27025422849933313;-1215452103572\
    1 -52 27025422849933312;-4284378948227 -50 27025422847868928;13029317799467 -51 2702542284\
    7840256;-9907406258365 -51 27025422847836224;-10291480529249 -51 27025422847836168;2022018\
    9148083 -52 27025422847836161;17520992933753 -52 27025422847836160;29111227448537 -52 2702\
    5422782857216;8935084364095 -52 27025422782828544;-19865967260877 -52 27025422782824512;83\
    81661834477 -50 27025422782824456;16290404831117 -52 27025422782824449;1059111120279 -52 2\
    7025422782824448;-19120258900245 -52 27025422780760064;6342751113859 -52 27025422780731392\
    \x3b6828007845421 -52 27025422780727360;-885379560221 -51 27025422780727304;-127994096557\
    3 -52 27025422780727297;-25668528527205 -51 27025422780727296;-33451453768793 -52 27025422\
    722039808;-7086364357701 -52 27025422722011136;29896477221199 -52 27025422722007104;292657\
    7260433 -48 27025422722007048;21866729746635 -52 27025422722007041;11190658400141 -49 2702\
    5422722007040;-30632063983355 -51 27025422719942656;-42430523781577 -52 27025422719913984;\
    38122541822771 -51 27025422719909952;10692306609165 -49 27025422719909896;19624382939971 -\
    51 27025422719909889;10110516989613 -50 27025422719909888;179430144769 -50 270254227157483\
    52;-29999810078607 -52 27025422715719680;23227569829489 -52 27025422715715648;-43788416213\
    41 -50 27025422715715592;8696419090827 -52 27025422715715585;51673049281039 -51 2702542271\
    5715584;-7700549429601 -52 27025422713651200;-1368423239323 -52 27025422713622528;13429703\
    063119 -52 27025422713618496;3495297884581 -51 27025422713618440;-54165764599819 -52 27025\
    422713618433;3287703387747 -52 27025422713618432;886313453363 -52 27025422711554048;120682\
    71127 -50 27025422711525376;8809386354811 -52 27025422711521344;-2502271799753 -48 2702542\
    2711521288;-10290706465181 -52 27025422711521281;45325304335491 -51 27025422711521280;-337\
    91887513693 -52 27025422709456896;-4840093503679 -51 27025422709428224;-20371942362969 -5\
    2 27025422709424192;4269137913155 -49 27025422709424136;3707618564095 -51 2702542270942412\
    9;-79582928817903 -52 27025422709424128;-2447460354393 -52 27025422587822080;157443254643\
    9 -51 27025422587793408;-1934027333893 -49 27025422587789376;-12053123540425 -51 270254225\
    87789320;-7324614392229 -52 27025422587789313;-75110552252991 -52 27025422587789312;-55873\
    70489887 -51 27025422585724928;14929154617693 -51 27025422585696256;-5261885360595 -52 270\
    25422585692224;-18759162275683 -51 27025422585692168;-2916218462855 -50 27025422585692161;\
    6364853369383 -49 27025422585692160;-7218566720187 -50 27025422581530624;2746777144363 -4\
    9 27025422581501952;2605052286473 -52 27025422581497920;-6714822320483 -51 270254225814978\
    64;-3519369676365 -52 27025422581497857;-72897322459443 -52 27025422581497856;-2674330751\
    5 -51 27025422579433472;5636143104569 -52 27025422579404800;30491311813803 -52 27025422579\
    400768;-18365241241 -44 27025422579400712;-2474267329415 -51 27025422579400705;24572073228\
    351 -52 27025422579400704;-7615631904407 -51 27025422577336320;11964815047337 -52 27025422\
    577307648;-9230033292773 -52 27025422577303616;-958876075213 -49 27025422577303560;-201107\
    1113737 -51 27025422577303553;-19600229253813 -51 27025422577303552;-28328424840449 -52 27\
    025422575239168;11476359635791 -51 27025422575210496;66726673704097 -52 27025422575206464;\
    -2639280771273 -51 27025422575206408;-1593599723421 -49 27025422575206401;39553774450413 -\
    52 27025422575206400;-1623237260917 -52 27025422571044864;-1129402881569 -50 2702542257101\
    6192;-173871866555 -47 27025422571012160;1565380357263 -49 27025422571012104;-150810867621\
    57 -52 27025422571012097;39380600436885 -52 27025422571012096;-28496795917775 -52 27025422\
    453604352;759551979813 -47 27025422453575680;5894360578599 -51 27025422453571648;309933526\
    4845 -50 27025422453571592;-3819297993085 -51 27025422453571585;-28880340628599 -51 270254\
    22453571584;-28854950645739 -51 27025422451507200;40655017048153 -52 27025422451478528;428\
    18063626839 -52 27025422451474496;486045772801 -51 27025422451474440;-1068366279399 -48 27\
    025422451474433;45179512799087 -52 27025422451474432;-9049994864647 -50 27025422447312896;\
    -5298919248643 -51 27025422447284224;3703195667959 -51 27025422447280192;-17056703703685 -\
    51 27025422447280136;-3191769653715 -49 27025422447280129;1500037555415 -48 27025422447280\
    128;532074952097 -48 27025422445215744;94295838513 -50 27025422445187072;-7354800653123 -5\
    2 27025422445183040;13921386472801 -51 27025422445182984;-1489986457791 -48 27025422445182\
    977;7754327765959 -49 27025422445182976;3111072620189 -52 27025422443118592;-986302255951\
    5 -51 27025422443089920;24741526796501 -52 27025422443085888;1616419279047 -51 27025422443\
    085832;12405182581757 -52 27025422443085825;-32203980866511 -51 27025422443085824;61101206\
    287355 -52 27025422441021440;-6387471664735 -52 27025422440992768;-18382807924715 -52 2702\
    5422440988736;18132338600155 -51 27025422440988680;13066905248977 -51 27025422440988673;-4\
    58124093229 -47 27025422440988672;18690885514383 -52 27025422436827136;3319521776657 -51 2\
    7025422436798464;8591905048819 -51 27025422436794432;-2650408623309 -49 27025422436794376"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "\
    -2753364392083 -52 27025422436794369;19735560497429 -52 27025422436794368;5524735162191 -4\
    9 27025422432632832;2465584507903 -50 27025422432604160;-3433933891015 -52 270254224326001\
    28;2019922981047 -49 27025422432600072;-4111635392673 -51 27025422432600065;3718502470992\
    7 -52 27025422432600064;-26303374651007 -52 27025358498856960;21825252618827 -51 270253584\
    98824704;-5242330203023 -50 27025358498824256;-6031914890177 -51 27025358498824200;-560719\
    20743341 -52 27025358498824193;-55693594915693 -52 27025358498824192;-9173294939373 -52 27\
    025358492565504;17472264162757 -51 27025358492536832;3631048110361 -51 27025358492532800;-\
    2034784853509 -47 27025358492532744;2115238090095 -50 27025358492532737;42023685857545 -5\
    2 27025358492532736;10681469077471 -51 27025358431748096;6881680286075 -51 270253584317194\
    24;-9290581198337 -52 27025358431715840;-3078162791739 -52 27025358431715392;837341535669\
    7 -51 27025358431715336;-37880710086033 -51 27025358431715329;34652686585967 -51 270253584\
    31715328;7248578055049 -52 27025358429650944;18723070686787 -52 27025358429618688;-1077754\
    9626249 -52 27025358429618240;1638784163655 -49 27025358429618184;15971603899995 -52 27025\
    358429618177;51981892017491 -52 27025358429618176;-12562962229361 -52 27025358425456640;11\
    299161115309 -52 27025358425427968;6669334374153 -52 27025358425423936;5898893772095 -51 2\
    7025358425423880;-26177360420983 -52 27025358425423873;-26346517338045 -51 270253584254238\
    72;5088935796973 -52 27025358423359488;10487773707961 -50 27025358423330816;1058409717587\
    5 -52 27025358423326784;-261423776395 -46 27025358423326728;426455533721 -47 2702535842332\
    6721;-15588747366939 -52 27025358423326720;53759673651283 -51 27025358291238912;1402060374\
    2695 -51 27025358291210240"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 5461).take 352) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows).drop 341).take
        352 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 341 352
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 11630).take 386) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows).drop 366).take
        386 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 366 386
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 738
    (certificateNumeral% "118968214785760102704438386439677850735301778722879169312518087918840\
    4763480181620972544699669723903260155660510629648908666825703567878432291379159416726016\
    2804033288442824001085075966871338020769923385599653515307676892539457721907123638499888\
    4426003237145437753489850834484008615642425121414089270756639376")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 5461).take 352)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 11630).take 386) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice027



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "10593698747517 -51 27025358291206656;\
    26462498613503 -52 27025358291206208;-5256564512489 -50 27025358291206152;2214938959125 -5\
    1 27025358291206145;229602550032979 -52 27025358291206144;14820764078901 -51 2702535828914\
    1760;-3487158276465 -52 27025358289113088;-40931982675571 -52 27025358289109504;-534880959\
    6157 -50 27025358289109056;-30068104808039 -51 27025358289109000;474738484447 -51 27025358\
    289108993;-64058776074135 -52 27025358289108992;8233441558011 -52 27025358284947456;415904\
    7979099 -48 27025358284915200;-10214643619293 -49 27025358284914752;14901497839559 -51 270\
    25358284914696;-26623401381113 -52 27025358284914689;21048100927803 -52 27025358284914688;\
    -1773146486691 -50 27025358157021184;-8564392290175 -51 27025358156992512;14114262796873 -\
    52 27025358156988928;12756874652033 -52 27025358156988480;660604643949 -49 270253581569884\
    24;21271888722189 -51 27025358156988417;-33824029026531 -52 27025358156988416;-99176542361\
    73 -52 27025358154924032;14914990353637 -51 27025358154895360;1191847908051 -49 2702535815\
    4891776;24733108264947 -51 27025358154891328;-1758568395481 -50 27025358154891272;-2504047\
    480413 -50 27025358154891265;-4591831316025 -50 27025358154891264;-1800457145847 -51 27025\
    358150729728;2043505017039 -52 27025358150697472;-33473788411201 -52 27025358150697024;224\
    14860034747 -50 27025358150696968;-2825216493247 -52 27025358150696961;-41793385942867 -5\
    0 27025358150696960;782596915297 -48 27025358146535424;4463539321413 -51 27025358146503168\
    \x3b6014719010451 -52 27025358146502720;5097029697541 -51 27025358146502664;-668867456131 \
    -48 27025358146502657;-12428994832561 -51 27025358146502656;-7203504554359 -52 27025358029\
    094912;14297125174727 -52 27025358029066240;28419457213649 -52 27025358029062656;-77810820\
    401721 -52 27025358029062208;-2880379581993 -48 27025358029062152;16941724597487 -52 27025\
    358029062145;-11056818336487 -50 27025358029062144;1219463935805 -48 27025358026997760;944\
    0754195507 -52 27025358026969088;80302844124433 -52 27025358026965504;-7493380975629 -52 2\
    7025358026965056;-3363192939109 -51 27025358026965000;22769951714387 -52 27025358026964993\
    \x3b96738062330333 -52 27025358026964992;16049157109861 -51 27025358022803456;233933737345\
    53 -52 27025358022774784;-46671125398043 -52 27025358022770752;-39423372090709 -51 2702535\
    8022770696;63080260515541 -52 27025358022770689;-80644945632185 -52 27025358022770688;-140\
    78246931841 -52 27025358020706304;19242951206977 -51 27025358020677632;23275623733353 -52 \
    27025358020673600;-5619734973377 -51 27025358020673544;-2871262717957 -50 2702535802067353\
    7;-6071590880975 -51 27025358020673536;-64658378695335 -52 27025358016512000;2854118354269\
    1 -52 27025358016483328;-7604961673887 -52 27025358016479744;18669435821761 -52 2702535801\
    6479296;54167879233297 -51 27025358016479240;-36662780045687 -51 27025358016479233;3572038\
    4728103 -51 27025358016479232;-939916618473 -52 27025358012317696;3354391047813 -52 270253\
    58012289024;30009432522305 -52 27025358012285440;9689683884531 -52 27025358012284992;33456\
    578037815 -51 27025358012284936;-8692791418607 -51 27025358012284929;-26830416730273 -52 2\
    7025358012284928;-12469952104711 -51 27025358010220544;13104253416121 -52 2702535801018828\
    8;957449950773 -51 27025358010187840;271229504137 -48 27025358010187784;-15760943043023 -5\
    1 27025358010187777;111835346539385 -52 27025358010187776;17933504687673 -52 2702535800812\
    3392;-5950152928611 -52 27025358008094720;-3634651007363 -50 27025358008090688;-3960862330\
    1 -48 27025358008090632;-19637020186829 -52 27025358008090625;114736748064593 -52 27025358\
    008090624;-33202265677569 -52 27025354203889664;8079036873399 -52 27025354203860992;592566\
    2428463 -51 27025354203856960;32507564722885 -51 27025354203856904;1170111271945 -50 27025\
    354203856897;-5876395775837 -47 27025354203856896;-18400503486575 -52 27025354201792512;36\
    0531187873 -48 27025354201759808;18764037754185 -50 27025354201759752;-37796450861387 -51 \
    27025354201759745;-97813882200669 -51 27025354201759744;3969188520025 -49 2702535419759820\
    8;259485977471 -45 27025354197569536;1122621314871 -51 27025354197565504;-6999767849731 -5\
    1 27025354197565448;10666079782505 -51 27025354197565441;25402478828749 -51 27025354197565\
    440;-2971120764335 -52 27025354136780800;44554109244775 -52 27025354136748096;-14525474990\
    73 -50 27025354136748040;30667220457503 -52 27025354136748033;18687500183589 -50 270253541\
    36748032;-12658272264941 -52 27025354130489344;-534347874511 -51 27025354130460672;2488105\
    046827 -51 27025354130457088;-47014139865063 -52 27025354130456640;-21576107564983 -51 270\
    25354130456584;24623830723847 -50 27025354130456577;25797885066019 -52 27025354130456576;1\
    4290700153985 -52 27025354128392192;13130976895879 -51 27025354128359488;-360809201005 -4\
    9 27025354128359432;-9774238145005 -52 27025354128359425;-6111303182111 -50 27025354128359\
    424;4621598074023 -51 27025354002563072;11417839595997 -52 27025354002530368;-120457797657\
    5 -50 27025354002530312;-37492311072705 -52 27025354002530305;114648105628423 -52 27025354\
    002530304;-55005564443321 -51 27025353996271616;4486097107023 -47 27025353996242944;128885\
    848653 -44 27025353996239360;54964627565977 -52 27025353996238912;10469828468411 -51 27025\
    353996238856;-78755481874631 -52 27025353996238849;86109242518253 -50 27025353996238848;-2\
    55323655977 -44 27025353994174464;-62228036983081 -52 27025353994141760;-20341459351903 -5\
    1 27025353994141704;-9640233221269 -50 27025353994141697;-46664929132013 -50 2702535399414\
    1696;14144975989625 -52 27025353989980160;-4270087224365 -52 27025353989947456;17477662256\
    709 -50 27025353989947400;18771073305607 -52 27025353989947393;77989590058065 -52 27025353\
    989947392;-81874307115029 -52 27025353734127616;24946192871377 -52 27025353734098944;-2382\
    0330571625 -51 27025353734095360;660195996219 -46 27025353734094912;66853857325 -49 270253\
    53734094856;-1729900803447 -51 27025353734094849;7418685167191 -50 27025353734094848;-3184\
    2205616353 -51 27025353732030464;52233068261029 -52 27025353732001792;17725474608919 -51 2\
    7025353731998208;9930950780589 -51 27025353731997760;14266089052331 -51 27025353731997704;\
    -1295624573575 -50 27025353731997697;-183453689796815 -52 27025353731997696;-5677118238775\
    5 -52 27025353727836160;13077494515899 -52 27025353727807488;-26207713615943 -51 270253537\
    27803904;5854257853529 -51 27025353727803456;-3377153931315 -49 27025353727803400;21671769\
    762523 -52 27025353727803393;-20007444318935 -51 27025353727803392;24318796084649 -51 2702\
    5353725739008;22406773361477 -52 27025353725710336;3266314550985 -49 27025353725706752;760\
    6502270381 -51 27025353725706304;-4929989015 -43 27025353725706248;-41789845422777 -52 270\
    25353725706241;29910908200233 -51 27025353725706240;-85025415734255 -52 27025353721544704;\
    92592018419147 -52 27025353721516032;-3225199082205 -51 27025353721512448;-48211483188151 \
    -52 27025353721512000;-16101765787383 -51 27025353721511944;31432446956517 -52 27025353721\
    511937;-158412890936297 -51 27025353721511936;5275898195323 -52 27025353717350400;32588625\
    796467 -51 27025353717317696;14489734180323 -50 27025353717317640;-8462186106495 -51 27025\
    353717317633;-168490101253499 -52 27025353717317632;-29613663070893 -51 27025353713156096;\
    -6279788733637 -52 27025353713127424;-15152911403073 -51 27025353713123840;-1462564726818\
    3 -51 27025353713123392;337255220251 -51 27025353713123336;-163098452279 -49 2702535371312\
    3329;49287179796023 -51 27025353713123328;4079878333399 -49 27023236782915584;738612043076\
    3 -52 27023236782886912;-4152258245373 -51 27023236782882880;-9529999618803 -51 2702323678\
    2882824;-10894048964801 -52 27023236782882817;35356034271511 -52 27023236782882816;-304433\
    6245493 -50 27023236778721280;-10440983498209 -52 27023236778692608;6875264106895 -51 2702\
    3236778688576;-698964464831 -51 27023236778688520;-3436377594405 -50 27023236778688513;902\
    9725781429 -52 27023236778688512;-33453304633129 -52 27023236715806720;-2228518062141 -50 \
    27023236715778048;-443128579177 -49 27023236715774016;10182173674431 -52 27023236715773960\
    \x3b-30130196551231 -52 27023236715773953;24489045148753 -51 27023236715773952;84665978001\
    3 -48 27023236711612416;14153072152089 -51 27023236711583744;-9108263435399 -51 2702323671\
    1579712;48818364751625 -52 27023236711579656;-9302409491187 -52 27023236711579649;22051434\
    96085 -50 27023236711579648;-33531511874889 -52 27023236709515264;-21617820081199 -52 2702\
    3236709486592;-5972429765147 -50 27023236709482560;-849860167663 -49 27023236709482504;214\
    04549694359 -52 27023236709482497;53402045816569 -52 27023236709482496;-15839300311543 -5\
    2 27023236644503552;-4942133614031 -51 27023236644474880;1934739455533 -49 270232366444708\
    48;-3737812838077 -50 27023236644470792;5327367928401 -51 27023236644470785;1819580682630\
    7 -52 27023236644470784;12493407352629 -52 27023236642406400;-13223134163765 -52 270232366\
    42377728;-577650492479 -47 27023236642373696;4374403246525 -52 27023236642373640;-13048676\
    92731 -49 27023236642373633;22174737890569 -51 27023236642373632;-32172306413099 -52 27023\
    236581588992;-2216420066229 -50 27023236581560320;-11251329268839 -50 27023236581556288;-3\
    2176861078229 -52 27023236581556232;16198034128601 -50 27023236581556225;-4931281812965 -4\
    7 27023236581556224;10565063287255 -51 27023236577394688;5802695147079 -50 270232365773660\
    16;-1006204318177 -49 27023236577361984;-5183264286089 -50 27023236577361928;1324007349518\
    1 -52 27023236577361921;6444255074623 -52 27023236577361920;-35208958045469 -52 2702323657\
    5297536;31101649792101 -52 27023236575268864;22234774668021 -51 27023236575264832;-4437702\
    950237 -52 27023236575264776;-27194619771447 -52 27023236575264769;-17325618437783 -49 270\
    23236575264768;2128559495773 -52 27023236573200384;3221706885863 -50 27023236573171712;362\
    3067463631 -49 27023236573167680;-6026460421259 -52 27023236573167624;-17710771557657 -52 \
    27023236573167617;-77633113926499 -52 27023236573167616;-8934221836719 -52 270232365711032\
    32;-8852521103133 -51 27023236571074560;-13415961721555 -51 27023236571070528;150986414292\
    1 -49 27023236571070472;4941826174605 -52 27023236571070465;107211701368439 -52 2702323657\
    1070464;-6420644736395 -52 27023236514480128;-16384540378423 -51 27023236514451456;4991017\
    009699 -50 27023236514447424;-610170464249 -51 27023236514447368;-481914115307 -50 2702323\
    6514447361;16590662991457 -50 27023236514447360;6478564020749 -50 27023236510285824;-32378\
    8665067 -49 27023236510257152;3958702833769 -50 27023236510253120;-14584996702571 -51 2702\
    3236510253064;23757128186681 -52 27023236510253057;40048635137617 -52 27023236510253056;-8\
    72917841091 -52 27023236508188672;-792702054463 -49 27023236508160000;41689651493915 -51 2\
    7023236508155968;-5679858190235 -51 27023236508155912;-12879923963057 -50 2702323650815590\
    5;-24458122934575 -52 27023236508155904;12893503368097 -51 27023236506091520;-581098478999\
    1 -52 27023236506062848;-6826875425757 -51 27023236506058816;-97837685099 -50 270232365060\
    58760;-9790872715 -48 27023236506058753;19177813813083 -52 27023236506058752;-190676920130\
    55 -51 27023236503994368;-35968207242025 -52 27023236503965696;-21078622351003 -51 2702323\
    6503961664;-1535927594547 -49 27023236503961608;33505077460493 -52 27023236503961601;-5817\
    0562032211 -52 27023236503961600;2644287965311 -52 27023236501897216;5750993099513 -50 270\
    23236501868544;-7883700324589 -51 27023236501864512;-12082490223725 -51 27023236501864456;\
    -3256330701925 -52 27023236501864449;16357341356795 -52 27023236501864448;3034039513079 -4\
    9 27023236376068096;1989285338683 -48 27023236376039424;-323781265813 -48 2702323637603539\
    2;-4643739676791 -51 27023236376035336;1463042192179 -52 27023236376035329;-1757927276073 \
    -52 27023236376035328;1176498391667 -51 27023236373970944;13118630358577 -52 2702323637394\
    2272;1805748638001 -49 27023236373938240;-13181058767683 -52 27023236373938184;-1273267012\
    7995 -51 27023236373938177;-10399917578659 -50 27023236373938176;364497878911 -49 27023236\
    369776640;-2944909606063 -50 27023236369747968;2259503568989 -50 27023236369743936;5883078\
    972771 -52 27023236369743880;6923078958057 -50 27023236369743873;-30466343775471 -52 27023\
    236369743872;-1125475534527 -48 27023236367679488;9676435348159 -52 27023236367650816;1271\
    655231675 -50 27023236367646784;-2315545866777 -51 27023236367646728;-4241682755543 -52 27\
    023236367646721;-4148639491703 -50 27023236367646720;-438115526841 -52 27023236313153536;5\
    32256753813 -50 27023236313124864;15926986070939 -51 27023236313120832;8399105708473 -52 2\
    7023236313120776;-4175937111415 -52 27023236313120769;39452139967013 -52 27023236313120768\
    \x3b23614860568979 -52 27023236308959232;-956083602987 -52 27023236308930560;-781258907110\
    1 -51 27023236308926528;-6861903909735 -51 27023236308926472;9356170897899 -52 27023236308\
    926465;-21747236623967 -51 27023236308926464;-5690864106607 -52 27023236306862080;-1644479\
    2962927 -52 27023236306833408;8839217844571 -51 27023236306829376;-11535861100613 -51 2702\
    3236306829320;31232664747 -50 27023236306829313;-70896048352275 -52 27023236306829312;4396\
    456021137 -50 27023236304764928;-12313449625543 -52 27023236304736256;3184105404649 -51 27\
    023236304732224;-12795682192961 -52 27023236304732168;-1228951349459 -51 27023236304732161\
    \x3b40378346794227 -52 27023236304732160;-37704285648939 -51 27023236302667776;14517554497\
    703 -51 27023236302639104;29711685192975 -51 27023236302635072;-6256297410233 -52 27023236\
    302635016;25182676151129 -52 27023236302635009;-25104345872759 -51 27023236302635008;-2115\
    6748027861 -52 27023236300570624;3088088024623 -52 27023236300541952;-1256883128529 -48 27\
    023236300537920;-5071349664023 -52 27023236300537864;-4131608466133 -52 27023236300537857;\
    14881195187057 -50 27023236300537856;-22699988905203 -52 27023236296376320;-5289088504237 \
    -52 27023236296347648;21547636725 -47 27023236296343616;-1382552205171 -52 270232362963435\
    60;-5851086886097 -51 27023236296343553;-3510884161373 -51 27023236296343552;101509796959\
    7 -47 27023236294279168;9698209361769 -51 27023236294250496;1260468582021 -48 270232362942\
    46464;15605684192885 -52 27023236294246408;14716855781069 -52 27023236294246401;4545723089\
    0957 -52 27023236294246400;291409622913 -50 27023232487948288;15623575279815 -52 270232324\
    87919616;1538634865469 -51 27023232487915584;-16785586442035 -51 27023232487915528;-273566\
    16628381 -52 27023232487915521;11449661560359 -51 27023232487915520;3465833802307 -51 2702\
    3232483753984;49593835045 -50 27023232483725312;1389401811119 -49 27023232483721280;-12654\
    278566181 -52 27023232483721224;1793614494455 -49 27023232483721217;28485067017585 -52 270\
    23232483721216;-7237301552395 -51 27023232353730560;5981516746659 -52 27023232353701888;42\
    37262321139 -50 27023232353698304;19924036307463 -52 27023232353697800;5724138374435 -51 2\
    7023232353697793;45095740932597 -51 27023232353697792;3434501702909 -49 27023232349536256;\
    -44500489121821 -52 27023232349507584;12374044860095 -51 27023232349504000;-6114444740491 \
    -51 27023232349503552;7206720602767 -52 27023232349503496;-8032206812331 -51 2702323234950\
    3489;-67303377039149 -52 27023232349503488;-9620592459563 -52 27023232347439104;-180686635\
    79867 -52 27023232347410432;1606974868809 -50 27023232347406400;-16202990712843 -52 270232\
    32347406344;-34422200317909 -52 27023232347406337;33858949433315 -51 27023232347406336;266\
    21729797839 -52 27023232345341952;6287777079163 -51 27023232345313280;-14755921057799 -51 \
    27023232345309696;-2394761755047 -52 27023232345309192;13380467100537 -52 2702323234530918\
    5;92679215148151 -52 27023232345309184;29434967949733 -52 27023232286621696;-763453784115 \
    -50 27023232286593024;1055277304111 -48 27023232286588992;-4446883208593 -51 2702323228658\
    8936;9649836704137 -51 27023232286588929;-70989793396367 -52 27023232286588928;57557991407\
    57 -50 27023232282427392;-36814465175923 -52 27023232282398720;-4067288691915 -48 27023232\
    282394688;-5570884715861 -52 27023232282394632;-9966910386167 -51 27023232282394625;-74200\
    65971719 -50 27023232282394624;-1332158538453 -52 27023232278233088;-57550830167965 -52 27\
    023232278204416;-50252717602451 -51 27023232278200832;-7193527068063 -50 27023232278200384\
    \x3b-36864708962849 -52 27023232278200328;69835721236373 -52 27023232278200321;-1028009712\
    16027 -52 27023232278200320;2349350829581 -48 27023232276135936;32311765597751 -52 2702323\
    2276107264;-7802421684855 -51 27023232276103232;8545922146535 -52 27023232276103176;156744\
    05618015 -51 27023232276103169;-26171587205587 -50 27023232276103168;8820107824169 -51 270\
    23232219512832;-13669187401127 -52 27023232219484160;-3149931665175 -50 27023232219480128;\
    579297994947 -50 27023232219480072;471132697919 -48 27023232219480065;-12898212431623 -51 \
    27023232219480064;22787224370953 -52 27023232215318528;-3019110141331 -49 2702323221528985\
    6;-9210586133969 -50 27023232215285824;-10023025103989 -52 27023232215285768;634737122136\
    7 -51 27023232215285761;9345044770321 -49 27023232215285760;9245616334895 -52 270232322111\
    24224;-26499175898061 -52 27023232211095552;16630519715461 -51 27023232211091968;101446844\
    29159 -51 27023232211091520;4385703106243 -49 27023232211091464;-6208926524615 -51 2702323\
    2211091457;40357238965899 -50 27023232211091456;905423184555 -46 27023232209027072;-205906\
    19595001 -51 27023232208998400;11466821089975 -51 27023232208994368"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-8373063236647 -52 270\
    23232208994312;1254062281203 -51 27023232208994305;15575178202371 -52 27023232208994304;33\
    463541660679 -52 27023232206929920;2902827227645 -52 27023232206901248;2311810763087 -51 2\
    7023232206897216;-1254037998441 -50 27023232206897160;-4343272087847 -52 27023232206897153\
    \x3b4196193656979 -50 27023232206897152;21908355583349 -52 27023232018186240;-164311875653\
    1 -50 27023232018157568;158664353039 -47 27023232018153536;4349809570561 -52 2702323201815\
    3480;238266407179 -47 27023232018153473;-19413060458513 -52 27023232018153472;-13428810918\
    5 -46 27023232013991936;3853099456847 -50 27023232013963264;11169601755593 -50 27023232013\
    959232;-1748062898653 -49 27023232013959176;25267656071 -46 27023232013959169;644495257467\
    83 -52 27023232013959168;15837877551435 -52 27023232009797632;50979421291169 -52 270232320\
    09768960;3231325529953 -48 27023232009765376;3724580699049 -51 27023232009764928;-28710893\
    964985 -52 27023232009764872;7378078788749 -51 27023232009764865;411653398563 -48 27023232\
    009764864;3951812331419 -51 27023232007700480;-26252838365793 -52 27023232007671808;100556\
    1204979 -48 27023232007667776;-37443499004221 -52 27023232007667720;-1160067911011 -51 270\
    23232007667713;49389647099671 -51 27023232007667712;-834931452353 -51 27023232005603328;-7\
    90019761565 -46 27023232005574656;-5992952139773 -50 27023232005570624;-3555860581649 -52 \
    27023232005570568;7281489669479 -52 27023232005570561;-34168071555325 -51 2702323200557056\
    0;-1166756651031 -49 27023231999311872;18879342611661 -52 27023231999283200;1882437173999 \
    -50 27023231999279168;-12771301102851 -51 27023231999279112;82614474767 -49 27023231999279\
    105;-9448352492385 -51 27023231999279104;442371261291 -46 27023227991654400;5265365462141 \
    -50 27023227991625728;-4122160949133 -51 27023227991621696"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 5813).take 334) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows).drop 181).take
        334 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 181 334 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 12016).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows).drop 240).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 240 512 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 846
    (certificateNumeral% "119659635222245567063675488940459100120961962830556967789652891610049\
    3624306814125934149479232360111431070620665756913808020090691916042671633762033852150966\
    9007014001227384966076803685487087150845917364442680479658337222172113792576098690522621\
    1326459985326606200459893855378169627745477004349871321513372250")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 5813).take 334)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 12016).take 512) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-14199424182199 -51 27023227991621640\
    \x3b-6861057260951 -52 27023227991621633;11349842167403 -50 27023227991621632;-43025365024\
    453 -51 27023227987431424;-9352130041869 -51 27023227987427392;43497244374441 -52 27023227\
    987427329;100593137449281 -51 27023227987427328;2416448240315 -50 27023227981168640;100435\
    59868131 -51 27023227981139968;2113655832417 -49 27023227981135936;-19951076114169 -51 270\
    23227981135880;962096298995 -49 27023227981135873;-116800413856635 -51 27023227981135872;-\
    13342255013501 -51 27023227790327808;-15421881026453 -51 27023227790299136;3633807734397 -\
    50 27023227790295552;17328172328949 -51 27023227790295048;27056958395985 -52 2702322779029\
    5041;-29955633719521 -51 27023227790295040;4604298359649 -51 27023227786133504;91090238847\
    07 -50 27023227786104832;-5552450098791 -49 27023227786101248;-4896453900603 -51 270232277\
    86100800;-1165961785783 -48 27023227786100744;65197126437881 -52 27023227786100737;-266478\
    5319939 -49 27023227786100736;-2887551603457 -50 27023227784007680;381195203187 -46 270232\
    27784003648;15565340392675 -51 27023227784003585;-3896348454949 -49 27023227784003584;-289\
    8715615219 -51 27023227781910528;-3994335492703 -50 27023227781906944;3718257438951 -52 27\
    023227781906433;-5313740516697 -51 27023227781906432;46050899504459 -51 27023227779842048;\
    6782005250321 -51 27023227779813376;5135654485037 -50 27023227779809792;3497070263121 -51 \
    27023227779809344;11299372592433 -52 27023227779809288;-43738934965969 -52 270232277798092\
    81;147380079951399 -51 27023227779809280;-2917940562461 -49 27023227775647744;-13978643545\
    95 -49 27023227775619072;2445225588695 -50 27023227775615040;-7309578276131 -52 2702322777\
    5614984;-9143674453833 -52 27023227775614977;-7105715015811 -48 27023227775614976;-1891283\
    1397101 -51 27023227773550592;-2266537661251 -49 27023227773521920;-2184431140549 -51 2702\
    3227773518336;7886693003781 -52 27023227773517832;5104778152349 -51 27023227773517825;-213\
    5022375301 -50 27023227773517824;-12878016696779 -51 27023227723190272;-4979336617641 -51 \
    27023227723186240;126942717147 -50 27023227723186177;-3077797516557 -48 27023227723186176;\
    34994442486773 -51 27023227712733184;5399390279389 -50 27023227712704512;4967040452301 -5\
    1 27023227712700480;545298436659 -48 27023227712700424;-8234972899067 -52 2702322771270041\
    7;7345311059103 -49 27023227712700416;-4451493505335 -50 27023227706441728;-1621236770174\
    3 -51 27023227706413056;4846630477069 -51 27023227706409472;-15144362279717 -51 2702322770\
    6409024;-1473283964451 -51 27023227706408968;2115783483911 -49 27023227706408961;-36892149\
    438829 -50 27023227706408960;-567997688131 -48 27023227704315904;-3737131291735 -51 270232\
    27704311872;11141401425357 -51 27023227704311809;-178315088783 -45 27023227704311808;11396\
    796281363 -52 27023103638929408;-34521624898869 -51 27023103638900736;9694589049749 -50 27\
    023103638897152;662733129515 -48 27023103638896648;-14563774747155 -50 27023103638896641;-\
    69799732029457 -51 27023103638896640;-6302187419617 -52 27023103634735104;-2039731581907 -\
    51 27023103634706432;-318098118313 -48 27023103634702848;-1422192993187 -48 27023103634702\
    344;-800175253383 -50 27023103634702337;63123718151907 -52 27023103634702336;806835413 -5\
    1 27023103504711680;66869991313 -45 27023103504683008;611858787773 -50 27023103504679424;6\
    01118055155 -47 27023103504678920;-35088099156857 -52 27023103504678913;265950775374177 -5\
    2 27023103504678912;-28007478102219 -52 27023103500517376;-68732793324569 -52 270231035004\
    88704;4004581146821 -50 27023103500485120;58627783434545 -52 27023103500484616;-6066789547\
    1557 -52 27023103500484609;-212396551562353 -52 27023103500484608;12234662026377 -49 27023\
    103496323072;9867025200329 -52 27023103496294400;-71505741766947 -51 27023103496290816;230\
    21137391599 -52 27023103496290312;76975144173801 -51 27023103496290305;223773489369935 -5\
    2 27023103496290304;11170241971927 -50 27023103437602816;30832174600655 -52 27023103437574\
    144;2650350669313 -50 27023103437570560;-41800006289115 -50 27023103437570056;397297773420\
    97 -52 27023103437570049;3963503396479 -52 27023103437570048;-7290503701299 -50 2702310343\
    3408512;10845626206093 -52 27023103433379840;-11027544135119 -51 27023103433376256;-128625\
    26504875 -51 27023103433375752;78287350290557 -52 27023103433375745;-80268832939451 -51 27\
    023103433375744;22662917656197 -52 27023103429214208;195435920691063 -52 27023103429185536\
    \x3b21016513933189 -49 27023103429181952;-26616195661083 -50 27023103429181448;-1548642156\
    65921 -52 27023103429181441;-83353562946383 -51 27023103429181440;34149683446211 -52 27023\
    103427117056;-57056242927145 -52 27023103427088384;-11986430546867 -51 27023103427084800;6\
    8111788713057 -52 27023103427084296;10258972551683 -50 27023103427084289;227577799886935 -\
    52 27023103427084288;14774634752473 -51 27023103370493952;-19424482445737 -50 270231033704\
    65280;-2180869938835 -51 27023103370461696;459709849481 -52 27023103370461192;251612951040\
    31 -52 27023103370461185;-161298477382431 -52 27023103370461184;20839025815789 -51 2702310\
    3366299648;10350741029807 -51 27023103366270976;1678503303699 -47 27023103366267392;-12780\
    625124105 -50 27023103366266888;5393587934013 -50 27023103366266881;13412447619655 -52 270\
    23103366266880;40197116831871 -52 27023103362105344;-22045290379681 -52 27023103362076672;\
    36923166846773 -50 27023103362073088;21885066563137 -51 27023103362072584;-13658306345461 \
    -51 27023103362072577;-95317407257071 -51 27023103362072576;-13903348695155 -50 2702310336\
    0008192;28034006311339 -52 27023103359979520;-16792717877587 -50 27023103359975936;-165957\
    75632741 -51 27023103359975432;-18678345917001 -52 27023103359975425;29800684869665 -52 27\
    023103359975424;-17567497871081 -51 27023103357911040;13887206208627 -52 27023103357882368\
    \x3b-25547479852161 -51 27023103357878784;16660772288295 -52 27023103357878280;61588319873\
    61 -51 27023103357878273;8155630510587 -52 27023103357878272;22484421847871 -52 2702310329\
    9190784;37896566539409 -52 27023103299162112;424326040575 -47 27023103299158528;-127653445\
    70097 -51 27023103299158024;4092784324231 -50 27023103299158017;12111967791927 -49 2702310\
    3299158016;-2538268146433 -49 27023103294996480;-5354099024899 -50 27023103294967808;-2612\
    037793803 -50 27023103294964224;-5844841691471 -52 27023103294963720;-9468758335283 -52 27\
    023103294963713;-8536240221155 -52 27023103294963712;13465271853565 -52 27023103292899328;\
    7585031883931 -51 27023103292870656;8672969569731 -51 27023103292867072;13782326075565 -5\
    0 27023103292866568;-2485700985547 -49 27023103292866561;-63653296185603 -51 2702310329286\
    6560;13323839456387 -52 27023103290802176;-25182163416547 -52 27023103290773504;1312643593\
    829 -50 27023103290769920;2013468118499 -52 27023103290769416;-8807721980141 -51 270231032\
    90769409;481155313763 -47 27023103290769408;76696288988143 -52 27023103169167360;436400718\
    47787 -52 27023103169138688;6595188351455 -51 27023103169135104;-13192618380665 -52 270231\
    03169134600;906679551963 -46 27023103169134593;-168353677385779 -52 27023103169134592;-111\
    49925701299 -51 27023103164973056;15487601179573 -52 27023103164944384;-7144294731941 -51 \
    27023103164940800;6433571113343 -49 27023103164940296;14138385041487 -51 27023103164940289\
    \x3b195089255061 -46 27023103164940288;99147000030849 -52 27023103160778752;-299209373282\
    3 -49 27023103160750080;-31875442500949 -51 27023103160746496;-118693768670633 -52 2702310\
    3160745992;28085252375971 -51 27023103160745985;7434235163399 -50 27023103160745984;-15858\
    242216135 -49 27023103158681600;5020475645277 -49 27023103158652928;14417499361465 -51 270\
    23103158649344;-3204754876295 -50 27023103158648840;-36169201171847 -51 27023103158648833;\
    -169226274807525 -52 27023103158648832;-4940525085837 -51 27023103156584448;177286786657 -\
    47 27023103156555776;19230823022835 -51 27023103156552192;42741269578075 -52 2702310315655\
    1688;-1552419542137 -48 27023103156551681;-29979078580353 -51 27023103156551680;-992930231\
    305 -51 27023103154487296;-7227060089475 -50 27023103154458624;5349378953907 -51 270231031\
    54455040;2228314501 -42 27023103154454536;-15559246270163 -51 27023103154454529;6511818867\
    3557 -52 27023103154454528;4467462085747 -52 27023103150292992;82032764533 -50 27023103150\
    264320;6111373564641 -50 27023103150260736;-3062595581865 -49 27023103150260232;-726361143\
    5833 -51 27023103150260225;113693968143311 -52 27023103150260224;-9060794730465 -49 270230\
    90754027520;-43300653605475 -51 27023090753998848;46091889038709 -51 27023090753995264;837\
    9808461777 -49 27023090753994760;-7960337666163 -50 27023090753994753;1145031476863 -46 27\
    023090753994752;2170591606893 -51 27023090749833216;23419667916689 -51 27023090749804544;-\
    2415784469751 -51 27023090749800960;-14002425565609 -52 27023090749800456;39241332909753 -\
    52 27023090749800449;120810892978905 -51 27023090749800448;15726438205483 -51 270230906198\
    09792;-41839153629501 -51 27023090619781120;-8262777315739 -51 27023090619777536;-75996302\
    12875 -51 27023090619777032;-30690195603739 -51 27023090619777025;20965149875583 -50 27023\
    090619777024;17872477778491 -50 27023090615615488;-27719442200063 -51 27023090615586816;-1\
    749955265489 -51 27023090615583232;-13678807617011 -52 27023090615582728;-61134043790903 -\
    52 27023090615582721;-401441599465 -44 27023090615582720;-434948053303 -50 270230906114211\
    84;-19302694574947 -51 27023090611392512;14385522493707 -51 27023090611388928;86047941783 \
    -47 27023090611388424;19408872801979 -52 27023090611388417;-17110957376539 -50 27023090611\
    388416;-16280245210227 -51 27023090552700928;-66591090167181 -51 27023090552672256;3995817\
    838663 -51 27023090552668672;-100805220947507 -51 27023090552668168;70447792413383 -51 270\
    23090552668161;-174295339970457 -51 27023090552668160;18704998871429 -51 27023090548506624\
    \x3b-22180286876589 -51 27023090548477952;10993273213591 -51 27023090548474368;-1293940627\
    69355 -52 27023090548473864;133887300183563 -52 27023090548473857;-173129244457919 -51 270\
    23090548473856;10559613233927 -51 27023090544312320;1867338014143 -47 27023090544283648;22\
    79732707859 -48 27023090544280064;-11941056333499 -50 27023090544279560;20355106693907 -5\
    2 27023090544279553;70914693712885 -51 27023090544279552;-16935096056213 -50 2702309054221\
    5168;1735587403463 -50 27023090542186496;8784809763779 -50 27023090542182912;1031712510125\
    9 -50 27023090542182408;-2352739589381 -48 27023090542182401;14140451365231 -49 2702309054\
    2182400;-11313725662581 -51 27023090414288896;-1586651650749 -50 27023090414260224;-133798\
    67907241 -51 27023090414256640;9505986494767 -52 27023090414256136;-29631329705099 -52 270\
    23090414256129;-297303486517 -50 27023090414256128;4103467439673 -49 27023090410094592;-37\
    00185525775 -50 27023090410065920;1884125746181 -51 27023090410062336;18539772380577 -52 2\
    7023090410061832;-20794327819479 -51 27023090410061825;-7627157969279 -49 2702309041006182\
    4;4025191084069 -51 27023090407997440;-2580603455061 -50 27023090407968768;7321291413403 -\
    51 27023090407965184;-9671275273613 -49 27023090407964680;105907402054645 -52 270230904079\
    64673;-16944519411525 -50 27023090407964672;1941714750853 -48 27023090351374336;8540230811\
    649 -51 27023090351345664;-21678320386649 -51 27023090351342080;14060219406203 -52 2702309\
    0351341576;4614505421839 -51 27023090351341569;58970804970527 -50 27023090351341568;192811\
    10170115 -51 27023090347180032;-15364048138565 -51 27023090347151360;-2014003550075 -50 27\
    023090347147776;-2509057751139 -51 27023090347147272;47853389957979 -52 27023090347147265;\
    28279133185603 -50 27023090347147264;-32785342270937 -51 27023090342985728;14828223572811 \
    -51 27023090342957056;1766780614861 -50 27023090342953472;4744329549623 -52 27023090342952\
    968;-23697373711551 -52 27023090342952961;-842205765751 -50 27023090342952960;282909448265\
    7 -51 27023090340888576;1171049842753 -48 27023090340859904;-3964328078559 -51 27023090340\
    856320;-9746123121747 -48 27023090340855816;5055175693597 -51 27023090340855809;-303703011\
    67255 -51 27023090340855808;1593297053461 -49 27023090336694272;13083376751307 -51 2702309\
    0336665600;-7956216975577 -50 27023090336662016;27144669949665 -52 27023090336661512;-1204\
    6179965615 -51 27023090336661505;-16712264340929 -51 27023090336661504;18231997682141 -51 \
    27023090334597120;-1742110965209 -51 27023090334568448;-165025303525 -46 27023090334564864\
    \x3b25572140314817 -51 27023090334564360;-7631393357229 -52 27023090334564353;126909842846\
    85 -49 27023090334564352;7634935883817 -50 27023090284265472;-30312428891155 -51 270230902\
    84236800;20064206313963 -50 27023090284233216;-2828565077791 -51 27023090284232712;5934417\
    233227 -50 27023090284232705;-16991324965421 -50 27023090284232704;-16680957161813 -51 270\
    23090280071168;-31333269159457 -51 27023090280042496;22507166589965 -51 27023090280038912;\
    -19200535060373 -52 27023090280038408;-24061452435307 -52 27023090280038401;-2773621519694\
    9 -49 27023090280038400;-8171815426897 -51 27023090275876864;-7910120217705 -49 2702309027\
    5848192;-1276066638739 -50 27023090275844608;-25265207948595 -52 27023090275844104;1732286\
    215375 -49 27023090275844097;-20105330098957 -51 27023090275844096;-14724641372097 -51 270\
    23090273779712;-3792371781255 -51 27023090273751040;6390393632431 -49 27023090273747456;55\
    664316877157 -52 27023090273746952;-644904672779 -52 27023090273746945;-11635063234921 -5\
    0 27023090273746944;3800650229547 -49 27023090269585408;-2983147473677 -50 270230902695567\
    36;20060130162687 -51 27023090269553152;-14143121170705 -52 27023090269552648;156423728843\
    21 -52 27023090269552641;-25030936615795 -51 27023090269552640;6589232391121 -49 270230902\
    67488256;-11008544030095 -50 27023090267459584;-3570886066001 -48 27023090267456000;376334\
    0956585 -52 27023090267455496;-3348810764925 -50 27023090267455489;81830202416765 -51 2702\
    3090267455488;20218651133455 -51 27023090265391104;-10406666953109 -51 27023090265362432;-\
    401362197231 -50 27023090265358848;-9033348822549 -51 27023090265358344;-14767771343297 -5\
    2 27023090265358337;9105945916231 -48 27023090265358336;-1885816750127 -48 270230887407616\
    00;4154843104417 -50 27023088740732928;2543112337191 -50 27023088740729344;-3337180802501\
    9 -52 27023088740728896;3651459319727 -49 27023088740728833;8280487630047 -51 270230887407\
    28832;-2697986724235 -52 27023088606543872;1254145285519 -51 27023088606515200;-3174880728\
    459 -50 27023088606511616;-16951990793111 -52 27023088606511168;-21504334775847 -52 270230\
    88606511105;-1113765380327 -49 27023088606511104;-6000323418063 -50 27023088472326144;2625\
    1759823029 -51 27023088472297472;31887432443425 -52 27023088472293888;-7231717144491 -51 2\
    7023088472293440;-29324471469613 -51 27023088472293377;-76461816460401 -51 270230884722933\
    76;-13564570873551 -51 27023088468131840;3492981800921 -49 27023088468103168;545988436667\
    9 -50 27023088468099584;243131758973 -46 27023088468099136;19820897883765 -52 270230884680\
    99073;-63345168170887 -52 27023088468099072;8560677644497 -50 27023088463937536;2513153192\
    455 -48 27023088463908864;5051276874301 -50 27023088463905280;-23706288305519 -52 27023088\
    463904832;8613870815365 -52 27023088463904769;37515297009251 -52 27023088463904768;-161343\
    685157 -50 27023088405217280;9774042459333 -49 27023088405188608;23865284799909 -51 270230\
    88405185024;42115510073955 -52 27023088405184576;6664218717171 -52 27023088405184513;23837\
    5970947745 -52 27023088405184512;5399268981879 -51 27023088401022976;33105875757797 -51 27\
    023088400994304;-6121497943239 -52 27023088400990720;-19857540857101 -51 27023088400990272\
    \x3b32354935775921 -52 27023088400990209;34915003367931 -51 27023088400990208;261239123399\
    67 -52 27023088396828672;-37674709279161 -51 27023088396800000;5912453459491 -50 270230883\
    96796416;56082275253295 -52 27023088396795968;-4662226633965 -49 27023088396795905;-180195\
    31190805 -50 27023088396795904;31862893155007 -52 27023088394731520;25125241711239 -51 270\
    23088394702848;3357921368187 -48 27023088394699264;7006923543333 -52 27023088394698816;-16\
    497295939235 -51 27023088394698753;171656338168227 -52 27023088394698752;-21414735205289 -\
    52 27023088270999552;-2318234222349 -48 27023088270970880;-3112662066791 -52 2702308827096\
    7296;12747822106235 -52 27023088270966848;-2424878968959 -50 27023088270966785;-5386700605\
    165 -49 27023088270966784;-5023186460141 -52 27023088266805248;-17650156406253 -51 2702308\
    8266776576;9117764007573 -51 27023088266772992;-3530832502501 -50 27023088266772544;622512\
    6211175 -51 27023088266772481;-16021278523327 -52 27023088266772480;-13264128936631 -52 27\
    023088262610944;4600171657283 -48 27023088262582272;32836145777871 -52 27023088262578688;-\
    31742582521869 -51 27023088262578240;1360027592981 -52 27023088262578177;-33639231597283 -\
    52 27023088262578176;-7786896779369 -51 27023088260513792;-122836585603 -46 27023088260485\
    120;19219283654791 -52 27023088260481536;42715518997619 -52 27023088260481088;561174776768\
    1 -51 27023088260481025;-149701643192873 -52 27023088260481024;-5767330022509 -51 27023088\
    256319488;15669678249769 -51 27023088256290816;-2797182973755 -50 27023088256287232;-11777\
    925857639 -52 27023088256286784;5103120466595 -52 27023088256286721;-18138257650511 -50 27\
    023088256286720;-16614968147855 -51 27023088203890688;747136345921 -50 27023088203862016;-\
    3553334792857 -51 27023088203858432;7912041191341 -50 27023088203857984"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-34361947242051 -5\
    2 27023088203857921;-154045081478629 -52 27023088203857920;-2839162936869 -52 270230881996\
    96384;-4771379396949 -50 27023088199667712;48775462501163 -52 27023088199664128;-966346703\
    179 -48 27023088199663680;6185613226837 -51 27023088199663617;-8238086548645 -51 270230881\
    99663616;-17172685697063 -51 27023088195502080;4259628091833 -49 27023088195473408;-170423\
    93950217 -52 27023088195469824;20303762021897 -52 27023088195469376;36626479695367 -52 270\
    23088195469313;-71732137838875 -51 27023088195469312;-24607690948475 -51 27023088193404928\
    \x3b-11173227616947 -51 27023088193376256;-5930384043037 -52 27023088193372672;-5397090772\
    5205 -52 27023088193372224;-4305045800435 -51 27023088193372161;-1456201308781 -52 2702308\
    8193372160;-12974053261393 -51 27023088189210624;-1973099613749 -50 27023088189181952;-677\
    9185221725 -51 27023088189178368;-51772376951537 -52 27023088189177920;-5942146810105 -51 \
    27023088189177857;-36430775594927 -52 27023088189177856;9296570302221 -51 2702308818711347\
    2;-1472754638141 -50 27023088187084800;-3118140001807 -50 27023088187081216;540228701111 -\
    52 27023088187080768;5356614775453 -50 27023088187080705;-8612736426845 -50 27023088187080\
    704;17693728352401 -50 27023081958543360;-76828985485351 -50 27023081958539776;-1800154109\
    64475 -52 27023081958539328;280181958915409 -51 27023081958539265;-49555583694577 -48 2702\
    3081958539264;-14120319449069 -49 27023081952280576;53961734830341 -50 27023081952248320;3\
    0371448656913 -50 27023081952247816;-151287597975543 -52 27023081952247809;25225163015987 \
    -51 27023081952247808;-22823293118161 -50 27023081694302208;40792579661463 -50 27023081694\
    298624;114047414923871 -52 27023081694298176;87685930243469 -52 27023081694298113;53132243\
    865735 -51 27023081694298112;-131588002777413 -51 27023081683845120;54381375546331 -51 270\
    23081683816448;58007177019149 -51 27023081683812864"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 6147).take 417) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows.drop 3).take 417 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 3 417 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 12528).take 389) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows).drop 240).take
        389 := by
  have h := PrefixCheck326337.two 240 389 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 806
    (certificateNumeral% "439318949082316693240514168899503023653740552268742862811123551618780\
    8392578172837244171414248625168395943388815277701846163755737004546858914116519363947183\
    1237289172224489446942311503594439669598340953862806256998801370792351594209101863991074\
    9710151042868796640512859708383087820961079884398517176412837")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 6147).take 417)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 12528).take 389) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice029



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-106981412538009 -51 2702308168381241\
    6;-18010957885201 -50 27023081683812360;-120120842454177 -52 27023081683812353;18375377128\
    6579 -51 27023081683812352;-13496792453477 -51 27023081677553664;34570897427903 -51 270230\
    81677521408;5735635882207 -49 27023081677520904;-9857876463723 -50 27023081677520897;-1915\
    53132150393 -51 27023081677520896;-18782018218269 -51 27023081675427840;5463593095805 -50 \
    27023081675424256;-4236491993931 -50 27023081675423808;11501227586267 -51 2702308167542374\
    5;-2161536266163 -47 27023081675423744;7622693059987 -51 27022128475803648;-6324452240332\
    9 -51 27022128475799616;863865414157 -48 27022128475799553;-6000335716929 -47 270221284757\
    99552;-23997004433613 -51 27022128469540864;192648714303 -46 27022128469512192;54562890468\
    645 -51 27022128469508160;27239326370241 -52 27022128469508104;-93531284868397 -52 2702212\
    8469508097;143288964730561 -51 27022128469508096;1277646086621 -47 27022128274505728;-1125\
    6087708721 -51 27022128274477056;495202028969 -48 27022128274473472;-6878450844001 -51 270\
    22128274473024;17945730833971 -50 27022128274472968;36009975807807 -52 27022128274472961;-\
    122283736969603 -51 27022128274472960;-2926949244929 -47 27022128272379904;11471360099207 \
    -50 27022128272375872;2466643038515 -52 27022128272375809;-36415488823145 -51 270221282723\
    75808;-616515093979 -51 27022128270282752;-4294817662129 -49 27022128270279168;41533733259\
    99 -49 27022128270278657;-4758686020363 -51 27022128270278656;-13894606491609 -49 27022128\
    268214272;-11498320409799 -51 27022128268185600;-822808602409 -51 27022128268182016;105210\
    3001487 -48 27022128268181568;-90983666039611 -52 27022128268181512;-82602659968395 -52 27\
    022128268181505;143005569020275 -51 27022128268181504;9196349779261 -51 27022128264019968;\
    34267786305463 -51 27022128263991296;4504783235315 -50 27022128263987264;-2296661209951 -5\
    2 27022128263987208;433749345281 -52 27022128263987201;-37979105349325 -51 270221282639872\
    00;-905300798697 -48 27022128261922816;6726701955493 -49 27022128261894144;-1416541618877 \
    -51 27022128261890560;-18852828698075 -50 27022128261890056;-1133013693083 -50 27022128261\
    890049;15217896542565 -50 27022128261890048;-4765576917461 -50 27022128201105408;-33746395\
    7 -47 27022128201076736;-9993440886277 -51 27022128201072704;14103280762999 -52 2702212820\
    1072648;-2652736069883 -51 27022128201072641;-1157003890407 -50 27022128201072640;78063353\
    79963 -50 27022128194813952;37098251201861 -51 27022128194785280;16191335054387 -51 270221\
    28194781696;-18862634677 -51 27022128194781248;1272094775837 -52 27022128194781192;-587024\
    2411587 -51 27022128194781185;-965142800699 -49 27022128194781184;-1487094559671 -50 27022\
    128192688128;2921808032839 -51 27022128192684096;9902947388103 -52 27022128192684033;42808\
    03115899 -51 27022128192684032;6242152472479 -49 27021862319980544;7208490918065 -49 27021\
    862319951872;-32148447815285 -51 27021862319948288;-908705790807 -51 27021862319947840;-60\
    19583191205 -48 27021862319947777;163109198396095 -51 27021862319947776;10889868638749 -5\
    0 27021862252871680;-12291970799773 -50 27021862252843008;-800477170191 -50 27021862252839\
    424;-1301818114117 -51 27021862252838976;2360526575291 -48 27021862252838913;-720667639206\
    35 -51 27021862252838912;15350196031417 -51 27021862250774528;8631771107691 -51 2702186225\
    0745856;1427010900945 -49 27021862250742272;-11517342497325 -51 27021862250741824;-2054098\
    7683007 -51 27021862250741761;6802904324077 -51 27021862250741760;4288349712823 -49 270218\
    62118653952;-10676677015127 -51 27021862118625280;78408510980335 -51 27021862118621696;-90\
    517175636561 -52 27021862118621248;41613513513163 -51 27021862118621192;-4424872532701 -4\
    8 27021862118621185;126920530645 -50 27021862118621184;-4929642509457 -49 2702186211655680\
    0;12265526179067 -51 27021862116528128;6365882599365 -49 27021862116524544;1460330815077 -\
    51 27021862116524096;-1139247426759 -51 27021862116524040;-2579745309729 -49 2702186211652\
    4033;-97103054310869 -51 27021862116524032;-26891281490387 -51 27021862114459648;-30702287\
    631875 -51 27021862114430976;-16308855248759 -51 27021862114427392;-10992253332561 -51 270\
    21862114426944;9671397866371 -51 27021862114426881;-2450135059975 -47 27021862114426880;64\
    942394437 -46 27021862112362496;43997645287771 -51 27021862112333824;-6952072818065 -51 27\
    021862112330240;33840504616697 -51 27021862112329792;-6174961989207 -48 27021862112329736;\
    17784557978765 -49 27021862112329728;3392567188783 -48 27021861984436224;-18935138870085 -\
    50 27021861984407552;4682540909601 -48 27021861984403968;-24314947489121 -52 2702186198440\
    3520;-20739222366257 -51 27021861984403457;-23958277190729 -49 27021861984403456;114093560\
    185 -50 27021861982339072;-8507399936257 -51 27021861982310400;-2637611527465 -49 27021861\
    982306816;7595500722775 -51 27021861982306368;-24344154361099 -52 27021861982306305;737784\
    4573535 -50 27021861982306304;-4648468294837 -50 27021861978144768;7188217393853 -50 27021\
    861978116096;28709247160391 -51 27021861978112512;-36524486061137 -52 27021861978112064;43\
    587184750311 -52 27021861978112008;6519800272749 -52 27021861978112001;-87982505461421 -5\
    1 27021861978112000;5157361837655 -51 27021861973950464;-122724355247 -45 2702186197392179\
    2;-17824181192549 -51 27021861973918208;14682451082635 -52 27021861973917760;-368649174718\
    3 -52 27021861973917697;101557545187 -43 27021861973917696;-2539363811635 -51 270218619173\
    27360;-10406470632649 -51 27021861917298688;-15858382892601 -51 27021861917295104;21720386\
    307821 -52 27021861917294656;7335760178247 -49 27021861917294593;-111841299307091 -51 2702\
    1861917294592;3060739821327 -50 27021861915230208;3960355867679 -51 27021861915201536;1495\
    1446164275 -50 27021861915197952;-3520196789407 -50 27021861915197504;251691341219 -48 270\
    21861915197441;2746330252485 -47 27021861915197440;1275387052315 -48 27021861911035904;569\
    6581109147 -51 27021861911007232;6178725115643 -49 27021861911003648;23624839979297 -51 27\
    021861911003200;-33711645551915 -51 27021861911003144;1114095321403 -49 27021861911003137;\
    -28338418128143 -50 27021861911003136;-4599225842809 -51 27021861906841600;5275725545489 -\
    50 27021861906812928;2174754143027 -51 27021861906809344;-17217024157415 -51 2702186190680\
    8896;1245821343925 -51 27021861906808833;-17698024149761 -51 27021861906808832;13842997756\
    407 -51 27021861904744448;974102751393 -47 27021861904715776;-740396510755 -47 27021861904\
    712192;-26222141750869 -52 27021861904711744;754936480551 -52 27021861904711681;7017371769\
    067 -48 27021861904711680;459821090807 -47 22518125050204672;-7872893075399 -51 2251812505\
    0201088;4115058992781 -51 22518125050200640;639045405811 -52 22518125050200584;75908520296\
    747 -52 22518125050200577;73312519754615 -51 22518125050200576;-4116498294771 -51 22518125\
    050200192;64971284882045 -52 22518125050200129;-28637651456293 -51 22518125050200128;12611\
    086758349 -52 22518125050200073;-23949093968195 -51 22518125050200066;42452531279831 -52 2\
    2518125050200065;-53845097703301 -50 22518125050200064;84364459435325 -52 2251812504601395\
    2;6584856534243 -51 22518125046010368;4033659392991 -50 22518125046009920;-211747335991 -4\
    6 22518125046009864;16910660924841 -52 22518125046009857;9331304481515 -51 225181250460098\
    56;22992152669907 -50 22518125046006784;-4268556936523 -51 22518125046006336;5221962691244\
    1 -52 22518125046006280;-18016694373099 -50 22518125046006273;6320136081273 -49 2251812504\
    6006272;113160686210509 -52 22518125046005888;-4836145400373 -52 22518125046005832;-526041\
    97003815 -52 22518125046005825;29818581428629 -51 22518125046005824;61048273370557 -51 225\
    18125046005776;-78681873845269 -52 22518125046005769;3047469986151 -47 22518125046005768;6\
    0617098465999 -51 22518125046005762;-73836187688545 -51 22518125046005761;27047041220571 -\
    48 22518125046005760;-64948493315 -44 22518124915990528;4989130299105 -50 2251812491598694\
    4;105806473469 -49 22518124915986496;-19517519306043 -52 22518124915986440;6847926401363 -\
    50 22518124915986433;-1196494895365 -50 22518124915986432;3093427026289 -50 22518124915983\
    360;-13138533851451 -51 22518124915982912;18903777009983 -51 22518124915982856;-1035429463\
    7071 -52 22518124915982849;-108510454460837 -51 22518124915982848;-96692643669 -50 2251812\
    4915982464;-987772653951 -48 22518124915982408;-20732644095591 -52 22518124915982401;44442\
    553944919 -51 22518124915982400;-19721365028373 -50 22518124915982352;5265920877433 -50 22\
    518124915982345;46891731680503 -52 22518124915982344;2484391515661 -49 22518124915982338;5\
    8560191431951 -52 22518124915982337;-11486055448659 -50 22518124915982336;-12732355542657 \
    -51 22518124913889792;3419542188261 -50 22518124913886208;1742112967485 -49 22518124913885\
    760;-24425454235369 -51 22518124913885704;1268486764491 -49 22518124913885697;797479187486\
    1 -50 22518124913885696;533405814973 -49 22518124913885312;34351849968131 -52 225181249138\
    85249;-8050142019215 -50 22518124913885248;-85355972207 -48 22518124913885193;-44351749627\
    71 -50 22518124913885186;-721113205279 -47 22518124913885185;12905105869279 -50 2251812491\
    3885184;1696308376205 -51 22518124911796224;-8373417382199 -50 22518124911792640;-53037753\
    51277 -50 22518124911792192;-591936935975 -51 22518124911792136;11078513946259 -51 2251812\
    4911792129;-17240982865317 -49 22518124911792128;-29431698114389 -51 22518124911789056;131\
    7374624315 -48 22518124911788608;-3297191695447 -50 22518124911788552;251190694203 -49 225\
    18124911788545;455560548397 -50 22518124911788544;-1104602584609 -49 22518124911788160;696\
    1233769679 -51 22518124911788104;-99270563960093 -52 22518124911788097;17509919581723 -51 \
    22518124911788096;-23184166990105 -51 22518124911788048;15674376908573 -51 225181249117880\
    41;-93133023027073 -51 22518124911788040;5761820813867 -51 22518124911788034;2181440333116\
    7 -50 22518124911788033;-134482373504979 -51 22518124911788032;72632814555655 -52 22518124\
    907601920;1410267343123 -51 22518124907598336;-10504122716989 -51 22518124907597888;106646\
    7389905 -48 22518124907597832;-4344528796597 -50 22518124907597825;13968108375387 -50 2251\
    8124907597824;76573828192517 -52 22518124907594752;6022484066363 -50 22518124907594304;-16\
    173678959751 -52 22518124907594248;-9897872845611 -51 22518124907594241;2812135134467 -51 \
    22518124907594240;13752584448295 -50 22518124907593856;-1045057274735 -51 2251812490759380\
    0;-9649038147337 -52 22518124907593793;-23174003735661 -51 22518124907593792;1088490801081\
    9 -50 22518124907593744;-743354981853 -50 22518124907593737;7660115222581 -51 225181249075\
    93736;23036174640825 -52 22518124907593730;-3817212884693 -51 22518124907593729;2212230288\
    31917 -52 22518124907593728;-11319105166587 -51 22518124844687360;-31303971013547 -51 2251\
    8124844683776;-21860766048153 -50 22518124844683328;-21079856343731 -51 22518124844683272;\
    4506426030247 -52 22518124844683265;-94605178984765 -51 22518124844683264;-4144131430521 -\
    50 22518124844680192;-34904830669505 -51 22518124844679744;1793783568659 -51 2251812484467\
    9688;-17610797916133 -52 22518124844679681;554490547071 -45 22518124844679680;154984916780\
    9 -51 22518124844679296;-32519556623303 -51 22518124844679240;-61575725547 -52 22518124844\
    679233;-15566728008407 -49 22518124844679232;-8839279855387 -51 22518124844679184;-2268060\
    7605011 -52 22518124844679177;25999845855729 -51 22518124844679176;650873001619 -48 225181\
    24844679170;-29245972307037 -50 22518124844679169;-14237404565591 -48 22518124844679168;23\
    06653705997 -48 22518124840493056;-6576776717169 -50 22518124840489472;-644326437587 -50 2\
    2518124840489024;-581683109151 -46 22518124840488968;765699578353 -48 22518124840488961;71\
    02399059801 -48 22518124840488960;-3821015694777 -50 22518124840485888;5884857631425 -51 2\
    2518124840485440;-15701808519325 -51 22518124840485384;3194054463679 -51 22518124840485377\
    \x3b5059454916981 -50 22518124840485376;-7154768553337 -50 22518124840484992;-61090256690\
    7 -50 22518124840484936;-31508010963223 -52 22518124840484929;28512606088465 -51 225181248\
    40484928;-6343897209959 -51 22518124840484880;2178968058109 -51 22518124840484873;30502053\
    278109 -52 22518124840484872;3312591075743 -50 22518124840484866;-52041669252411 -52 22518\
    124840484865;91563191197485 -51 22518124840484864;-2514006078129 -50 22518124838392320;212\
    04266922269 -50 22518124838388736;9343982984351 -51 22518124838388288;10900424778103 -51 2\
    2518124838388232;26021270678173 -52 22518124838388225;24167305839713 -51 22518124838388224\
    \x3b24133833135049 -52 22518124838387840;12722972174783 -52 22518124838387777;-52281139394\
    99 -51 22518124838387776;324453116803 -50 22518124838387721;10636566355209 -51 22518124838\
    387714;-2871296916669 -50 22518124838387713;152208564928971 -52 22518124838387712"
theorem prefixPageLength : rows.length = 340 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 6564).take 316) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.rows).drop 420).take
        316 := by
  have h := PrefixCheck326337.two 420 316 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 12917).take 145) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.rows.drop 117).take 145
        := by
  have h := PrefixCheck326337.one 117 145 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.prefixPageLength (by decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 461
    (certificateNumeral% "727532023479913059443417665095127750370401074563367924179995501491258\
    9032696692936255529431204297671755278575069512799913100608751114842618666816020241164581\
    32224412578538980414887470187442984193852743722")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 6564).take 316)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 12917).take 145) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge04Part0007Slice000.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge04Part0007Slice000.prefixPageLength

theorem checked : ReplayPlan326337.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice001.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice001.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice001.rows.drop 0).take 512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice016.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 512).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "344443555705 -47 123335790;2176359426\
    7465 -51 123335788;-6085439181629 -50 123335786;-33789869072453 -51 123335785;-52869830818\
    07 -51 123335782;-10007957426773 -50 123335696;17495227356411 -50 123335695;6128965586915 \
    -50 123335694;-11837324842623 -51 123335692;-9325869060575 -51 123335690;-5657246695779 -4\
    9 123335689;-155609957477 -47 123335686;18305746627635 -50 123334992;-2204884377251 -48 12\
    3334991;-34784836839171 -51 123334990;2684044459377 -49 123334986;3260211323007 -48 123334\
    960;-624649515969 -50 123334959;9623558652839 -49 123334958;14385185847373 -51 123334956;4\
    9146730915691 -50 123334954;43524456966601 -50 123334953;22588913209017 -51 123334863;2017\
    4330342131 -51 123334858;47490555785061 -51 123334857;5922258942623 -51 123334854;-1287270\
    1835523 -51 123334831;-724237853225 -47 123334826;23189124069765 -51 123334825;-1127385807\
    365 -48 123334822;7602190710949 -50 123334768;-57072002376503 -51 123334767;970987827473 -\
    48 123334766;-90812535302413 -51 123334764;60130789728015 -51 123334762;35879620175905 -5\
    0 123334761;-248142709289 -50 123334758;-10909853896957 -52 123333968;-10664045012787 -52 \
    123333967;-20198635848717 -52 123333966;2352878222113 -50 123333962;1828883805541 -52 1233\
    33936;403910494813 -47 123333935;-6060361408447 -51 123333934;-5925972107045 -51 123333932\
    \x3b5008856195935 -52 123333930;-7513258305049 -52 123333929;1569393656463 -50 123333839;8\
    214116281607 -51 123333834;-30242597345201 -51 123333833;-2426357641347 -50 123333830;-405\
    6124512281 -52 123333807;-125093119853 -47 123333802;4993555774391 -51 123333801;-14252828\
    517371 -52 123333798;-51116758846161 -52 123333744;-36876154223925 -52 123333743;-33298405\
    27919 -51 123333742;-21267584893797 -52 123333740;-986312270363 -49 123333738;-35526946680\
    65 -50 123333737;-6517531627673 -51 123333734;-6538149009307 -51 123333648;696283020787 -5\
    0 123333647;-6482315191521 -52 123333646;6222370177859 -52 123333644;-6081409509 -49 12333\
    3642;3242756509821 -52 123333641;-331998276691 -52 123333638;5879602496967 -51 116915632;-\
    1769154358257 -49 116915629;-2084045615577 -52 116915600;7778040476705 -50 116915599;-8018\
    372767863 -52 116915597;7077835827587 -52 116915596;5091531704911 -52 116915565;5423823731\
    39 -51 116915564;-26779575736035 -52 116915533;-6433361415323 -51 116915532;-112509583826\
    5 -49 116915531;4783875527039 -52 116915530;8248081065613 -52 116915469;-789008689589 -49 \
    116915468;-20542274856263 -52 116915467;2898129902967 -51 116915466;3185787748771 -51 1169\
    15464;5663480543337 -49 116915408;15157464738959 -52 116915407;14299825164403 -52 11691540\
    5;4832765072199 -50 116915404;-7389750411901 -51 116915403;2236258071381 -52 116915402;166\
    55745099467 -52 116915400;-49611076818777 -52 116915399;-1496981636967 -50 116915398;23937\
    28336429 -49 116915373;27994931903411 -52 116915372;4405555383269 -51 116915371;1189924119\
    869 -50 116915370;-823295142169 -50 116915368;13150010598391 -52 116915366;-227485862395 -\
    49 116915341;18032567308973 -52 116915340;142543094195 -47 116915339;8800995376705 -52 116\
    915338;9261546876179 -52 116915336;5091709789301 -52 116915334;-1399032310917 -48 11691530\
    9;18641710634849 -52 116915308;4790132231377 -52 116915307;7990055879373 -52 116915306;129\
    23771943847 -52 116915304;3977500511461 -51 116915302;-5620623279869 -51 116915248;-473835\
    08329 -45 116915247;7175444921675 -52 116915245;3080480300119 -52 116915244;-356892244089\
    7 -52 116915243;4472539509597 -52 116915242;10958841657721 -52 116915240;-288073391215 -5\
    2 116915239;95690147731 -48 116915238;-3251341616311 -52 116915213;-11449792335147 -52 116\
    915212;-1840476240739 -52 116915211;2712742313165 -52 116915210;3519026158539 -52 11691520\
    8;-4359590903421 -50 116915206;7724456907295 -50 116914608;16201717329897 -51 116914605;10\
    104520283521 -50 116914576;14231897987677 -51 116914575;21479639940437 -52 116914573;-5534\
    230621129 -51 116914572;5610034279859 -51 116914541;6716213583251 -51 116914540;-161984743\
    73875 -52 116914509;9603952917899 -50 116914508;6594002698019 -51 116914507;1479890097655\
    3 -52 116914506;-127904405019 -47 116914445;70850860244975 -52 116914444;-4830334100633 -5\
    0 116914443;-16777356691507 -51 116914442;-1960094311943 -50 116914440;-1150869492519 -49 \
    116914384;2054744473053 -50 116914383;5956792385529 -49 116914381;-19154574510627 -52 1169\
    14380;5049374080761 -51 116914379;-712122690119 -51 116914378;7184032880307 -50 116914376;\
    19715872874195 -52 116914375;8162169045407 -52 116914374;19871293186261 -51 116914349;-557\
    40990513211 -52 116914348;-3835323713091 -50 116914347;2549577780355 -52 116914346;-417011\
    00780839 -52 116914344;-2670870569855 -52 116914342;23983251295695 -51 116914317;-16490696\
    25237 -51 116914316;-5628436956903 -50 116914315;-7633753328519 -52 116914314;-15388419042\
    663 -52 116914312;6626206225905 -52 116914310;-6246428427 -48 116914285;-27866849855519 -5\
    1 116914284;1770247708339 -50 116914283;31615539876915 -52 116914282;-5398763348323 -52 11\
    6914280;-9379715245299 -52 116914278;-10355925323301 -51 116914224;352805577561 -45 116914\
    223;5200978841825 -51 116914221;-10985607100569 -50 116914220;7583467159893 -51 116914219;\
    5316768835687 -52 116914218;-3941182351247 -52 116914216;434962615419 -51 116914215;486573\
    1642249 -51 116914214;6848403217183 -51 116911632;2923557847489 -51 116911600;-34360581719\
    61 -51 116911599;415773008569 -47 116911536;-716928818657 -49 116911535;-1769154358257 -4\
    9 116911533;18473240485911 -52 116911504;23674366640369 -51 116911503;-8018372767863 -52 1\
    16911501;7077835827587 -52 116911500;-971051173137 -51 116911472;3167075616897 -51 1169114\
    71;5091531704911 -52 116911469;542382373139 -51 116911468;8002856096573 -50 116911440;2115\
    7645818797 -52 116911439;-47730153232387 -52 116911437;925725258621 -52 116911436;-1820717\
    828815 -49 116911435;27160450974591 -52 116911434;-18109512641437 -51 116911376;9327072608\
    5 -46 116911375;61576727694479 -52 116911373;23005497125623 -51 116911372;-29477150661483 \
    -52 116911371;-249638731209 -44 116911370;1674344948231 -49 116911368;-71810006497 -45 116\
    911344;795079930201 -52 116911343;-17863917592715 -51 116911341;-26435130639255 -52 116911\
    340;7942893912573 -51 116911339;-1765212171621 -51 116911338;-1235583881925 -51 116911336;\
    -7900760512839 -51 116911335;78833753868949 -52 116911312;4150951261043 -51 116911311;1429\
    9825164403 -52 116911309;4832765072199 -50 116911308;-7389750411901 -51 116911307;10951055\
    38101 -51 116911306;-19206325348603 -52 116911304;-42145170486331 -52 116911303;-149698163\
    6967 -50 116911302;52850679759471 -52 116911280;6268956772295 -49 116911279;-2173203191500\
    7 -52 116911277;3011648373555 -50 116911276;-277802458637 -50 116911275;16896334784913 -5\
    1 116911274;1288064765405 -51 116911272;8893778965939 -51 116911271;748088976847 -52 11691\
    1270;9268365022215 -52 116911248;1969749382677 -49 116911247;-26883253192663 -52 116911245\
    \x3b44527862277405 -52 116911244;1211168728485 -50 116911243;-8813543825155 -52 116911242;\
    1922352330285 -51 116911240;-1758385218999 -52 116911239;-1065337328731 -49 116911238;-101\
    71141844455 -51 116911216;9594396993171 -51 116911215;-6841462171925 -50 116911213;3883900\
    03933 -48 116911212;-9841660009851 -52 116911211;-17856601278231 -52 116911210;11391972245\
    011 -51 116911208;12347038278425 -52 116911207;41466197998749 -52 116911206;-562062327986\
    9 -51 116911152;-47383508329 -45 116911151;7175444921675 -52 116911149;3080480300119 -52 1\
    16911148;-3568922440897 -52 116911147;4472539509597 -52 116911146;10958841657721 -52 11691\
    1144;-288073391215 -52 116911143;95690147731 -48 116911142;44494967670669 -52 116911120;42\
    386199709867 -52 116911119;-3213704048847 -50 116911117;-6820946498903 -51 116911116;-1681\
    0329819513 -52 116911115;-5437778610961 -51 116911114;-12528881837993 -52 116911112;-11397\
    289231367 -51 116911111;10676920037457 -51 116911110;7496439009903 -51 116910608;-63669135\
    486237 -52 116910576;-5698803714883 -51 116910575;1512590333219 -49 116910512;624140451390\
    3 -49 116910511;16201717329897 -51 116910509;-36963286629927 -51 116910480;7323666343083 -\
    51 116910479;21479639940437 -52 116910477;-5534230621129 -51 116910476;-17603137937 -46 11\
    6910448;-16994470195797 -51 116910447;5610034279859 -51 116910445;6716213583251 -51 116910\
    444;3608615668709 -49 116910416;74424189770491 -52 116910415;24754450036203 -52 116910413;\
    6138355619131 -50 116910412;576587909631 -51 116910411;-29807577649399 -52 116910410;-5189\
    499475031 -49 116910352;10397239591427 -51 116910351;-4686952246439 -51 116910349;-6158325\
    692717 -52 116910348;-14352046637633 -51 116910347;13115384483441 -51 116910346;-247811178\
    00163 -52 116910344;-2031960444135 -52 116910320;-467902218423 -50 116910319;-202607854498\
    5 -51 116910317;-14315480111471 -50 116910316;-15736055629037 -51 116910315;132145004839 -\
    48 116910314;-43408779407337 -52 116910312;-18798981842483 -51 116910311;38550298207661 -5\
    2 116910288;1822418950339 -49 116910287;5956792385529 -49 116910285;-19154574510627 -52 11\
    6910284;5049374080761 -51 116910283;500076723509 -51 116910282;31006910259429 -51 11691028\
    0;39909239787973 -52 116910279;8162169045407 -52 116910278;51693919253347 -51 116910256;-7\
    4041077460329 -52 116910255;-337415553365 -51 116910253;40617655599389 -52 116910252;23842\
    721933787 -51 116910251;-26524701407259 -52 116910250;-63407262584387 -52 116910248;-59727\
    25763007 -52 116910247;8639219133053 -52 116910246;25996220498251 -50 116910224;2853042908\
    4749 -52 116910223;-910921079313 -49 116910221;-1899054810259 -47 116910220;-1632496465413\
    3 -50 116910219;-10820234820721 -52 116910218;-31663879305723 -52 116910216;-388212889908\
    7 -50 116910215;32952682167455 -52 116910214;-4604813204395 -49 116910192;-41309470691063 \
    -52 116910191;3230680682341 -49 116910189;-17951523581567 -51 116910188;-5281355797389 -5\
    1 116910187;8522967761731 -50 116910186;-10861077326009 -51 116910184;-20794858869921 -51 \
    116910183;19491253091013 -52 116910182;-10355925323301 -51 116910128;352805577561 -45 1169\
    10127;5200978841825 -51 116910125;-10985607100569 -50 116910124;7583467159893 -51 11691012\
    3;5316768835687 -52 116910122;-3941182351247 -52 116910120;434962615419 -51 116910119;4865\
    731642249 -51 116910118;772765640137 -51 116909488;6848403217183 -51 116909485;18527319440\
    29 -49 116909456;8118285686959 -51 116909455;2923557847489 -51 116909453;-3436058171961 -5\
    1 116909452;-971051173137 -51 116909421;3167075616897 -51 116909420;2765211722485 -50 1169\
    09389;1092190434627 -47 116909388;-347810995275 -48 116909387;43704248921 -43 116909386;21\
    38702668249 -49 116909325;29146195118699 -51 116909324;-2233718951305 -50 116909323;-34851\
    887497719 -51 116909322;3511592044153 -51 116909320;-2201925663177 -52 116909264;-52016707\
    5877 -46 116909263;-71810006497 -45 116909261;795079930201 -52 116909260;7942893912573 -5\
    1 116909259;-3576471338421 -52 116909258;-2395827388245 -48 116909256;3732953166223 -51 11\
    6909255;-7900760512839 -51 116909254;1496102644129 -49 116909229;34203315769169 -52 116909\
    228;-4961160300543 -51 116909227;14516486545175 -51 116909226;2934655049743 -51 116909224;\
    2692818155167 -51 116909222;-1974375158911 -49 116909197;5281661253731 -49 116909196;70823\
    974925 -50 116909195;-4403634800465 -50 116909194;-5416842215609 -52 116909192;-3843198409\
    537 -50 116909190;-12661807700969 -51 116909165;6761323414421 -52 116909164;-365794806030\
    7 -50 116909163;-6461664289401 -50 116909162;9860172546175 -52 116909160;11464558813563 -5\
    0 116909158;4361436636449 -49 116909069;5024262380901 -49 116909068;-7484926789387 -51 116\
    909067;-13588299535087 -52 116909066;-4011976999133 -50 116909064;1999703153233 -49 116909\
    062;-4699276240857 -50 116908464;7496439009903 -51 116908461;-32206709141357 -51 116908432\
    \x3b-3454115822297 -50 116908431;-63669135486237 -52 116908429;-5698803714883 -51 11690842\
    8;-17603137937 -46 116908397;-16994470195797 -51 116908396;34910924879875 -51 116908365;60\
    561800575419 -52 116908364;-1504353697097 -49 116908363;-1393952457061 -47 116908362;-2339\
    8479666259 -51 116908301;-28107353377419 -51 116908300;-4691378436367 -51 116908299;747318\
    5293737 -49 116908298;-16940740552391 -52 116908296;43705097057843 -52 116908240;-63626933\
    41923 -49 116908239;-2031960444135 -52 116908237;-467902218423 -50 116908236;-157360556290\
    37 -51 116908235;567339863085 -49 116908234;-10131090409707 -52 116908232;10096683456889 -\
    51 116908231;-18798981842483 -51 116908230;31485210513721 -51 116908205;22317568652271 -5\
    2 116908204;31513369359969 -51 116908203;-14537139593807 -51 116908202;-5426540450887 -50 \
    116908200;5337363939901 -52 116908198;24365505383555 -51 116908173;-28941185593065 -52 116\
    908172;-5348263848615 -49 116908171;-1593240746101 -51 116908170;-4068865065765 -50 116908\
    168;5398980172601 -51 116908166;-85102479075 -45 116908141;-21478818143159 -52 116908140;-\
    8821851214067 -51 116908139;2476331170009 -52 116908138;-16323391303695 -52 116908136;-635\
    9374701765 -51 116908134;-36133163179749 -51 116907408;38012938667547 -51 116907407;-31114\
    100048375 -51 116907405;24829720774553 -52 116907404;3504325307695 -49 116907372;191118635\
    87561 -50 116907181;75221533411203 -52 116907180;5533463746945 -51 116907179;2548100173926\
    5 -52 116907178;26143153527243 -52 116907173;-4699306249801 -49 116907149;50098595166871 -\
    51 116907148;-27444482599415 -51 116907147;-89448262782531 -52 116907146;-37433699864393 -\
    52 116907144;-17509245574831 -52 116907141;115387426757513 -52 116907140;4067016534845 -5\
    1 116907056;-43560137474469 -51 116907055;29254235247 -43 116907053;-34847474308345 -52 11\
    6907052;26842375259 -42 116907051;-2164522250263 -51 116907050;-5537782580687 -51 11690704\
    8;7642710106155 -50 116907047;-7800209067159 -51 116907046;-16874604870981 -52 116907045;4\
    3749589404349 -52 116907044;26327261067581 -51 116907042;-336155156295 -47 116907041;55120\
    7028677 -47 116907020;-730230977967 -49 116907019;8283396274001 -50 116907013;-24681190840\
    493 -52 116907012;4142496392853 -50 116907009;9152712041195 -50 116907008;-622659405327 -4\
    9 116906384;19564254252957 -51 116906383;56809204675955 -52 116906381;5084793535597 -50 11\
    6906380;-184991049927 -49 116906348;29659406623947 -52 116906157;-5986763073547 -50 116906\
    156;9121685864753 -50 116906155;-16129973072369 -52 116906154;-8871195764015 -51 116906149\
    \x3b10528130237345 -52 116906125;21335677418673 -50 116906124;-1092217757233 -48 116906123\
    \x3b-743625043397 -52 116906122;7429668372883 -52 116906120;25904977842097 -52 116906117;8\
    074591696951 -52 116906116;7917753905905 -49 116906032;-10392708289499 -50 116906031;-1208\
    3783432863 -51 116906029;-25531225779891 -51 116906028;1067430932879 -51 116906027;-399391\
    69403555 -51 116906026;11553907113021 -51 116906024;33431146480645 -52 116906023;163321240\
    24099 -52 116906022;-7898239603507 -52 116906021;28210250988971 -52 116906020;-70938569459\
    67 -52 116906018;-4954209398141 -52 116906017;-42382491500765 -52 116898989;5455889853924\
    1 -52 116898986"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 1024).take 488) =
      (EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice002.rows.drop 0).take 488 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 488
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice016.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 834
    (certificateNumeral% "119141241992388137198957909439485735168996523197995001727065708356207\
    9586392350570665372576275152333890964127218479258848428255416316187057335339924481734803\
    1116358715923457037732661892681045993310906527114469071486474105999396502597301284756648\
    6583329842404357838065040799274430494231054871803053925608019285")
    (EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.rows.take 346)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 1024).take 488) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1706736790001 -50 116898981;497636561\
    8745 -49 116898925;-5033727908241 -50 116898924;9414134400685 -50 116898922;-556872893302\
    9 -52 116898920;-51883505814809 -52 116898917;3010114420185 -51 116898915;-9643458306757 -\
    52 116898858;15993900100169 -52 116898856;3542516565541 -51 116898855;-3864398815557 -51 1\
    16898853;2039730221917 -51 116898851;12207697604457 -51 116898850;7961470942299 -52 116898\
    849;-2203815286593 -49 116898829;9104030859705 -52 116898828;-5982329335039 -50 116898827;\
    3456888044381 -52 116898821;-13330386772847 -51 116898819;8718202017403 -52 116898817;-988\
    7753409341 -52 116784560;4496727508811 -51 116784559;2514184980939 -51 116784557;-65167641\
    43833 -52 116784528;4728726115625 -50 116784527;3785583247517 -51 116784525;1039523558807\
    5 -52 116784524;720241441983 -49 116784493;-5706365389287 -51 116784492;-8136725764111 -5\
    2 116784464;3974391016163 -52 116784463;770450004255 -50 116784461;-9480085717243 -52 1167\
    84460;-2261419929917 -50 116784459;-6651910190025 -52 116784458;-3614820460527 -51 1167844\
    00;-11621727330753 -52 116784399;-1582384627869 -51 116784397;-2288261796407 -50 116784396\
    \x3b-1086833807553 -52 116784395;8580728327509 -52 116784394;-6044910712655 -51 116784392;\
    -33887168512837 -52 116784336;-17676169908555 -52 116784335;-3637955099291 -51 116784333;-\
    2714175134691 -52 116784332;3105766076813 -52 116784331;-31758996283921 -52 116784330;-424\
    1331672741 -50 116784328;-3848828857313 -50 116784326;-314647180049 -51 116784304;12696145\
    511755 -52 116784303;1904989088147 -50 116784301;11610091701 -52 116784300;2040411322457 -\
    52 116784299;-1507531752585 -51 116784298;783228406319 -52 116784296;242981797583 -50 1167\
    84294;6748279728781 -51 116784272;1261346142093 -49 116784271;-9906342321547 -52 116784269\
    \x3b-6640472850657 -52 116784268;2543351897603 -50 116784267;-4224202655331 -50 116784266;\
    -13382107776315 -52 116784264;2017260131205 -51 116784262;6248844547679 -52 116784240;1187\
    8022939859 -52 116784239;-4131751059711 -52 116784237;-14949721982607 -52 116784236;-67770\
    01093707 -52 116784235;-76726801399 -45 116784234;-5554671234867 -52 116784232;-8276723725\
    491 -52 116784230;2179444691253 -52 116784176;-4181653900985 -52 116784175;-5603462528593 \
    -51 116784173;775278011509 -50 116784172;-1434241205273 -50 116784171;-3883131051489 -51 1\
    16784170;2068916369033 -52 116784168;-4945139881833 -52 116784166;12907335372391 -52 11678\
    4144;4131010463003 -52 116784143;-1203344577067 -52 116784141;-13682773409787 -52 11678414\
    0;-1275891576365 -52 116784139;92620226387 -48 116784138;8909102296321 -52 116784136;21606\
    0261669 -49 116784134;-984920195047 -47 116783536;6748687912263 -51 116783535;147659812138\
    49 -52 116783533;-15949280208357 -52 116783504;10458732742669 -52 116783503;5416562951273 \
    -52 116783501;16599645601831 -52 116783500;21440295185739 -52 116783469;-1481164859807 -4\
    8 116783468;-10714839291405 -51 116783440;-2598997715907 -51 116783439;-2512595378957 -50 \
    116783437;3110672822653 -51 116783436;544321789797 -51 116783435;-341356097059 -50 1167834\
    34;-19156002482267 -52 116783376;-16018546929205 -52 116783375;822725201003 -52 116783373;\
    35568008950691 -52 116783372;-11964700691981 -52 116783371;19358415256193 -51 116783370;11\
    746666928219 -52 116783368;-16957923771555 -51 116783312;-11044606740011 -50 116783311;159\
    98768566423 -52 116783309;6740601785411 -51 116783308;-3985300196297 -51 116783307;-819453\
    759249 -52 116783306;-12258245248125 -52 116783304;-8334282957675 -52 116783302;-192985136\
    4053 -51 116783280;-29911163423191 -52 116783279;-5436127133119 -50 116783277;281006725757\
    9 -51 116783276;3684673756445 -51 116783275;14553909450771 -52 116783274;10084549093159 -5\
    2 116783272;8382863142955 -51 116783270;-8781162541181 -52 116783248;-7750063878383 -52 11\
    6783247;586392590001 -49 116783245;2772775663237 -50 116783244;5966171214887 -50 116783243\
    \x3b-6379590295987 -51 116783242;-8815564547071 -51 116783240;-1609788682497 -52 116783238\
    \x3b2606886000007 -52 116783216;-1585678636269 -49 116783215;-6577639509609 -52 116783213;\
    -4391242518057 -50 116783212;-5690175130917 -50 116783211;-2341808850673 -49 116783210;457\
    8451786353 -52 116783208;-1158807455355 -50 116783206;-65905598549 -49 116783152;-22336930\
    40143 -51 116783151;7029218340519 -51 116783149;11664043876803 -52 116783148;-636364188731\
    1 -51 116783147;8790002295907 -52 116783146;12801501333667 -52 116783144;-1653562052955 -5\
    2 116783142;1332273294941 -51 116782512;7252016431903 -52 116782511;10011843092851 -51 116\
    782509;-62712567883 -44 116782480;8884322288127 -52 116782479;24145274649519 -51 116782477\
    \x3b-7291587217757 -52 116782476;16324588462589 -52 116782445;-33205671245533 -52 11678244\
    4;-967166270417 -52 116782416;-5843726600735 -51 116782415;-25342446733677 -51 116782413;8\
    804556877253 -50 116782412;6514419030203 -52 116782411;976687689893 -51 116782410;-1045142\
    7267647 -50 116782352;56211680519017 -52 116782351;-6660042617655 -51 116782349;2657368716\
    557 -49 116782348;462747925599 -51 116782347;-1012928697277 -52 116782346;-2247803193149 -\
    52 116782344;2591467130279 -49 116782288;20146966282681 -51 116782287;6120410856781 -52 11\
    6782285;-17320687670795 -51 116782284;-521751028773 -49 116782283;6338824307549 -51 116782\
    282;6513059760125 -52 116782280;2667395351225 -52 116782278;-3341417177589 -52 116782256;-\
    24538972025453 -51 116782255;-2810411719331 -52 116782253;16356848677843 -52 116782252;344\
    5711041355 -52 116782251;-35483201146865 -52 116782250;-416142149399 -46 116782248;-102792\
    88388891 -50 116782246;24618655399251 -52 116782224;4383202394061 -49 116782223;1842907254\
    4337 -52 116782221;5904510935951 -52 116782220;20422903201181 -52 116782219;382354874533 -\
    46 116782218;-6626005977919 -51 116782216;-10844852289409 -51 116782214;-1995020223947 -5\
    1 116782192;-1371191207465 -49 116782191;8505634630937 -51 116782189;-4893612678091 -52 11\
    6782188;3606086049939 -49 116782187;4484289853523 -51 116782186;-28051931188869 -52 116782\
    184;-50129649827567 -52 116782182;-3644120620259 -49 116782096;3685772032969 -52 116782095\
    \x3b-6172183035447 -52 116782093;-8509751981985 -52 116782092;1212757352185 -50 116782091;\
    -4273927691277 -51 116782090;-29252913875115 -52 116782088;-1023074735329 -51 116782086;-1\
    3694232147221 -51 116781488;-57797840399537 -51 116781487;1212469876047 -50 116781485;1263\
    7144208497 -52 116781456;239628705913 -47 116781455;-1692339873267 -51 116781453;964492519\
    7047 -51 116781452;1676510590761 -48 116781421;-14702166896887 -51 116781420;2737563252634\
    5 -51 116781392;71632139400321 -52 116781391;-22560990412015 -52 116781389;5038164724561 -\
    49 116781388;13516714612225 -51 116781387;-52054278969929 -52 116781386;-4637910551997 -5\
    2 116781328;-7597358991011 -49 116781327;-20999588456021 -50 116781325;4944083626303 -51 1\
    16781324;3786743768779 -49 116781323;-9368511279077 -51 116781322;-10064758858981 -50 1167\
    81320;18555779202829 -52 116781264;7977890843049 -52 116781263;37857955091717 -52 11678126\
    1;-87406832248691 -52 116781260;10103420054129 -52 116781259;-50210495387691 -52 116781258\
    \x3b-135634753815781 -52 116781256;-9179702588973 -49 116781254;-21921339435091 -52 116781\
    232;-24096922975661 -51 116781231;5086674183097 -50 116781229;-24483927397299 -51 11678122\
    8;10721444254459 -50 116781227;-9617680873029 -51 116781226;-66479148333829 -52 116781224;\
    20412503896099 -52 116781222;7903232599275 -49 116781200;43171325852911 -52 116781199;-309\
    16445791245 -51 116781197;15736927709789 -51 116781196;15238502863551 -50 116781195;106824\
    283303 -45 116781194;419056587805 -49 116781192;66964431489285 -52 116781190;-228521888774\
    9 -51 116781168;36739530379349 -52 116781167;6572514965753 -52 116781165;-15830190962021 -\
    51 116781164;-8903283157917 -52 116781163;-49321280390527 -52 116781162;-14996799464787 -5\
    1 116781160;868493385393 -52 116781158;-9887753409341 -52 116780464;4496727508811 -51 1167\
    80463;2514184980939 -51 116780461;-6516764143833 -52 116780432;4728726115625 -50 116780431\
    \x3b3785583247517 -51 116780429;10395235588075 -52 116780428;720241441983 -49 116780397;-5\
    706365389287 -51 116780396;-8136725764111 -52 116780368;3974391016163 -52 116780367;770450\
    004255 -50 116780365;-9480085717243 -52 116780364;-2261419929917 -50 116780363;-6651910190\
    025 -52 116780362;-3614820460527 -51 116780304;-11621727330753 -52 116780303;-158238462786\
    9 -51 116780301;-2288261796407 -50 116780300;-1086833807553 -52 116780299;8580728327509 -5\
    2 116780298;-6044910712655 -51 116780296;-33887168512837 -52 116780240;-17676169908555 -5\
    2 116780239;-3637955099291 -51 116780237;-2714175134691 -52 116780236;3105766076813 -52 11\
    6780235;-31758996283921 -52 116780234;-4241331672741 -50 116780232;-3848828857313 -50 1167\
    80230;-314647180049 -51 116780208;12696145511755 -52 116780207;1904989088147 -50 116780205\
    \x3b11610091701 -52 116780204;2040411322457 -52 116780203;-1507531752585 -51 116780202;783\
    228406319 -52 116780200;242981797583 -50 116780198;6748279728781 -51 116780176;12613461420\
    93 -49 116780175;-9906342321547 -52 116780173;-6640472850657 -52 116780172;2543351897603 -\
    50 116780171;-4224202655331 -50 116780170;-13382107776315 -52 116780168;2017260131205 -51 \
    116780166;6248844547679 -52 116780144;11878022939859 -52 116780143;-4131751059711 -52 1167\
    80141;-14949721982607 -52 116780140;-6777001093707 -52 116780139;-76726801399 -45 11678013\
    8;-5554671234867 -52 116780136;-8276723725491 -52 116780134;2179444691253 -52 116780080;-4\
    181653900985 -52 116780079;-5603462528593 -51 116780077;775278011509 -50 116780076;-143424\
    1205273 -50 116780075;-3883131051489 -51 116780074;2068916369033 -52 116780072;-4945139881\
    833 -52 116780070;12907335372391 -52 116780048;4131010463003 -52 116780047;-1203344577067 \
    -52 116780045;-13682773409787 -52 116780044;-1275891576365 -52 116780043;92620226387 -48 1\
    16780042;8909102296321 -52 116780040;216060261669 -49 116780038;-984920195047 -47 11677944\
    0;6748687912263 -51 116779439;14765981213849 -52 116779437;-15949280208357 -52 116779408;1\
    0458732742669 -52 116779407;5416562951273 -52 116779405;16599645601831 -52 116779404;21440\
    295185739 -52 116779373;-1481164859807 -48 116779372;-10714839291405 -51 116779344;-259899\
    7715907 -51 116779343;-2512595378957 -50 116779341;3110672822653 -51 116779340;54432178979\
    7 -51 116779339;-341356097059 -50 116779338;-19156002482267 -52 116779280;-16018546929205 \
    -52 116779279;822725201003 -52 116779277;35568008950691 -52 116779276;-11964700691981 -52 \
    116779275;19358415256193 -51 116779274;11746666928219 -52 116779272;-16957923771555 -51 11\
    6779216;-11044606740011 -50 116779215;15998768566423 -52 116779213;6740601785411 -51 11677\
    9212;-3985300196297 -51 116779211;-819453759249 -52 116779210;-12258245248125 -52 11677920\
    8;-8334282957675 -52 116779206;-1929851364053 -51 116779184;-29911163423191 -52 116779183;\
    -5436127133119 -50 116779181;2810067257579 -51 116779180;3684673756445 -51 116779179;14553\
    909450771 -52 116779178;10084549093159 -52 116779176;8382863142955 -51 116779174;-87811625\
    41181 -52 116779152;-7750063878383 -52 116779151;586392590001 -49 116779149;2772775663237 \
    -50 116779148;5966171214887 -50 116779147;-6379590295987 -51 116779146;-8815564547071 -51 \
    116779144;-1609788682497 -52 116779142;2606886000007 -52 116779120;-1585678636269 -49 1167\
    79119;-6577639509609 -52 116779117;-4391242518057 -50 116779116;-5690175130917 -50 1167791\
    15;-2341808850673 -49 116779114;4578451786353 -52 116779112;-1158807455355 -50 116779110;-\
    65905598549 -49 116779056;-2233693040143 -51 116779055;7029218340519 -51 116779053;1166404\
    3876803 -52 116779052;-6363641887311 -51 116779051;8790002295907 -52 116779050;12801501333\
    667 -52 116779048;-1653562052955 -52 116779046;1332273294941 -51 116778416;7252016431903 -\
    52 116778415;10011843092851 -51 116778413;-62712567883 -44 116778384;8884322288127 -52 116\
    778383;24145274649519 -51 116778381;-7291587217757 -52 116778380;16324588462589 -52 116778\
    349;-33205671245533 -52 116778348;-967166270417 -52 116778320;-5843726600735 -51 116778319\
    \x3b-25342446733677 -51 116778317;8804556877253 -50 116778316;6514419030203 -52 116778315;\
    976687689893 -51 116778314;-10451427267647 -50 116778256;56211680519017 -52 116778255;-666\
    0042617655 -51 116778253;2657368716557 -49 116778252;462747925599 -51 116778251;-101292869\
    7277 -52 116778250;-2247803193149 -52 116778248;2591467130279 -49 116778192;2014696628268\
    1 -51 116778191;6120410856781 -52 116778189;-17320687670795 -51 116778188;-521751028773 -4\
    9 116778187;6338824307549 -51 116778186;6513059760125 -52 116778184;2667395351225 -52 1167\
    78182;-3341417177589 -52 116778160;-24538972025453 -51 116778159;-2810411719331 -52 116778\
    157;16356848677843 -52 116778156;3445711041355 -52 116778155;-35483201146865 -52 116778154\
    \x3b-416142149399 -46 116778152;-10279288388891 -50 116778150;24618655399251 -52 116778128\
    \x3b4383202394061 -49 116778127;18429072544337 -52 116778125;5904510935951 -52 116778124;2\
    0422903201181 -52 116778123;382354874533 -46 116778122;-6626005977919 -51 116778120;-10844\
    852289409 -51 116778118;-1995020223947 -51 116778096;-1371191207465 -49 116778095;85056346\
    30937 -51 116778093;-4893612678091 -52 116778092;3606086049939 -49 116778091;448428985352\
    3 -51 116778090;-28051931188869 -52 116778088;-50129649827567 -52 116778086;-364412062025\
    9 -49 116778000;3685772032969 -52 116777999;-6172183035447 -52 116777997;-8509751981985 -5\
    2 116777996;1212757352185 -50 116777995;-4273927691277 -51 116777994;-29252913875115 -52 1\
    16777992;-1023074735329 -51 116777990;-5353244187505 -50 116777488;1208243290253 -50 11677\
    7456;-41556068073 -42 116777392;-67799874133429 -51 116777391;2278275014661 -51 116777389;\
    37153006556157 -52 116777360;239628705913 -47 116777359;-4182099192899 -51 116777357;96449\
    25197047 -51 116777356;-12934167564263 -50 116777328;2419916756545 -48 116777327;110918265\
    14267 -51 116777325;-12014017978731 -50 116777324;-6029356024587 -49 116777323;25792561175\
    71 -49 116777296;110142582602979 -52 116777295;13524168289717 -52 116777293;68372022349 -5\
    0 116777292;888912588321 -47 116777291;-52054278969929 -52 116777290;23979077773055 -52 11\
    6777232;-7597358991011 -49 116777231;-21905558203131 -50 116777229;4944083626303 -51 11677\
    7228;5356699723491 -50 116777227;-12575254084187 -49 116777226;-10064758858981 -50 1167772\
    24;11602225512875 -52 116777168;-11338827223263 -52 116777167;36111639241405 -52 116777165\
    \x3b-132664805814923 -52 116777164;34754428087717 -52 116777163;-100150694991549 -52 11677\
    7162;-206561936979493 -52 116777160;-62474596392005 -51 116777158;9434938661995 -52 116777\
    136;-10400966198907 -51 116777135;24882701061297 -51 116777133;10506527315523 -51 11677713\
    2;49863798666911 -51 116777131;-9617680873029 -51 116777130;-111644588280661 -52 116777128\
    \x3b-432895945425 -52 116777126;3777300550915 -50 116777104;51218755688689 -52 116777103;-\
    14391434035351 -49 116777101;1949801433583 -50 116777100;3973407501201 -49 116777099;-1080\
    9015668211 -51 116777098;-1959990014913 -51 116777096"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 1512).take 386) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice003.rows).drop 488).take
        386 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 488 386 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice016.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 892
    (certificateNumeral% "119846208990821060515277309933231433123208498747013630080310162346326\
    9928820275350774377822524287597495619146600431645228819252577383911071110146446969822088\
    8534206657230290217090189275266122159264016014020545799368476191630207647014022984770544\
    7631275397168400284865205222163792782242589873574937510854175402")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.rows.drop 346).take 506)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 1512).take 386) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3570631443121 -52 116777094;-1234831\
    7581713 -49 116777093;-21342994865303 -51 116777092;3225878003531 -51 116777072;3673953037\
    9349 -52 116777071;-4001451197861 -52 116777069;-15830190962021 -51 116777068;-33245039884\
    433 -52 116777067;-98380094942175 -52 116777066;-14996799464787 -51 116777064;-66711244759\
    513 -52 116777062;4332228173111 -51 116777061;21763594267465 -51 116777060;735592936321 -5\
    1 116776464;26916039737609 -52 116776432;644477096477 -49 116776431;58825271982129 -52 116\
    776368;-100275439431961 -52 116776367;1041475608417 -52 116776365;-4125257105635 -49 11677\
    6336;541321464597 -52 116776335;-3035107657243 -50 116776333;8695300237197 -50 116776332;5\
    943479941243 -51 116776304;-9622002863785 -51 116776303;141310559639 -50 116776301;-171185\
    27341773 -52 116776300;17004839773003 -52 116776272;12369748352457 -52 116776271;134423092\
    70199 -52 116776269;5470852744599 -49 116776268;67617274923045 -52 116776267;635919467512\
    5 -49 116776266;6729855159399 -52 116776208;-2534889437541 -51 116776207;4039874365323 -5\
    1 116776205;-40625305668509 -52 116776204;-5558208538533 -52 116776203;-13178484916249 -5\
    2 116776202;-26952141861759 -52 116776200;-3958477172167 -49 116776144;-12535339993129 -5\
    2 116776143;-14998878525967 -52 116776141;-36746143016643 -51 116776140;-22567840283707 -5\
    2 116776139;25206461463749 -51 116776138;-18227191681253 -51 116776136;7906836596079 -51 1\
    16776134;76452067214839 -52 116776112;7256563936421 -50 116776111;14974586203659 -52 11677\
    6109;-13868169220703 -52 116776108;-13555329130015 -52 116776107;-500267532721 -51 1167761\
    06;3340529735513 -50 116776104;14059167114543 -51 116776102;-31316178396053 -52 116776101;\
    -65755847031483 -52 116776080;-2976002986985 -52 116776079;3480751735719 -49 116776077;703\
    4375828659 -49 116776076;-15996389432977 -50 116776075;-77953327730097 -52 116776074;-4588\
    0897993017 -52 116776072;10684441919 -47 116776070;-30313497506735 -52 116776069;188450115\
    05309 -51 116776068;-7240919547853 -52 116776016;-16342456435411 -52 116776015;-1384748664\
    577 -49 116776013;2033759481899 -51 116776012;-2739711679291 -49 116776011;15786309457801 \
    -51 116776010;-1327589266247 -49 116776008;-3954927101609 -51 116776006;14703406745369 -5\
    2 116776005;-8665564195683 -50 116776004;7244942455959 -51 116776002;-65756703484629 -52 1\
    16775984;-45212526600581 -51 116775983;5755636460303 -50 116775981;-36106282824897 -52 116\
    775980;9647014217119 -52 116775979;-2162022510193 -51 116775978;-7006118695191 -50 1167759\
    76;-37756625460353 -52 116775974;-11477166016453 -50 116775973;-21889860892699 -52 1167759\
    72;-34519266526929 -52 116775970;-336155156295 -47 116775969;-8365236609365 -50 116775952;\
    24960898974649 -51 116775951;8521644109011 -51 116775949;-46104720810309 -52 116775948;-44\
    920840925435 -52 116775947;-54360513601269 -52 116775946;25306281804641 -51 116775944;-131\
    82982075793 -52 116775942;61379579795811 -52 116775941;-16378888096235 -50 116775940;-9617\
    032735 -40 116775938;-1308013145003 -48 116775937;-3421273899881 -50 116775936;24381298742\
    897 -51 116775440;41851958562969 -52 116775408;-2493140159371 -50 116775407;6595486293303 \
    -50 116775344;-3073113839321 -51 116775343;-14981573861865 -51 116775341;-25496635210129 -\
    51 116775312;-3896337942061 -52 116775311;26931698156243 -51 116775309;3036531635879 -49 1\
    16775308;16404826093723 -51 116775280;5130946129387 -49 116775279;-5635234625079 -52 11677\
    5277;-4010839232765 -52 116775276;-59452358632305 -52 116775248;-10126829972007 -52 116775\
    247;-55949452396695 -52 116775245;-6863664609073 -52 116775244;23018625430067 -52 11677524\
    3;2168993429703 -50 116775242;-1414740182725 -48 116775184;-10693601566585 -50 116775183;-\
    15298559915709 -52 116775181;-464538155679 -51 116775180;20375550939731 -52 116775179;-256\
    1001640695 -50 116775178;27574507130417 -52 116775176;400799667995 -50 116775120;361112347\
    54937 -51 116775119;25246621894309 -51 116775117;-14506025781291 -52 116775116;-1116724952\
    0629 -52 116775115;23835434091077 -52 116775114;-5795084501215 -52 116775112;-337847278831\
    09 -52 116775110;668702380687 -47 116775088;-9813755902337 -49 116775087;-27322628097137 -\
    51 116775085;2257564176273 -48 116775084;618603725371 -50 116775083;-3474022331843 -52 116\
    775082;-4061286220953 -51 116775080;3784713444967 -52 116775078;-3225717688389 -52 1167750\
    77;-18047682972473 -52 116775056;10093401127537 -51 116775055;-18543363435805 -51 11677505\
    3;40823931308081 -52 116775052;-26521012439703 -52 116775051;14508300660017 -51 116775050;\
    63986888750891 -52 116775048;6427337209913 -51 116775046;55255311490085 -52 116775045;8409\
    754168079 -51 116775044;-13517442023921 -52 116774992;34778900050051 -52 116774991;3757866\
    87563 -50 116774989;-16943143903207 -51 116774988;-1594051238101 -51 116774987;-2634909773\
    0379 -52 116774986;-731968603317 -49 116774984;33431146480645 -52 116774982;-3489613867873\
    3 -52 116774981;-26837586229345 -52 116774980;-5133527178041 -52 116774978;19270518540479 \
    -52 116774960;-73438393635505 -52 116774959;18214439309035 -52 116774957;-32879346146005 -\
    51 116774956;19399510791941 -51 116774955;-13064035083921 -52 116774954;-6532107307229 -5\
    1 116774952;-9032140546171 -51 116774950;-7987029241127 -51 116774949;42390789335993 -52 1\
    16774948;-3519252240385 -52 116774946;-4954209398141 -52 116774945;8748875582075 -52 11677\
    4319;-10614929833797 -50 116774317;7980037833353 -50 116774288;48643972993609 -52 11677428\
    7;14290243911179 -52 116774285;-242328730443 -52 116774284;-6286439173299 -51 116774253;-1\
    9030739567749 -52 116774252;-47046241747219 -52 116774064;-1147402603879 -51 116774063;366\
    58065213763 -52 116774061;-36235894513861 -52 116774060;-2025989633951 -49 116774059;-5473\
    677014015 -51 116774058;-1764417724715 -52 116774053;36106201323491 -51 116774032;74521922\
    114301 -52 116774031;-17916539239691 -51 116774029;31667707621659 -52 116774028;-159384058\
    62559 -51 116774027;73119480592117 -51 116774026;10022041133419 -51 116774024;460480927551\
    31 -52 116774021;70906560173879 -52 116774020;10228393533497 -51 116773968;23704747719829 \
    -52 116773967;-24836932257133 -51 116773965;5001012738067 -52 116773964;-33422619454445 -5\
    2 116773963;-5008058702289 -50 116773962;-3744797934969 -52 116773960;3660825120269 -51 11\
    6773958;7028764221529 -49 116773957;8583401220629 -50 116773956;21383871845319 -51 1167739\
    54;243971438111 -47 116773901;20803652233141 -50 116773900;-15213095846433 -52 116773899;3\
    3648248757685 -52 116773893;3472370188705 -52 116773892;1297355322561 -51 116773890;-16883\
    61624197 -48 116773888;-10900211563217 -51 116773295;10188692282015 -50 116773293;-1651135\
    3656943 -52 116773264;-27053393472993 -52 116773263;-4294838262527 -52 116773261;701560657\
    9805 -50 116773260;-5237019523451 -50 116773229;402003240483 -48 116773228;-6649628012701\
    5 -52 116773040;25493365603167 -52 116773039;4405100524231 -48 116773037;12415442416405 -5\
    0 116773036;-12098739493751 -52 116773035;7776290007671 -50 116773034;-1378879450747 -52 1\
    16773029;-9051280692221 -49 116773008;-38126032959465 -52 116773007;1141323048701 -52 1167\
    73005;-13287616153809 -51 116773004;6350142858891 -52 116773003;43623945974019 -51 1167730\
    02;26549359136999 -52 116773000;30300884331879 -51 116772997;-6484539097481 -51 116772996;\
    14022624436029 -51 116772944;-998180381401 -49 116772943;-7995962915165 -49 116772941;1535\
    845025199 -52 116772940;-398711742371 -50 116772939;-6284068637845 -51 116772938;-41442867\
    54729 -50 116772936;5076672367251 -49 116772933;5313822019197 -52 116772932;-129950896790\
    3 -51 116772930;-27423625137257 -52 116772240;287888019167 -50 116772239;25043884733889 -5\
    1 116772237;2748238945663 -50 116772236;-44587887564777 -52 116772204;18450108351887 -50 1\
    16772016;-10661721224583 -51 116772015;-45123693614279 -52 116772013;-25163143750249 -52 1\
    16772012;3025627795799 -51 116772011;-57537436376421 -52 116772010;419518487663 -51 116772\
    005;-7673523793883 -49 116771984;23233244867513 -52 116771983;-2652221785215 -52 116771981\
    \x3b41692454216055 -51 116771980;-15997740671957 -52 116771979;45345151465331 -52 11677197\
    8;37094345330807 -52 116771976;9029560597715 -52 116771973;35114437318137 -52 116771972;-4\
    725666604717 -51 116771888;-14856615226655 -51 116771887;-32723954319269 -51 116771885;-16\
    257687042519 -52 116771884;-10101854582951 -50 116771883;-954542984473 -51 116771882;25308\
    030574575 -52 116771880;-22156207326035 -52 116771878;-29945362180911 -51 116771877;413806\
    323453 -47 116771876;7906836596079 -51 116771873;7183889411699 -48 116771855;-327268833302\
    57 -52 116771852;-44789470102423 -52 116771851;67304918548195 -52 116771845;4993942977180\
    1 -51 116771844;15403101614993 -52 116771841;4597727391741 -50 116771840;-14374501889251 -\
    51 116771216;1121101009939 -52 116771215;-2945808363469 -52 116771213;-13005034389543 -51 \
    116771212;-2041536364607 -50 116771180;61161690701791 -52 116770992;7389489520877 -50 1167\
    70991;-543830245869 -49 116770989;-48874845934195 -52 116770988;-8619695007821 -52 1167709\
    87;39195597726383 -52 116770986;2168993429703 -50 116770981;-8569415550873 -49 116770960;-\
    7982278248815 -51 116770959;1603695505921 -52 116770957;12264595209623 -51 116770956;-6668\
    303077471 -50 116770955;15569313556515 -51 116770954;7622191976039 -50 116770952;-25610016\
    40695 -50 116770949;27574507130417 -52 116770948;5143234676539 -49 116770864;-172191978770\
    53 -51 116770863;13937990196735 -51 116770861;17898501528195 -51 116770860;25496910197495 \
    -52 116770859;1094050727097 -47 116770858;-594485904447 -49 116770856;-34396405116441 -52 \
    116770854;23835434091077 -52 116770853;-5795084501215 -52 116770852;-33784727883109 -52 11\
    6770849;-1862567395683 -51 116768080;637618185225 -51 116768074;6843061715011 -51 11676801\
    6;-3923819653449 -50 116768015;546032336813 -51 116768010;-1270917704515 -52 116768008;226\
    3555663389 -50 116767920;-20269581370073 -52 116767919;-17124947604237 -52 116767917;65074\
    08092901 -52 116767914;18765172168077 -51 116767912;25658399066679 -52 116767909;353776639\
    9167 -52 116767856;-37502907801727 -52 116767855;-1448665652099 -50 116767853;-22973235820\
    013 -52 116767852;33261960750431 -52 116767850;11232430957823 -52 116767848;-1739575043175\
    5 -51 116767845;9477652372671 -52 116767843;48396466101005 -52 116767824;3580143648409 -5\
    2 116767823;3709425741835 -51 116767821;10162997868639 -51 116767820;-31348760282383 -52 1\
    16767818;22809830397963 -52 116767816;3542516565541 -51 116767814;9403500573477 -51 116767\
    813;23324606735133 -52 116767811;-8583535473001 -52 116767810;-3340021468187 -51 116767786\
    \x3b-4586922013301 -51 116767784;1853598307399 -49 116767781;5471281256547 -50 116767779;4\
    155381091207 -52 116767778;7961470942299 -52 116767777;41851897824093 -52 116767760;130906\
    21952361 -52 116767759;-29702668866419 -52 116767757;6824768826015 -52 116767756;-17918699\
    32971 -51 116767755;31451399094569 -52 116767754;248703167027 -52 116767752;2228304015789\
    7 -51 116767750;15272485705913 -51 116767749;-17159888962057 -51 116767747;19654528557513 \
    -52 116767746;-8721323776621 -51 116767745;534664701089 -52 116765872;-1435886383091 -49 1\
    16765869;5597421672187 -52 116765866;-2853359552901 -51 116765861;-13810150958539 -50 1167\
    65808;-38594870364235 -52 116765807;-12660528720469 -50 116765805;-37099369344089 -52 1167\
    65804;850687181963 -49 116765802;-9088039920997 -52 116765800;1227097474887 -49 116765797;\
    -4657240692055 -52 116765795;3696908070623 -51 116765770;-3562497610413 -50 116765768;-203\
    52181612521 -52 116765765;2234431135539 -51 116765763;2651558310111 -50 116765762;97082755\
    97149 -51 116765709;36294463570741 -52 116765708;3809453782045 -52 116765707;-134118190939\
    47 -52 116765701;-10805243595189 -52 116765699;11304205748749 -52 116765698;8319857102120\
    3 -52 116710832;735592936321 -51 116710829;-4834143834921 -51 116710800;29420645156415 -5\
    0 116710799;26916039737609 -52 116710797;644477096477 -49 116710796;5943479941243 -51 1167\
    10765;-9622002863785 -51 116710764;19698491210255 -51 116710733;-3518161679753 -49 1167107\
    32;601982534465 -48 116710731;87428105280869 -52 116710730;461636256571 -49 116710669;-150\
    58870506997 -51 116710668;10625185706967 -51 116710667;4621732965455 -51 116710666;3934204\
    1485907 -51 116710664;11162376199683 -49 116710573;22083420124773 -52 116710572;1365602107\
    8051 -51 116710571;3904687338209 -50 116710570;38456227197269 -52 116710568;5313686869405\
    7 -52 116710565;-7075316274611 -52 116710541;6689060145055 -52 116710540;-4976857953397 -5\
    0 116710539;19363243826223 -51 116710538;94225548233 -52 116710536;4545398877983 -51 11671\
    0533;22891139849317 -51 116710532;-910959553475 -50 116710448;2776875943637 -50 116710447;\
    -7240919547853 -52 116710445;-16342456435411 -52 116710444;-2739711679291 -49 116710443;27\
    810032692117 -51 116710442;-34008335650519 -52 116710440;-607204856421 -49 116710437;-3421\
    1934368767 -51 116710436;2813947056735 -48 116710434;7244942455959 -51 116710433;341352687\
    26645 -51 116710413;22671761169735 -51 116710412;1427619250181 -50 116710411;566025279262\
    3 -50 116710410;28771570300761 -51 116710408;31431823651983 -52 116710405;-34032494040747 \
    -52 116710404;3280832488347 -49 116710401;12372106778211 -49 116710400;-7931304445613 -51 \
    116709808;24381298742897 -51 116709805;-11704609538891 -51 116709776;-475348348369 -50 116\
    709775;41851958562969 -52 116709773;-2493140159371 -50 116709772;16404826093723 -51 116709\
    741;5130946129387 -49 116709740;-50374208886431 -52 116709709;-39225659468805 -51 11670970\
    8;7341142281581 -50 116709707;-11875292050631 -50 116709645;-1379455351329 -48 116709644;2\
    1448347840743 -51 116709643;-29128205507273 -51 116709549;-32076341198011 -51 116709548;-7\
    934644311491 -50 116709547;-26539646985857 -52 116709546;-33814464818009 -52 116709544;145\
    16673839641 -52 116709541;-20343108136799 -52 116709517;-11664922334969 -51 116709516;-244\
    6730377923 -51 116709515;3039186453313 -49 116709514;6517113118463 -50 116709512;733758341\
    1997 -50 116709509;8744916639207 -52 116709508;-11491773858947 -52 116709424;-297122538578\
    37 -52 116709423;-13517442023921 -52 116709421;34778900050051 -52 116709420;-159405123810\
    1 -51 116709419;9240296170673 -52 116709418;-12208608005817 -51 116709416;-5371494694685 -\
    49 116709413;-12657047882323 -52 116709412;1787302352791 -51 116709410;-5133527178041 -52 \
    116709409;33931610162501 -51 116706736;4984317787881 -51 116706735;-242328730443 -52 11670\
    6733;76135705404023 -52 116706704;32556918900819 -52 116706703;14290243911179 -52 11670670\
    1;-10614929833797 -50 116706700;-19030739567749 -52 116706669;-6286439173299 -51 116706668\
    \x3b-275460199403 -47 116706640;-26190584246715 -51 116706639;-18092782572587 -50 11670663\
    7;23814091058127 -51 116706636;-13940182361049 -51 116706635;-7562332268607 -51 116706634;\
    2590643803179 -51 116706576;-53279388222357 -52 116706575;-13690986740209 -52 116706573;-1\
    8294496111355 -51 116706572;-15898044121391 -52 116706571;-21953596725279 -51 116706570;-2\
    3238529806559 -50 116706568;-19785108947009 -52 116706480;-36020251535697 -52 116706479;-1\
    4963409237125 -52 116706477;-14391346209767 -51 116706476"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.rows.drop 852).take 464) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice002.rows).drop 340).take
        464 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 340 464
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice021.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice022.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice023.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice024.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice025.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 1898).take 478) =
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice004.rows).drop 362).take
        478 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 362 478 (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice016.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 942
    (certificateNumeral% "119626753312983238610480018765043407097893121523611012338956579404765\
    2262375042331185909321122502125108559671757942490130500817406848501977859893805373489640\
    5749765379559149278844298544864842685237527457706708398216993223929703196276967472149960\
    2431479569583027948547696053151513036027232041720588388241418902")
    ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.rows.drop 852).take 464)
      ((EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 1898).take 478) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice004
end
end

/- ENReplay.Coefficients.Block328Merge06Part0000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0000



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.source ++
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (111, 485,
    (certificateNumeral% "290398823986224614559961305128217476444252353772931373432223756253605\
    9061019225663335594260317675740099624401753782003142949920046774058739403188520546755315\
    6273217981301601636706123160664375438815330365314205236419928579639468625343330708967447\
    186567502303240809086271116488048853119981791043443740852442453")
    ), (161, 490,
    (certificateNumeral% "302181414705685520730342069018890227777443587233803265183873243090437\
    39713650001106560089384750499217481248228113853249010529774250646")
    ), (120, 510,
    (certificateNumeral% "434105586848679989422931915840416085640648467591715774777061949232389\
    4255402873800354430822123114306426121726088102955398886600031091051316754724427366440218\
    271224854052626657386779553113733902199578694390139394226237471772274201074160981")
    ), (233, 373,
    (certificateNumeral% "119846208990807488797933739394067067162312623072829414072814630517408\
    2473608322369856049729386942571798380229245757735595465972766203884487457173767269747427\
    8605124337490043921094786711924193796600752561378833380157557605745609171213945552797845\
    1173012668473520524443377680250506959030032600467782552215967061")
    ), (314, 389,
    (certificateNumeral% "235334496559018124744961774560908096249741504695178468772983602955835\
    7414030101186028056427982061101789773164838945388381516894922905392587530183089069266879\
    14534773164043671441325089018543017512670522821155190475500074")
    ), (149, 497,
    (certificateNumeral% "119670428003771278395811573680579662078457483473639160640648393093599\
    5203618116335698160819716949261918411852781455359613124400790809619331673220938006091604\
    5506162700761980532725478130752991066410637607419103548565721320610063824459872302152897\
    3018617055468252260387460560474525740860199133263794754909721941")
    ), (219, 403,
    (certificateNumeral% "247654630793170098833586273014954426230813959043836828329124711899683\
    7834467108440249695607136800367427261057545146168773659483918974131955806436660224025557\
    3203884802140036850398317028764862866899406580280050690622931269678787914386384519583206\
    8421837561815500815319506812736750572970")
    ), (249, 478,
    (certificateNumeral% "292593179029384516843571539196105486869824932177049525517486670422817\
    3313882144920067530789648151528141137927125276706519544409542006990270302639519806611076\
    8571344306328253401895543161626513119149029592279682110772815194374890400603938265364875\
    720424060722882094813208927952413261551583434908480889509205")
    ), (283, 502,
    (certificateNumeral% "119846208990821060515286864017010215828770455759137426721298299247096\
    2588838218435175777163402262630564989886720282689821845439738823194687010924904484881133\
    6041537172001567019860012015081210458291367182036623433639335135589963808001563282649830\
    1477557023923730321358618499167856571938945694074710017086674261")
    ), (333, 512,
    (certificateNumeral% "134352246891190909411707505522795767852490062977122376029449643205432\
    6127140107548712954372586511328553640158799285809413297399208205914261511119001072626420\
    1703792211640385051665962185293810992481817807020569488406509102006354779677962151514979\
    20527862101097929386")
    ), (190, 512,
    (certificateNumeral% "991344605651855375191990719755374185149341357892590854656419629191347\
    1212062893058170077955337970688565163491533413419790612253345356189829678196466697151677\
    1136345334416463681891376889866721397985887727186080414823662460768294897517321605072486\
    932677982124060996448144801990454891861")
    ), (170, 464,
    (certificateNumeral% "119846098268264984600984492171060903013506963628233965788874334721647\
    8207931662480530096849109727131459237230708791944022496355079498909363303557303602096331\
    0901395966066735127342836836684866353353052135450467151647324034167546710492788747663123\
    3331662986651132435252635458573210241508197289802371585310807381")
    ), (371, 408,
    (certificateNumeral% "209925385765958387748230155860813754371523433730935754786890181148965\
    5870753903736607459907916153349785633725505286362571050492083470607723464028897119340027\
    6086224975775842737929163084139980067126727243922282688020793153393003814382248506504577\
    348237767484025514")
    ), (488, 174,
    (certificateNumeral% "259875040303996286036135757650617393141126910508334129036419122197881\
    6044128111011197087225665675242300704623614241600888652356436328708003533244055480764405\
    3585149850020970557612153566142623750407665632144106020008403393876991714246674330742922\
    286877509894331543308034522210745809897521152")
    ), (434, 442,
    (certificateNumeral% "119846208990821060515287012719268315574531798596153130874183996104068\
    7566663764601420205512754779683365418502738439953005485789064481712842894449626876545264\
    0154222824634032966047696025402549390657409606583760564205837568932189504434012030500907\
    8278164418957740172756302932476958480437644081594823806222860288")
    ), (362, 449,
    (certificateNumeral% "217998984209445662639671152149946065654373595895025227071016261437404\
    1010421358844014427926886197909666291346672130762520858213980602471943528511586952253544\
    9607036100413497479801024303949858107606527222918613292064580815077906270692584665481194\
    7522093301118927966390814105996906819133257402722986")
    ), (464, 457,
    (certificateNumeral% "266112041271295973040993140804540722358904886508867655618983379147950\
    7955739898958516067973264757742048333303170648992332884158169355425649798520261288792876\
    2445068205593277031704733787969310499830161162928329808221752894904433372423074231089630\
    512265862224776092182159595652017172720844625216")
    ), (444, 322,
    (certificateNumeral% "176413386417277881163035785008705425137241478497524661752763733660337\
    7645554680747560676594189474934440354592268357841165743368675990502983322009204251792971\
    4647698863496992855015917841397834224432195829220899462941627142448405918403496323908928\
    9621837597637927589664242350569109494453004803138033996704416")
    ), (366, 179,
    (certificateNumeral% "719818095040409455604653627517575469788297634963824978775151170754843\
    3487771894871147531625220272772112676976065564173542354743446232503209997325263853268084\
    1998748017099300400095022272814620455757104413841170388660308509644055319815595260096193\
    57511788976689568361309919388811323256267872185796935947407365")
    ), (352, 386,
    (certificateNumeral% "118968214785760102704438386439677850735301778722879169312518087918840\
    4763480181620972544699669723903260155660510629648908666825703567878432291379159416726016\
    2804033288442824001085075966871338020769923385599653515307676892539457721907123638499888\
    4426003237145437753489850834484008615642425121414089270756639376")
    ), (334, 512,
    (certificateNumeral% "119659635222245567063675488940459100120961962830556967789652891610049\
    3624306814125934149479232360111431070620665756913808020090691916042671633762033852150966\
    9007014001227384966076803685487087150845917364442680479658337222172113792576098690522621\
    1326459985326606200459893855378169627745477004349871321513372250")
    ), (417, 389,
    (certificateNumeral% "439318949082316693240514168899503023653740552268742862811123551618780\
    8392578172837244171414248625168395943388815277701846163755737004546858914116519363947183\
    1237289172224489446942311503594439669598340953862806256998801370792351594209101863991074\
    9710151042868796640512859708383087820961079884398517176412837")
    ), (316, 145,
    (certificateNumeral% "727532023479913059443417665095127750370401074563367924179995501491258\
    9032696692936255529431204297671755278575069512799913100608751114842618666816020241164581\
    32224412578538980414887470187442984193852743722"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice029.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows.drop 6880 = []
    := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0000Slice013.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows.drop 13062 = []
    := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001Slice025.prefixPageLength))
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice018.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice019.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice020.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice021.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice022.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice023.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice024.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice025.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice026.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice027.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice028.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0000Slice029.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.checked.append
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0000.rows
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0000
end

section
namespace EN.Certificate.ReplayResidualRows.Block328Merge06Part0001



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.source ++
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (346, 488,
    (certificateNumeral% "119141241992388137198957909439485735168996523197995001727065708356207\
    9586392350570665372576275152333890964127218479258848428255416316187057335339924481734803\
    1116358715923457037732661892681045993310906527114469071486474105999396502597301284756648\
    6583329842404357838065040799274430494231054871803053925608019285")
    ), (506, 386,
    (certificateNumeral% "119846208990821060515277309933231433123208498747013630080310162346326\
    9928820275350774377822524287597495619146600431645228819252577383911071110146446969822088\
    8534206657230290217090189275266122159264016014020545799368476191630207647014022984770544\
    7631275397168400284865205222163792782242589873574937510854175402")
    ), (464, 478,
    (certificateNumeral% "119626753312983238610480018765043407097893121523611012338956579404765\
    2262375042331185909321122502125108559671757942490130500817406848501977859893805373489640\
    5749765379559149278844298544864842685237527457706708398216993223929703196276967472149960\
    2431479569583027948547696053151513036027232041720588388241418902")
    ), (489, 362,
    (certificateNumeral% "119846208990821060359361988536868330288877680390150758541600424383634\
    9837503151162212664154710758427893036120210106309960943963963859364118661478773981950256\
    4835962826485371605951861604746247617780646116083280334410129519927548339006431835406527\
    9035995129310768964873731916576198973128753590261935415006767786")
    ), (509, 405,
    (certificateNumeral% "916621610530153210838839532675701314692139513400994475259273915034363\
    2701867019882395894522802623121127358263804785959298941828868369452797733462154250888633\
    6433396346522379688381837851564970672563689123409851669230337555195546330187837810917103\
    179438384251958927495294894131072111234450363195910557543336618")
    ), (485, 260,
    (certificateNumeral% "119846208962917190536477967902903103003115650096665134344513652747251\
    3229816290913169107057257125993460428819279474792015345372438255959426237362855694788392\
    3176180939627109204130890461848305428757692300033470291984949687764275510870763142640950\
    1236687386280046795545314645771405947880354714677590323003170978")
    ), (487, 382,
    (certificateNumeral% "203027375237500161165228760721137178075234644370897681909635338188082\
    6507348892249060067984793135693489564183375262081188532582453299779469388705331294303151\
    0885145163745250524110622957736831650621656875579766229453288326835343444307765195680897\
    7555358818908088382942285094604570882648746")
    ), (510, 404,
    (certificateNumeral% "119802319998270711005820965229258817359397603572145100594263218334507\
    4733098876576122769926178250902239195904589300044203829495444033250341169901668185327775\
    0285749963238980077503495888434153526424756812541511817191949726327907284253438191348849\
    4135196487304563413257654640592190464942553947519932898656387072")
    ), (370, 309,
    (certificateNumeral% "119843412353356094170646739454142851971766486811738412446612105660690\
    4158683759001192810882824184925636230035922771753564398434786738510865662164885088458913\
    3954920805333197270818670311565342107056537380890509902654422097919400383712598855216384\
    9561013661516668065689585386612458211499696402153251124665819818")
    ), (485, 283,
    (certificateNumeral% "415794111697807055418443920641197186131245509886507946669669917903460\
    6521299901594340388498591451946713589169037059433388713771032998695131773255729595688475\
    2800922039364995199313953081810636907843340652732318663493940344143595267886237643575429\
    0448216915125827969621294365239809167728487082")
    ), (512, 184,
    (certificateNumeral% "200188990409653427757259961498785022478643216079754193701000891296397\
    7627262775992948921485992088329036416636193802443225371956811726065328922907802865971652\
    2027534522980011507771744237707880118674721211697716074668898247777895026549192667412353\
    119896469504")
    ), (363, 465,
    (certificateNumeral% "561806970408230111189125634328445933469089564885209457663072526322860\
    2578985800326583550667144863672904969097683709701511800105160983470213979305762039969610\
    1256945894082559272884887927759120241511743436174381687215733635281773521179401494858958\
    96196136781339772270587577765684113311623426902305727658502144")
    ), (468, 329,
    (certificateNumeral% "119846123270132485609009646023135874524827716026376927016082528284274\
    4224673455714043517387909279803720994231041043274681581645444960189695956604298464355437\
    4991061728513898854251919322140089811870511159810424863549728914963960828467114868706986\
    7798915629107517330707381095181691820026438692425404500787156224")
    ), (479, 393,
    (certificateNumeral% "901744960377686121989159609864018388280044008285485155484700991059418\
    1871316934024994743572252307307029998896414954281146588095956814040536838521560107310278\
    5817116596627077148395898551363445444260264251176666251959998510438361717766723165893894\
    111272946739790220465353538463301575728114843381755673284618410")
    ), (402, 294,
    (certificateNumeral% "169648994487205265878207488721811945461504675501903093469491826777117\
    2040570942995780622544299045648520147690657915128235877736290262016712558748812267803667\
    3283784442076588991610991890872490462938528120339375790284406904240478122123691766501529\
    62348153899613761477045264921150993013400787047722")
    ), (509, 167,
    (certificateNumeral% "119846207625275423388237003014051050050225829672018004065146670951718\
    2509270808587431797941453249558645783607134233940510479832065900639514672572952328378310\
    4659393191656029409941245682025909986915164598153754231754581209137175116847783520869693\
    8816453589978738494912309121946411779544885769905441119779422208")
    ), (512, 68,
    (certificateNumeral% "917572536469818945417804398477288615013340530333672300973201864822020\
    5448714621544013910587360401538414507290455991193072655448358525497098028517316522924442\
    8353459166860076882818979415519824802073766538998375950125588260967034926714623760328234\
    252300858800144730995803056778557656689804114471713478749596330")
    ), (512, 182,
    (certificateNumeral% "252688491585401844913570044207525423083232886081952335350308318159271\
    2385674606290043614526624732279744098309250013177349114794651483701502027915034445725387\
    81973357071452039569157457876588795097459214050157770159262221409626122")
    ), (496, 65,
    (certificateNumeral% "676279468060699056589658354504436016674038542548798815102684377858902\
    7335135868371033027482819486085681296639874324071901671086697913543177554773725606896067\
    6929454750040062485412466610999169190057135462461802204566992133719721353674752")
    ), (500, 90,
    (certificateNumeral% "477315065307916020047771097356235492592879328061802499569742728086572\
    7899035642020219872218856375248183080183398392207020651521741561691501930412983164044659\
    2392693038003069903174839467071760199900782454952829510507092778757092851036235412741376\
    24576")
    ), (229, 296,
    (certificateNumeral% "139495308769619218899924849122907029688947356563871362759411929837112\
    0523476389698851005507138889564363869921591959501738987804507053982960837211685067423744")
    ), (395, 205,
    (certificateNumeral% "941316440635944627135128896380165451894080943581789565154716068803957\
    1938426555542164982787373688039296822331306930402705701048886411818399567836579132989752\
    84008138743597420791760175142824594653369377078451932514047317")
    ), (496, 178,
    (certificateNumeral% "122001732510781837734102724847967549089358366842542390220429619974390\
    8438254660548596178942390375971116243212346885169187507273137827615054058292205001183148\
    2754893019479768615523383735450256010634922856319483199062227348063467330842608135115314\
    798002176")
    ), (499, 72,
    (certificateNumeral% "251292331571946581355775706279880875027019748525553170140404453472526\
    1948226123167376132304702762842588552210630364144368275629735711764871357354537379306537\
    8277505753939968")
    ), (358, 230,
    (certificateNumeral% "262712328545584169971124804667352134071918949532548617733988557247449\
    6902987899453595365797255879361114507158729805542429155848640729709137369577215915906529\
    2658946985207945848592492279850794966941533125968242848363345976344186524345007654081300\
    058088157306594687595118655598255694010306202594104283974598656")
    ), (267, 452,
    (certificateNumeral% "290398405410786506767254309975285464586175667714726748676139823372841\
    1394546539484653718898591573093389315291802231736009967550857722200428305716013409562765\
    5854399478447681165093474225959554369003645316511480700819313818343031304856260210315076\
    506416241547584354464455714533173214691763114005772726241416853")
    ), (512, 0, 0), (512, 0, 0), (204, 0, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice030.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.rows
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.rows.drop 12876 = []
    := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0002Slice025.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows.drop 8451 = []
    := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003Slice016.prefixPageLength))
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice018.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice019.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice020.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice021.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice022.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice023.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice024.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice025.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice026.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice027.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice028.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice029.checked,
    EN.Certificate.ReplayResidualRows.Block328Merge06Part0001Slice030.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.checked.append
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.rows
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0002.rows
      EN.Certificate.ReplayResidualRows.Block328Merge05Part0003.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block328Merge06Part0001
end
end
