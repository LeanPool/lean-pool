/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan338345
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block345UpperMerge05Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheck338345
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block345UpperMerge06Part0000Slice030

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block345UpperMerge06Part0000Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength

theorem checked : ReplayPlan338345.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.rows).drop
        0).take 512 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 0 512
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 512).take 512)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.rows).drop
        0).take 512 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.one 0 512 (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 1024).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.rows).drop
        0).take 512 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.one 0 512 (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 1536).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.rows).drop
        0).take 512 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 0 512
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 2048).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.rows).drop
        0).take 512 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.one 0 512 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 2560).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.rows).drop
        0).take 512 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.one 0 512 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 3072).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.rows).drop
        0).take 512 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 0 512
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 3584).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-6492281053429 -51 114810256;10872732\
    232717 -51 114810255;16327810980797 -51 114810253;-5200571257129 -51 114810252;91118092539\
    1 -47 114810029;6096485506691 -48 114810028;9103220658091 -51 114810026;-781365750865 -48 \
    114810021;-3103783914177 -49 114809997;9005773109743 -50 114809996;15012135794687 -51 1148\
    09994;-6787213874419 -51 114809992;10695837222421 -51 114809989;-5785969305449 -51 1148099\
    88;4574124425239 -51 114809904;16756043551565 -50 114809903;25648387962139 -51 114809901;-\
    21539143744085 -50 114809900;9555631016619 -49 114809898;2675324877031 -51 114809896;30026\
    171575693 -51 114809895;989414778739 -48 114809894;-5147402676751 -50 114809893;-163009758\
    73177 -51 114809892;-29884626823141 -51 114809890;-2554706231295 -48 114809889;47344151045\
    003 -51 114809868;12308915723585 -51 114809861;-32098197550485 -51 114809860;2074688400743\
    5 -50 114809857;443394305137 -50 114809856;1063473172191 -48 114687504;-15180359915933 -5\
    0 114687408;-1294116313729 -49 114687407;4686477410367 -51 114687405;-1164874178319 -51 11\
    4687376;-2974640278003 -51 114687373;-11919538100633 -50 114687312;89165282341 -47 1146873\
    09;-7827685647533 -50 114687308;10677431949081 -51 114687306;22152082755781 -51 114687184;\
    7708912019645 -50 114687183;-13443132549995 -50 114687181;9953297550229 -51 114687180;1646\
    6262616571 -51 114687178;-5562449385339 -50 114687176;-10354628151797 -51 114687174;-22712\
    0423991 -47 114687152;-1852624368239 -47 114687149;818681273363 -46 114687148;-27146859291\
    403 -51 114687146;12391845607153 -51 114687142;-832606392893 -51 114687141;-5391826951915 \
    -50 114687056;-7617023642275 -49 114687055;-30050843239283 -51 114687053;-2029930959711 -5\
    1 114687052;-1688622365775 -49 114687050;14818686437337 -51 114687048;18704706620285 -50 1\
    14687046;26728852118843 -51 114687045;4242854964643 -49 114687044;10083339967689 -51 11468\
    7042;-3975041191859 -50 114687024;-10454039748421 -51 114687023;3514879094477 -49 11468702\
    1;-1789263877997 -48 114687020;-17957896763875 -51 114687018;5313107362013 -50 114687016;-\
    1896009360027 -48 114687014;-25037562226479 -51 114687013;43566669463283 -51 114687012;-95\
    03687916479 -51 114687011;1170666599601 -51 114687010;2279724792781 -49 114687009;17408171\
    670019 -51 114686992;-22389826708555 -51 114686989;2167247355473 -51 114686988;-5509997816\
    109 -49 114686986;730177652259 -51 114686982;339156796203 -50 114686981;-9776837521997 -5\
    1 114686978;-109824092003 -48 114686977;15683715462127 -51 114686976;2327253486071 -51 114\
    686384;-5030583994723 -51 114686383;-3253152686591 -51 114686381;-1821180838575 -49 114686\
    352;12000547133 -45 114686349;-1895929176327 -51 114686348;-3097647761399 -50 114686288;-1\
    6069548826315 -51 114686285;-5687177265089 -51 114686284;2968395104435 -50 114686160;-5039\
    204222099 -50 114686159;-1107339151109 -48 114686157;4808620801695 -51 114686156;-42568861\
    81407 -50 114686154;-3041513255497 -50 114686152;-9285636216629 -51 114686150;-18886364092\
    5 -49 114686128;5650627392039 -50 114686125;-693108485605 -49 114686124;2143358526177 -51 \
    114686118;-5077044378569 -51 114686032;3582467751567 -51 114686031;-554953555755 -49 11468\
    6029;15866011760717 -51 114686028;-857564154725 -49 114686026;1186645647391 -50 114686024;\
    4714434267589 -48 114686022;4620408562833 -50 114686021;-21823732587319 -51 114686020;5550\
    28558805 -48 114686018;-604665385609 -49 114686000;-2017642175967 -50 114685999;-169471509\
    7233 -50 114685997;3259830789371 -49 114685996;3183989734273 -48 114685994;-2412990895115\
    1 -51 114685992;1572697234803 -51 114685990;-257037098863 -49 114685989;7904653549935 -50 \
    114685988;9275343992595 -51 114685987;-2168614873197 -48 114685986;10581477260013 -51 1146\
    85985;4302994019219 -51 114679312;-989499782665 -51 114679280;-512840383351 -47 114679216;\
    -893814425191 -50 114679215;-687702923735 -49 114679213;-4483378729483 -51 114679184;-1308\
    6893208683 -51 114679183;-12182471957411 -50 114679181;-2605654514745 -51 114679180;128639\
    99005643 -51 114679120;-21406293853621 -51 114679119;7459482794449 -51 114679117;422152374\
    15425 -51 114679116;8064627094441 -50 114679114;23919363326821 -51 114679056;2225326213216\
    9 -51 114679055;-3500857181523 -50 114679053;-13361421877101 -51 114679052;-668061358763 -\
    50 114679050;4990098814075 -51 114679048;-1926091448337 -49 114678992;-399679033095 -50 11\
    4678991;-6318223803837 -48 114678989;2455279589553 -51 114678988;17377348589949 -51 114678\
    986;-2407372202897 -50 114678984;26129278502689 -51 114678982;7476314195245 -50 114678960;\
    360620094835 -47 114678959;-9149890051977 -51 114678957;1590379864047 -49 114678956;223643\
    6935455 -50 114678954;2420152119733 -51 114678952;-10581462831295 -50 114678950;-161439150\
    04567 -51 114678949;1014721445691 -51 114678928;-346525200369 -47 114678927;-477696996004\
    5 -51 114678925;18965603380465 -51 114678924;-5868811813723 -50 114678922;-3791225939205 -\
    51 114678920;15645625495487 -51 114678918;8805878194541 -50 114678917;-10557209546349 -51 \
    114678916;-2266061345015 -51 114678864;-7333917095983 -51 114678863;2710334988313 -49 1146\
    78861;14826403397671 -50 114678860;-17137094201821 -51 114678858;-9910349916127 -50 114678\
    856;3483220428185 -51 114678854;9287876508023 -50 114678853;17801101938699 -51 114678852;2\
    732209169151 -49 114678850;-948775617715 -48 114678832;-7140617822599 -50 114678831;847033\
    911595 -50 114678829;-46363049591823 -51 114678828;-11715231074295 -50 114678826;-21211560\
    560763 -51 114678824;15445787274867 -50 114678822;-2947911984993 -50 114678821;24229874418\
    525 -51 114678820;-12031051740183 -51 114678818;1443819322219 -51 114678817;844897610161 -\
    48 114678800;-1645361085175 -50 114678799;-6104054186957 -50 114678797;-4831290234901 -50 \
    114678796;38955412310229 -51 114678794;15140732831279 -51 114678792;4239110011099 -48 1146\
    78790;41797378545789 -51 114678789;7367980311407 -49 114678788;-39237308852981 -51 1146787\
    86;2083031767029 -48 114678785;21241887467631 -51 114678784;-2900803416263 -51 114671088;-\
    322851605301 -49 114671087;-18385789734279 -51 114670992;-9377127126273 -50 114670991;1062\
    4290861423 -51 114670928;1828118904933 -50 114670927;29257489136231 -51 114670924;-4005879\
    509481 -51 114670922;-16257625845063 -51 114670864;9381735371551 -51 114670863;-3772011263\
    17 -51 114670860;4086452188221 -49 114670858;8007768658871 -51 114670856;-1721114222523 -5\
    0 114670800;-4082183997005 -50 114670799;2859164109983 -49 114670794;481695184457 -47 1146\
    70792;6902817234133 -51 114670768;12155317213041 -51 114670767;-15196445683531 -51 1146707\
    64;-11284618484787 -51 114670762;-709373076187 -47 114670760;-6123735915245 -51 114670758;\
    -379685690755 -47 114670757;9269451308179 -51 114670704;19192622144763 -51 114670703;-3051\
    630460801 -49 114670700;1400516764137 -49 114670698;40114649070603 -51 114670696;339086667\
    307 -47 114670694;-19752989379679 -51 114670693;2072032825643 -51 114670691;2515776323913 \
    -50 114670672;-831165053907 -51 114670671;-10859117765737 -50 114670668;-20139997506503 -5\
    1 114670666;-1810062864951 -51 114670664;6076571819729 -50 114670662;-1357984807333 -49 11\
    4670661;5155615200671 -50 114670659;4158656775649 -49 114670658;8470723038895 -51 11467064\
    0;3256582170305 -49 114670639;11231469693051 -51 114670634;-10314401441515 -51 114670632;2\
    8922774033197 -51 114670629;-11629392703177 -50 114670627;9639494213659 -50 114670626;3914\
    905729247 -50 114670608;15775775969273 -51 114670607;-11896984250079 -51 114670604;-298578\
    605385 -47 114670602;1424736672287 -51 114670600;-1353118426707 -49 114670598;-66745370574\
    33 -51 114670597;-2580681330951 -48 114670595;33812810537891 -51 114670594;-1197553368579\
    9 -51 114670593;-341797578187 -51 114670592;5190072196527 -51 114669904;994922045495 -49 1\
    14669840;1693045014885 -50 114669839;2377151978813 -49 114669834;-5947731060891 -51 114669\
    832;8795057857691 -51 114669744;11877267418779 -50 114669743;-10013798348341 -51 114669741\
    \x3b18459754389707 -51 114669736;551363466767 -49 114669680;8863925347893 -51 114669679;-1\
    787960354489 -50 114669677;24250855499 -46 114669676;-3289960553881 -49 114669674;-3737774\
    339039 -49 114669672;-267403785543 -51 114669669;-12450093093063 -51 114669667;-7689343415\
    719 -51 114669648;-21307544073101 -51 114669647;-4484670426335 -50 114669645;-235192394242\
    99 -51 114669644;-8320260099999 -51 114669642;4607799005447 -49 114669640;-5558796277705 -\
    50 114669638;776982507203 -48 114669637;759334331967 -50 114669635;14311893344427 -50 1146\
    69634;8129204265409 -51 114669610;-23269639494241 -51 114669608;28777195007013 -51 1146696\
    05;24196444010841 -51 114669603;-492465364655 -47 114669602;-3674717166515 -51 114669601;-\
    17692494669901 -51 114668944;-9827394782997 -50 114668943;2366633886505 -51 114668941;-145\
    92647152217 -51 114668940;-16041471509255 -51 114668720;779509150891 -47 114668719;4615139\
    850577 -50 114668717;-41153504303273 -51 114668716;-1106915085477 -49 114668714;-181683031\
    2469 -47 114668709;6331901659493 -51 114668656;3237092975089 -49 114668655;1396434514397 -\
    47 114668653;24151766963651 -51 114668652;-7451614105737 -51 114668650;14869094951509 -50 \
    114668648;-26266837897757 -51 114668645;7183528921405 -48 114668643;339294218683 -49 11466\
    8624;-5877815370565 -50 114668623;9977177529143 -50 114668621;-350122209059 -45 114668620;\
    -9614946845037 -51 114668618;20293539494355 -51 114668616;-19123433150887 -51 114668614;-2\
    6421913225331 -51 114668613;23337156510781 -51 114668611;40334767359715 -51 114668610;2657\
    923098827 -50 114668557;-286059919243 -51 114668556;-17595476890495 -50 114668549;-1884303\
    973577 -50 114668547;36504036705787 -51 114668546;-275975257039 -49 114668544;-10875036897\
    409 -51 114276784;-21970962722385 -51 114276781;-2082928184767 -51 114276752;-444317893615\
    5 -51 114276751;-1279240880229 -48 114276749;9886061831619 -51 114276748;-2032240698187 -4\
    9 114276653;6706251930603 -50 114276652;1106222887357 -51 114276649;-9293849936879 -51 114\
    276621;12731416472591 -51 114276620;8726708218935 -50 114276617;7985510822665 -51 11427661\
    6;8175141221745 -50 114276560;5973647682743 -50 114276559;1148785337499 -48 114276557;-104\
    3483744061 -48 114276556;23103444487911 -51 114276553;-5237233790529 -51 114276552;5183533\
    02339 -50 114276551;1471601978621 -50 114276550;5094948446579 -50 114276525;3765761846117 \
    -51 114276524;-3029253096437 -51 114276521;-4735802210509 -50 114276520;120052354019 -50 1\
    14276518;14826009068277 -51 114276461;-1401724838299 -48 114276460;-9501596246231 -50 1142\
    76457;2290796556021 -50 114276456;-5049691678117 -51 114276454;2806174090281 -51 114276453\
    \x3b5055387235803 -51 114276451;-15982749099459 -51 114276400;-3578500784639 -49 114276399\
    \x3b6938197137387 -51 114276397;-2175865905109 -51 114276396;-33920872025713 -51 114276393\
    \x3b5876802634427 -51 114276392;-3258143154731 -50 114276391;9485110102385 -51 114276390;7\
    01861743505 -50 114276389;3812287885635 -49 114276387;906868977551 -51 114276386;-26333137\
    29547 -50 114276385;5878455406779 -50 114273808;643643510871 -51 114273712;2252870236985 -\
    51 114273711;-1661852533179 -49 114273709;6206639962613 -51 114273680;-2319707060425 -51 1\
    14273677;13568129048287 -51 114273520;-7633286379811 -51 114273519;-5361066143055 -50 1142\
    73517;2445999803955 -49 114273516;12178247084445 -51 114273513;-421441595057 -48 114273511\
    \x3b-8655261442007 -51 114273488;3729210453535 -51 114273487;2660094751995 -50 114273485;3\
    854753105271 -50 114273484;-15368600457765 -51 114273481;3099088578123 -50 114273480;63285\
    83825103 -50 114273479;-6294037232347 -51 114273478;-6647203978793 -50 114273456;-18770536\
    687 -46 114273453;-4834847912367 -51 114273452;-1539833156033 -48 114273447;65734487897 -4\
    5 114273446;1961469851057 -51 114273328;497519009121 -51 114273327;6515448885533 -50 11427\
    3325;-4053217071295 -51 114273324;-21951361070343 -51 114273321;-20515883860619 -51 114273\
    320;-18798280908157 -50 114273319;8524363287785 -51 114273318;-612269289511 -50 114273317;\
    8838127755449 -51 114273315;-3352939518539 -50 114273313;-375473493005 -50 114273296;-2730\
    7006488869 -51 114273293;-716769284285 -50 114273292;-574043209255 -51 114273287;241740519\
    9201 -48 114273286;1462465851427 -48 114273285;-7100277382431 -51 114273281;-188532740813\
    1 -48 114273280;5686828468401 -51 114272688;-2768236340061 -51 114272687;14484549167049 -5\
    0 114272685;-14747211972839 -51 114272656;-451069607031 -46 114272653;4980939409023 -51 11\
    4272652;-12617191336239 -51 114272496;1720209719261 -48 114272495;430137252857 -48 1142724\
    93;-16093458751025 -50 114272492;-23732740839705 -51 114272489;-15966259189681 -51 1142724\
    87;-744525074827 -50 114272464;-47310717385189 -51 114272463;21808963342087 -51 114272461;\
    20704855825703 -51 114272460;-1874191656699 -51 114272457;-8040766645967 -49 114272456;-16\
    98926384191 -47 114272455;7614704773261 -50 114272454;8111989861479 -51 114272432;-2151586\
    53427 -48 114272429;3184617574429 -50 114272428;7602488467681 -50 114272423;1641408263559 \
    -51 114272422;7797875030751 -51 114272304;18539354765905 -51 114272303;2877796474993 -50 1\
    14272301;5553895073139 -49 114272300;14361062671665 -50 114272297;-2515269236267 -49 11427\
    2296;10130186117901 -50 114272295;-13317688606549 -51 114272294;-6705620919647 -51 1142722\
    93;-1280730453655 -51 114272291;-3056635010365 -51 114272289;326212720855 -47 62914031;-49\
    87745809805 -50 62913967;-12291783872811 -51 62913966;55835441615 -47 62913965;-2752861610\
    2481 -51 62913903;2809088677661 -48 62913901;508783877877 -51 62913899;29979600007473 -51 \
    62913679;-2048155121045 -49 62913678;-10519914827411 -51 62913677;-44436590338963 -51 6291\
    3675;-6138118001359 -50 62913674;1165332213503 -51 62913673;2396019868121 -50 62913669;596\
    24444493 -46 62913668;7686500458265 -51 62913647;12574548127519 -50 62913645;-365355723720\
    85 -51 62913643;77861375950461 -51 62913641;-8691374987865 -51 62913640;7067780016131 -49 \
    62913636;2855454409571 -51 62913635;1236059878011 -48 62913615;-38812250101483 -51 6291361\
    3;8629825557189 -51 62913611;13872398597853 -49 62913609;-8199920709165 -51 62913608;-6072\
    209604835 -50 62913607;20551687458347 -51 62913604;-15551531679071 -51 62913603;-477336386\
    099 -47 62913602;-5387236017823 -51 62913583;167089207709 -49 62913581;3234155814653 -50 6\
    2913579;-36591756599613 -51 62913577;2129952660893 -50 62913576;1461981612381 -51 62913575\
    \x3b82846256679 -47 62913574;-14501462698891 -51 62913572;3642481062243 -50 62913571;-1179\
    4068282407 -51 62913570;-4916307701419 -49 62913569;-3073302859167 -50 62913551;2219728179\
    2319 -51 62913549;-1747342359395 -50 62913547;9194611007589 -51 62913540;380688639943 -47 \
    62913539;-7746295750749 -50 62913538;13395008827115 -51 62913537;-907603526401 -48 6291300\
    7;1617263650639 -48 62912943;22804786937845 -51 62912942;-143544165833 -47 62912941;103673\
    31540863 -51 62912879;1070441742477 -48 62912877;865781824083 -48 62912875;-1091080559890\
    3 -51 62912655"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 4096).take 502) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows).drop
        0).take 502 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.one 0 502 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 559
    (certificateNumeral% "119844494472001281701393717911034041792372178811490532910787199998928\
    6828267238139303129041006714967407609912638485385860816506952911125335182404705404984101\
    3434468218095007717352640309025549919138709144033996390730922191162508471773800540770236\
    7629809784298897959076914883446922622650620483461578882750436693")
    (EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.take 57)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 4096).take 502)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-22992335681819 -51 62912654;94904411\
    58951 -49 62912653;-1656253807087 -50 62912651;-1933391808955 -48 62912650;-1673352118364\
    3 -51 62912649;5430544954129 -51 62912645;515469693191 -51 62912644;-14284533653197 -50 62\
    912623;3029632031403 -47 62912621;299168182343 -49 62912619;-4793756346439 -49 62912617;-1\
    4109064839705 -51 62912616;11592324533595 -51 62912612;1220366881257 -50 62912611;12601800\
    741019 -51 62912591;-1931662819879 -51 62912589;1422697462239 -51 62912587;5222350687821 -\
    50 62912585;-26047812725979 -51 62912584;6850333745219 -50 62912583;-12912609713937 -50 62\
    912580;33453715893659 -51 62912579;-2031532961431 -50 62912578;-3252759663967 -49 62912559\
    \x3b3560239765057 -49 62912557;-942983643899 -47 62912555;519842311905 -48 62912553;122754\
    1119957 -51 62912552;-3202080431153 -50 62912551;4517965510283 -51 62912550;3745782583222\
    5 -51 62912548;-1272788028327 -50 62912547;5286320302131 -51 62912546;1474639920985 -49 62\
    912545;2515753669979 -50 62848495;-30061450859503 -51 62848431;434918547925 -46 62848430;-\
    3710069143601 -50 62848429;4259316269981 -50 62848367;-3138050288671 -51 62848365;-9007238\
    630351 -51 62848363;4076322288393 -51 62848303;-542675395031 -49 62848302;1577051009187 -5\
    0 62848301;5670135148867 -50 62848299;10253264006673 -51 62848297;1151598265323 -49 628482\
    71;-17875992593127 -51 62848269;-3698782645127 -49 62848267;814170466693 -50 62848265;-688\
    4088167765 -50 62848239;1805371622731 -49 62848237;-3532394398099 -49 62848235;10275592023\
    31 -49 62848233;-17734280865939 -51 62848143;4599221655625 -51 62848142;210127341095 -50 6\
    2848141;-10630387476919 -51 62848139;4967337875193 -50 62848138;-550636636359 -45 62848137\
    \x3b1909231808961 -49 62848136;-1139398085919 -47 62848135;-17262298867545 -51 62848133;39\
    97399814757 -50 62848132;-3661322289459 -49 62848111;-3150354124867 -51 62848109;-17863128\
    62687 -50 62848107;-3274852510751 -51 62848105;-7032200702129 -51 62848104;-2776020148681 \
    -51 62848103;20105461670253 -51 62848100;-8268864008915 -50 62848099;-4171358610373 -50 62\
    848079;4888485857879 -50 62848077;-28342168779077 -51 62848075;516616615211 -49 62848073;-\
    14475435542703 -51 62848072;-4048688727499 -50 62848071;3787414065331 -49 62848068;4669094\
    424175 -51 62848067;3285061464237 -48 62848066;-741282810637 -49 62848047;-9135061639787 -\
    51 62848045;18074574052003 -51 62848043;-9594907709239 -51 62848041;3597334857795 -50 6284\
    8040;263273192759 -50 62848039;557799202787 -49 62848036;24529891818351 -51 62848035;-2810\
    9261965037 -51 62848034;-3511439400717 -50 62848033;-6781377495809 -50 62848015;-117604463\
    1673 -50 62848013;-9492235678979 -50 62848011;2132377886153 -50 62848009;4388078550557 -5\
    1 62848008;997740499733 -49 62848007;-16418698382309 -50 62848004;-3388609363897 -51 62848\
    003;313793773121 -48 62848002;-10721385168177 -51 62848001;3703250244259 -51 62848000;-286\
    1908523975 -49 62847471;10182768792611 -50 62847407;2925328883801 -50 62847406;-3894877473\
    863 -51 62847405;13796990121811 -51 62847343;27904366067717 -51 62847341;8328589982277 -4\
    9 62847339;-436274331 -41 62847279;-3835779988205 -51 62847278;-9762191782743 -50 62847277\
    \x3b-15741366429529 -51 62847275;976309933275 -50 62847247;1295013160585 -50 62847245;-279\
    25262362877 -51 62847243;-615278241255 -46 62847215;15055054785485 -50 62847213;-430788834\
    7 -45 62847211;10150029478879 -51 62847119;6104475172953 -51 62847118;-4650677831941 -51 6\
    2847117;640727152259 -50 62847115;-3528214660139 -49 62847114;-2854957340839 -50 62847113;\
    12372532148071 -50 62847112;-907477992107 -51 62847111;-2148120668463 -49 62847109;3970156\
    954423 -51 62847108;-13340997662569 -50 62847087;11518463675635 -51 62847085;-115755204957\
    23 -51 62847083;10371580032221 -51 62847081;-1319892519315 -48 62847080;546252544069 -48 6\
    2847079;7489180030245 -49 62847076;-2220469575057 -51 62847075;13109508135529 -50 62847055\
    \x3b9786626968813 -50 62847053;23286228339307 -51 62847051;468267678993 -51 62847049;32873\
    5065829 -48 62847048;-4341387632663 -50 62847047;-16412772655361 -51 62847044;166405681635\
    95 -51 62847043;11212060588193 -51 62847042;-632892602433 -46 62847023;9033134193519 -49 6\
    2847021;-2238777383839 -51 62847019;-2809722495163 -50 62847017;-3111512451815 -50 6284701\
    6;5072336265449 -51 62847015;-44665853071 -47 62847012;-827842195323 -50 62847011;32687330\
    02383 -49 62847010;-4567423743839 -50 62847009;-1572829061855 -51 62782959;-6462000312529 \
    -49 62782767;-2904321080279 -50 62782766;-5497484620733 -50 62782765;-1498048276477 -50 62\
    782762;-886944009935 -49 62782761;-26471700659199 -51 62782735;8487200869449 -48 62782733;\
    2907591626825 -50 62782731;12901825385851 -50 62782729;15073291645837 -51 62782728;7348813\
    57465 -51 62782671;-3345240832891 -51 62782665;-969251183865 -50 62782664;-11077937607399 \
    -51 62782607;-2266942046195 -49 62782602;-9318090469403 -51 62782601;-534859993909 -50 627\
    82600;-23792754009679 -51 62782598;1923572969905 -51 62782597;210545195515 -51 62782596;-2\
    116647981193 -51 62782543;2465703570785 -51 62782541;-11691845474161 -51 62782539;-2803380\
    959903 -51 62782537;28654603576239 -51 62782536;-1958003374759 -51 62782534;-1086446497966\
    3 -49 62782532;5316232628765 -51 62782531;-834323085093 -48 62782530;-10472917633565 -50 6\
    2782479;-3246769997891 -48 62782477;5025171749067 -51 62782475;2669799525967 -51 62782473;\
    574709248355 -49 62782472;-5358846527751 -49 62782470;137169809569 -49 62782468;-559101627\
    4333 -50 62782467;14620698236391 -51 62782466;-10534982404979 -51 62782465;3063343518383 -\
    49 62782464;16640768212189 -51 62780911;-2101589184727 -51 62780847;-8277585486893 -51 627\
    80783;-5791870259891 -49 62780719;-2186010771523 -51 62780718;-2602040511759 -50 62780717;\
    -2079460214203 -50 62780715;-15123627460797 -51 62780714;9530237688853 -51 62780713;213513\
    59534561 -51 62780687;28878820318075 -51 62780685;-16841041780661 -51 62780683;38939290830\
    05 -48 62780681;445649942909 -51 62780680;11901110119313 -51 62780623;1510976746389 -51 62\
    780621;342944599675 -48 62780619;-12065085752905 -49 62780617;-8247716220935 -51 62780616;\
    132098375055 -48 62780614;-1625648624011 -51 62780559;-151653735125 -47 62780558;-87751517\
    51517 -51 62780557;19918792580441 -50 62780555;135422376387 -49 62780554;-5306779839201 -4\
    9 62780553;20034637566745 -51 62780552;-10265825814727 -49 62780550;5571782000523 -50 6278\
    0549;3304093110301 -51 62780548;-11536412165607 -51 62780527;5219877532387 -50 62780525;16\
    02284313737 -49 62780523;553132481975 -49 62780521;-9914858379791 -51 62780520;97669544465\
    1 -49 62780518;-697563044253 -47 62780516;-319243581277 -48 62780515;22801849996527 -51 62\
    780495;-66421163889 -49 62780493;-1365330240285 -50 62780491;-41163202753359 -51 62780489;\
    -40121200129517 -51 62780488;-1900702633975 -51 62780486;-17989200381247 -51 62780484;-423\
    2838378795 -48 62780483;18772120382119 -51 62780482;4521713225597 -51 62780431;-6385074398\
    231 -50 62780429;206367177105 -45 62780427;8038476868969 -50 62780425;-2417809750307 -49 6\
    2780424;2227978614287 -50 62780422;-19615966027545 -51 62780420;3108117108921 -49 62780419\
    \x3b-516510603043 -49 62780418;2503721510813 -51 62780416;-3588471611907 -51 62717423;8028\
    894850123 -51 62717231;-21194741322869 -51 62717230;-1204684928429 -48 62717229;3857125517\
    341 -50 62717226;-19419160559225 -51 62717225;-7750259602487 -50 62717199;11132732401257 -\
    51 62717197;2973922395551 -51 62717195;-21665143602093 -51 62717193;-17587430878717 -51 62\
    717192;28827148104397 -51 62717071;605501436635 -47 62717066;23347299224715 -51 62717065;7\
    407763344787 -50 62717064;21216165401535 -51 62717061;34854971378137 -51 62717060;62715920\
    58709 -50 62717007;41856112668765 -51 62717005;-42115222316999 -51 62717003;1750448343191 \
    -47 62717001;2956113038209 -51 62717000;-7073954516721 -49 62716996;-1333070026763 -49 627\
    16995;1845667777475 -51 62716994;-1490670873805 -48 62716943;10189888514417 -51 62716941;1\
    6799322374411 -51 62716939;54503082772249 -51 62716937;-1090846987815 -46 62716936;2844510\
    0250649 -50 62716932;-8090638779993 -51 62716931;-32450941258627 -51 62716930;323354559756\
    1 -48 62716929;7593381236181 -51 62716928;2416629633975 -50 62715375;2709149181065 -50 627\
    15311;-1696056395357 -51 62715247;-614706181633 -50 62715183;5234333650001 -51 62715182;-1\
    9745163458041 -51 62715181;-18887408423803 -51 62715179;16780153916809 -51 62715178;281617\
    873713 -47 62715177;14425482816705 -51 62715151;-3861928367073 -50 62715149;2049463674457\
    5 -51 62715147;-38741367613551 -51 62715145;269578766095 -45 62715144;7446706404477 -50 62\
    715023;627349818359 -49 62715022;7834888177961 -51 62715021;-4422577023337 -50 62715019;13\
    678567633549 -51 62715018;-3473775826077 -51 62715017;-16084079214065 -51 62715016;6621643\
    12197 -50 62715013;-4528247211767 -51 62715012;2265199607605 -51 62714991;11355865785801 -\
    51 62714989;-1048156156277 -48 62714987;-17814744068827 -51 62714985;37229473 -36 62714984\
    \x3b-2355315448145 -49 62714980;-609826072055 -49 62714979;-3977222888583 -49 62714959;401\
    4524608977 -51 62714957;-2224353808525 -49 62714955;-11680415788771 -50 62714953;-32609135\
    52095 -50 62714952;-6711519879 -46 62714948;1691787796895 -51 62714947;2349133480693 -49 6\
    2714946;13869825378879 -51 62714895;-793061973429 -47 62714893;-1082753301501 -50 62714891\
    \x3b-14357619495279 -50 62714889;23888871877837 -51 62714888;-2709369029489 -50 62714884;-\
    424127739787 -49 62714883;-1236564626453 -47 62714882;1407711821529 -48 62714880;806270083\
    731 -47 62651887;-4066197385999 -51 62651695;4018892061657 -50 62651694;-3312876486915 -5\
    0 62651693;-9166753335649 -51 62651690;9134071692993 -51 62651689;-1595556460681 -50 62651\
    631;11912834588935 -51 62651629;13606363029941 -51 62651627;-5719940650199 -50 62651625;-1\
    566697378441 -48 62651623;5549873712337 -51 62651599;-3054585978715 -51 62651593;-82649944\
    1639 -49 62651591;-15092037846597 -50 62651535;-2714329764881 -50 62651530;68454350255 -5\
    0 62651529;14060417469567 -51 62651527;-5025533722153 -50 62651526;-547263984389 -50 62651\
    525;20374181864437 -51 62651524;3539928630681 -49 62651503;11268563065233 -51 62651497;-19\
    258170948331 -51 62651495;1210718598281 -50 62651494;26617832306851 -51 62651492;-38190554\
    80157 -50 62651491;-4031201897567 -49 62651471;9999584279913 -51 62651465;-16463146907391 \
    -51 62651463;1784304183553 -49 62651462;-8192331874315 -49 62651460;4017031408269 -50 6265\
    1459;5481599661311 -49 62651458;-12571009909905 -51 62651407;464194566755 -49 62651405;213\
    22209392167 -51 62651403;4231997167759 -51 62651401;3741839644925 -48 62651399;12747922050\
    49 -49 62651398;-6007373949071 -49 62651396;1428818017425 -48 62651395;-40580336090521 -5\
    1 62651394;565232553571 -49 62651393;7474017158859 -51 62651392;-169906981283 -48 62649839\
    \x3b-6868582805717 -50 62649775;-10881146782771 -51 62649711;3173759955569 -50 62649647;-1\
    4993713133147 -51 62649646;17945567012547 -51 62649645;415090738725 -49 62649643;-20372398\
    799497 -51 62649642;6936586627443 -51 62649641;342506211363 -50 62649583;-3739346740843 -4\
    9 62649581;10658980854333 -50 62649579;-24222208681149 -51 62649577;-9020911996905 -50 626\
    49575;9190427321845 -51 62649551;-5456614984109 -49 62649545;-20124001576449 -51 62649543;\
    -2071876351749 -51 62649487;27293708955 -50 62649486;-4530812460563 -51 62649485;-22054070\
    58621 -49 62649483;2218252143013 -51 62649482;6627534926027 -50 62649481;7868677063523 -5\
    1 62649479;12957396778489 -51 62649478;6519724572891 -50 62649477;16099451035877 -51 62649\
    476;22393801692041 -51 62649455;1656341536087 -51 62649453;9201684284623 -51 62649451;-269\
    36214397509 -51 62649449;-17026668862715 -51 62649447;-18963665094095 -51 62649446;5636570\
    46343 -46 62649444;-60896338081 -45 62649443;3058575454797 -51 62649423;-12152036591859 -5\
    1 62649421;12510773269041 -51 62649419;-12737016654517 -50 62649417;-34140390811805 -51 62\
    649415;23135556992697 -51 62649414;-5170131627541 -51 62649412;-1679756537637 -51 62649411\
    \x3b360771715897 -51 62649410;8997684038867 -50 62649359;-6572636849573 -51 62649357;44555\
    992365 -44 62649355;-23812989219029 -51 62649353;-1021651297677 -50 62649351;-877391716285\
    5 -51 62649350;-15807114868483 -51 62649348;6296256371769 -50 62649347;-9405124206279 -51 \
    62649346;6950400294895 -51 62649344;-1192366822729 -50 62645679;1684130630497 -51 62645677\
    \x3b5529911141633 -51 62645613;-932501161541 -50 62645551;212570986667 -46 62645550;-57777\
    56505109 -50 62645549;2414088173401 -48 62645547;-2453299250799 -50 62645546;175514951869\
    9 -51 62645545;-131554823247 -48 62645487;-4085879686371 -51 62645485;579960418041 -50 626\
    45483;1777000380471 -49 62645481;-3031246013305 -51 62645479;7937525733351 -51 62645455;-7\
    934876928243 -51 62645453;-12041626027317 -51 62645451;-5289390987639 -49 62645449;5297341\
    49997 -50 62645447;-1320669923285 -51 62645446;-4890667636019 -50 62645389;-4197318728851 \
    -50 62645386;1026931048223 -49 62645385;-111985717693 -50 62645383;-598412179469 -49 62645\
    382;-7061934280863 -51 62645357;3863366670141 -51 62645353;1667611538519 -50 62645351;-205\
    1714066995 -50 62645350;184146697761 -48 62645263;-5328209333157 -51 62645261;-62871335251\
    25 -51 62645259;3215739012063 -48 62645257;984207879403 -50 62645255;2252088806505 -48 626\
    45254;-6480837527261 -51 62645252;-10069887072947 -51 62645251;-886749911001 -49 62645248;\
    17050948110331 -51 62586351;-6756225543065 -49 62586159;-739073854799 -50 62586158;-286129\
    95013081 -51 62586157;-5216160855925 -50 62586154;6886898323207 -50 62586153;-148640065988\
    29 -50 62586095;10890897702999 -50 62586093;3606734698019 -50 62586091;4276244045073 -50 6\
    2586089;-8722941807615 -51 62586087;5537800896765 -51 62585999;-19284002177009 -50 6258599\
    4;-1542235574173 -48 62585993;-12496547907967 -51 62585991;10313763711157 -50 62585989;-16\
    7097219557 -47 62585988;4440460483079 -50 62585967;2005612786471 -51 62585961;-14409646220\
    411 -51 62585959;-37094312291003 -51 62585956;3254550032799 -50 62585955;4940533861175 -5\
    1 62585935;-9368972201471 -50 62585929;-6269131678823 -51 62585927;-7199744096287 -50 6258\
    5924;6364168103665 -50 62585923;6482556567433 -51 62585922;2872740632775 -51 62585871;8332\
    957611443 -51 62585869;-18296308656615 -51 62585867;-1189298534333 -48 62585865;-254100194\
    6705 -50 62585863;38455723869199 -51 62585860;-40547606927257 -51 62585859;-9556820521145 \
    -51 62585858;8490408347985 -51 62585857;-348789500773 -47 62585856;4344531758019 -51 62584\
    303"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 4598).take 451) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows).drop
        502).take 451 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 502 451 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 915
    (certificateNumeral% "903527845668089370775640733127459266533552385065780291185308508242236\
    9915220459696205112676704475638756390190774688829619165229988391417207559717618551667115\
    4295241037815647992690572043081318565593197483509685398712876092545345380473614144814932\
    938161739618329232438105346149370707194845592644745700810852522")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 57).take 464)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 4598).take 451)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2003418782215 -50 62584239;387543988\
    1911 -51 62584175;-14646236774245 -51 62584111;-419937947855 -51 62584110;3001897571919 -4\
    8 62584109;-369043834525 -46 62584107;6794357828849 -50 62584106;1823603679611 -51 6258410\
    5;5349687067739 -49 62584047;1769250637555 -49 62584045;-5739465500877 -49 62584043;-37193\
    84473919 -50 62584041;7689801653845 -51 62584039;5260361296301 -50 62583951;1438175737365\
    7 -51 62583950;-824008115487 -51 62583949;-983622106539 -50 62583947;-3596709457793 -49 62\
    583946;6846695365381 -51 62583945;-2195929098257 -50 62583943;2401520725293 -50 62583941;-\
    1096454838447 -49 62583940;-984589823877 -47 62583919;6034961054477 -51 62583917;-35659718\
    7993 -50 62583915;7660579928251 -51 62583913;34463175420811 -51 62583911;-1200518090767 -5\
    1 62583908;328192369829 -50 62583907;-12989566388145 -51 62583887;-8679107565201 -50 62583\
    885;-8425723681803 -51 62583883;4394008438893 -51 62583881;-2105676839349 -50 62583879;-79\
    58324855311 -51 62583876;14480059188057 -51 62583875;5215805070779 -51 62583874;5084942377\
    71 -48 62583823;2401106792727 -48 62583821;5420335838931 -51 62583819;2207784723215 -50 62\
    583817;14740242987431 -51 62583815;20882504825315 -51 62583812;-4366651303151 -51 62583811\
    \x3b1050848287647 -47 62583810;4598560953905 -51 62583808;1872590622003 -48 60751151;10149\
    17815495 -51 60751149;-945765060661 -48 60751145;-5934195658447 -51 60751081;-110877108427\
    91 -50 60750991;-4034458852389 -50 60750990;-9856345873443 -51 60750989;2287522425859 -50 \
    60750986;4978112821201 -51 60750985;-16690091041925 -51 60750983;6768061134905 -50 6075098\
    1;18353577124149 -51 60750980;-356775217625 -50 60750927;-76419827219 -45 60750925;-137752\
    2993247 -50 60750921;5119531206467 -51 60750920;-5346299688841 -51 60750919;2167609042559 \
    -50 60750916;-94540918627 -45 60750915;4393043842759 -50 60750914;-226930191719 -47 607508\
    95;1444478578007 -49 60750893;-8624188010057 -51 60750889;18744972210837 -51 60750887;-153\
    23349088459 -51 60750884;3499722062555 -50 60750882;2039140109475 -51 60750881;-1777609700\
    381 -51 60750863;3384367877567 -51 60750861;-5311073098047 -50 60750857;-14571237707319 -5\
    1 60750855;5029330011287 -51 60750852;-989342684293 -48 60750850;-1763221795975 -50 607508\
    49;-5979411834121 -51 60750848;-6677310532303 -50 60554735;5592580891985 -51 60554671;3417\
    819362659 -50 60554543;-3375916933095 -51 60554542;8327007165471 -50 60554541;43932496341\
    5 -51 60554538;-14106470527427 -51 60554537;36392895073193 -51 60554479;3846366622483 -49 \
    60554477;-31293257469951 -51 60554473;-4415300990155 -50 60554471;616004926431 -50 6055444\
    7;-1925252568115 -49 60554441;-2278059042375 -51 60554439;-2349335491563 -49 60554383;5248\
    76567179 -48 60554382;2457216263625 -49 60554381;16911167851237 -51 60554378;719676979193 \
    -48 60554377;-427464269375 -46 60554375;-10093412796969 -51 60554374;-21498058313691 -51 6\
    0554373;-4548127281849 -50 60554372;18778921482727 -50 60554351;-3360399011957 -51 6055434\
    9;-15348715438913 -50 60554345;2380999540653 -50 60554343;-75390348497 -47 60554342;549334\
    4323581 -51 60554340;13981975163197 -51 60554339;-5124304261269 -51 60554319;-121027812200\
    1 -48 60554317;1989752188375 -50 60554313;11301726089965 -50 60554311;-24950581540251 -51 \
    60554310;3808938261817 -50 60554308;-16177340639115 -51 60554307;-8600665277 -43 60554306;\
    -11577097266963 -51 60554287;-13436483557715 -51 60554281;-429639950727 -46 60554279;-2844\
    3890268705 -51 60554276;-12972268406979 -51 60554275;1493946394803 -49 60554274;1790436627\
    5379 -50 60554255;1565050226001 -49 60554253;-5673788125673 -51 60554249;95872423973 -50 6\
    0554247;4328357022873 -51 60554246;-8911344042321 -51 60554244;20802928305275 -51 60554243\
    \x3b-15894771525033 -51 60554242;-15642904413955 -51 60554241;-750870052473 -48 60554240;4\
    396100052211 -51 60552687;-547640727187 -48 60552623;1054339434595 -47 60552495;9072630519\
    21 -49 60552494;-1020884468851 -51 60552493;13416131760273 -51 60552490;193933518491 -50 6\
    0552489;-2958772485333 -49 60552431;27833439843711 -51 60552429;-146275281167 -50 60552425\
    \x3b-5035842723529 -50 60552423;8778409724369 -49 60552399;5508636691347 -50 60552397;-194\
    2983608267 -49 60552393;18026249094989 -50 60552391;7697505284499 -51 60552390;-8634402403\
    739 -49 60552335;6180409229645 -50 60552334;-22107443307263 -51 60552333;2320790634415 -5\
    0 60552330;3730538866121 -48 60552329;1663198961511 -49 60552327;-42993638970219 -51 60552\
    326;-13829561680145 -51 60552325;4444596077495 -50 60552324;15524143803181 -51 60552303;-5\
    476761755821 -49 60552301;-17181130802165 -51 60552297;16502624571169 -51 60552295;6379908\
    018325 -50 60552294;5865782284655 -51 60552292;13511769469663 -51 60552291;-1439166390263 \
    -47 60552271;-857391073 -45 60552269;58958984746173 -51 60552265;-5598501719143 -50 605522\
    63;104146065745 -48 60552262;13199711422917 -49 60552260;-3470784158817 -50 60552259;71769\
    93440195 -51 60552258;-433334172931 -50 60552207;12564844585703 -51 60552205;-774343704079\
    5 -49 60552201;4458373180111 -50 60552199;1135062838181 -51 60552198;30668453069 -48 60552\
    196;3746489685587 -50 60552195;9967967015685 -50 60552194;2093090330499 -50 60552192;-1609\
    932402979 -51 60489199;-3263802042861 -51 60489135;-46868282541 -51 60489134;-205074136655\
    5 -51 60489133;535831957909 -50 60489007;24531810184837 -51 60489006;-14538156132263 -51 6\
    0489005;4062597345407 -51 60489002;8432793474281 -51 60489001;-13679686335199 -51 60488943\
    \x3b28593336976505 -51 60488941;20086820529529 -51 60488937;-1850847712183 -49 60488935;22\
    965365483885 -51 60488847;-5457954748429 -49 60488846;17911713086057 -51 60488845;-7813883\
    553439 -51 60488842;20894259737385 -50 60488841;6218051479319 -50 60488839;-1265299275286\
    9 -51 60488837;6358461065431 -51 60488836;9834725622483 -51 60488815;3750107852777 -50 604\
    88813;-237234930873 -45 60488809;1774637233277 -49 60488807;-6924997238247 -49 60488804;84\
    78496145731 -50 60488803;-34249473070689 -51 60488783;-5076788585623 -50 60488781;18192275\
    095395 -51 60488777;-10211585167033 -50 60488775;50105078265101 -51 60488772;697240870885\
    9 -51 60488771;9992201906567 -50 60488770;5616395115527 -51 60488751;-1837368979065 -50 60\
    488749;-14006787713343 -51 60488745;1732050356875 -49 60488743;-26415853458165 -51 6048874\
    0;9716764253127 -50 60488739;8711144643837 -50 60488738;226645014161 -49 60488737;67974500\
    93841 -51 60488719;1343916425255 -50 60488717;-15076459617201 -51 60488713;-1456835078321\
    1 -50 60488711;-2880337133021 -49 60488708;-1425974190459 -50 60488707;-699723966281 -47 6\
    0488706;-1343597209587 -51 60488705;-4724427248173 -49 60488704;2645674014045 -49 60487151\
    \x3b-3848401564533 -49 60487087;-10421854452973 -49 60486959;-1697427742401 -49 60486958;-\
    204296787675 -51 60486957;7762373137779 -51 60486954;8626049579105 -51 60486953;-697636492\
    2031 -50 60486895;-456098723621 -49 60486893;8850356347197 -50 60486889;4192388578441 -48 \
    60486887;-11479827435121 -51 60486799;7872408400959 -50 60486798;4971004326571 -49 6048679\
    7;-3714150396535 -51 60486794;-2931576283483 -48 60486793;-96080426197133 -51 60486791;-19\
    97166609599 -49 60486789;494101226861 -50 60486788;-10932205422203 -51 60486767;3883902541\
    95 -48 60486765;-44413983540105 -51 60486761;-91645126512561 -51 60486759;1475803876393 -4\
    7 60486756;5581210680125 -50 60486755;15476876810667 -51 60486735;-36159518633 -45 6048673\
    3;-8529815234739 -50 60486729;-1268153179689 -47 60486727;10022937830873 -51 60486724;5965\
    605152321 -49 60486723;7318129184121 -50 60486722;-24809613512939 -51 60486671;30362052763\
    91 -51 60486669;1316120565333 -47 60486665;15625157433917 -50 60486663;-14556093023767 -5\
    1 60486660;-4914530543259 -50 60486659;4614082708119 -50 60486658;9875103359951 -50 604866\
    56;10314696732355 -51 60480943;5346103996999 -51 60480942;-15718132044085 -51 60480941;-51\
    8193123103 -51 60480815;5723390446455 -51 60480814;220154355023 -51 60480813;-908324404177\
    1 -50 60480810;-3961550281287 -51 60480809;-872303874201 -48 60480751;-2667981339679 -51 6\
    0480749;458351877197 -46 60480745;343347299333 -50 60480743;12687234817481 -51 60480655;96\
    786500709 -47 60480654;-11693613241399 -50 60480653;16094205541431 -50 60480650;-123104343\
    12897 -51 60480649;-137595080989 -50 60480647;-9598872652737 -51 60480645;901800711465 -5\
    0 60480644;-140165096029 -47 60480591;11738432931461 -50 60480589;10753045210995 -51 60480\
    585;-10964501594411 -50 60480583;-7594935660529 -50 60480580;-3134984144027 -51 60480578;-\
    10407796617905 -51 60480559;-25564831720673 -51 60480557;3549228067523 -50 60480553;-98163\
    4303885 -48 60480551;-1154647295021 -51 60480548;-11987847904395 -50 60480546;893973871696\
    3 -50 60480545;-109240416403 -51 60480527;-731062730607 -51 60480525;-9232553254749 -50 60\
    480521;20118036315811 -51 60480519;14329787264387 -51 60480516;977482910383 -51 60480514;4\
    348850843629 -49 60480513;-2194249039537 -49 60480512;118663804187 -46 50265389;-703315796\
    449 -51 50265387;-1365147835225 -50 50265386;22977061688049 -52 50265385;-2837999210555 -5\
    0 50265327;-13614202284651 -51 50265324;542741008207 -49 50265323;1379750517689 -50 502653\
    22;1139648944581 -51 50265321;-5365129047605 -51 50265320;4804472735977 -50 50265319;24967\
    36369409 -51 50265263;-1595932280081 -50 50265261;1404466268601 -51 50265259;133256018791 \
    -46 50265258;4481923455 -49 50265257;-3218250124553 -50 50265255;26470605242533 -52 502652\
    53;13073800471 -48 50265231;-14407018124563 -51 50265229;-4805388499535 -49 50265227;27405\
    32859443 -48 50265226;-1669597712883 -50 50265225;-11777662598271 -51 50265223;12678688240\
    39 -48 50265221;24917148196415 -52 50265220;-111064458915 -48 50265167;-734706908457 -48 5\
    0265165;11269694573243 -51 50265164;89149944037 -45 50265163;-9303137539221 -51 50265162;5\
    0047791099 -48 50265161;-581177827967 -51 50265160;516934571777 -50 50265159;923751750256\
    3 -50 50265157;1708644287585 -51 50265156;32742562672155 -52 50265155;1035123107191 -49 50\
    265154;2486185306073 -50 50265135;1616506852963 -51 50265133;-95168246547 -45 50265131;194\
    8709852037 -48 50265130;90511816465 -47 50265129;-2510384854517 -51 50265127;266382125333 \
    -46 50265125;285244911995 -48 50265124;-25673233914057 -51 50265122;8546900864497 -51 5026\
    5121;4170960622323 -50 50265103;-3052837050611 -50 50265101;1668934626863 -51 50265099;828\
    8988983693 -50 50265098;-2652202246701 -50 50265097;-24299369664529 -51 50265095;-85583145\
    3037 -48 50265093;7351310258257 -51 50265092;13352777505629 -51 50265090;-5521321848195 -5\
    0 50265089;22374996326749 -52 50265088;-11192454020259 -51 50068975;-2772428951421 -49 500\
    68911;-663771402463 -48 50068909;3742721411917 -51 50068879;-11737827074927 -51 50068877;1\
    2401367251053 -50 50068876;4595462039227 -51 50068847;-21351456298763 -50 50068845;1438057\
    691029 -51 50068844;-721012818395 -50 50068843;43043460875691 -51 50068815;-4773340351023 \
    -50 50068813;10691718671575 -51 50068812;-3003477547721 -49 50068811;-894238300831 -48 500\
    68810;-24051542769715 -51 50068783;-8802334649005 -50 50068781;-26683284534365 -50 5006878\
    0;-24647992400379 -51 50068779;-384650426123 -49 50068778;8500994551529 -50 50068777;-5193\
    323889545 -50 50068719;108122704903 -44 50068717;8948952351769 -51 50068716;-1548377287479\
    3 -51 50068715;46252152720105 -51 50068714;-15131075436863 -51 50068713;13298368158309 -5\
    1 50068711;-28420157164067 -51 50068687;18404070669917 -51 50068685;8427223363159 -51 5006\
    8684;-4901846508875 -49 50068683;2753346581845 -48 50068682;35128542489675 -51 50068681;-7\
    331728804755 -49 50068679;20422770279617 -51 50068678;66587891803097 -51 50068655;-2814089\
    5945549 -51 50068653;7352293343363 -51 50068652;-233484359349 -48 50068651;10626359127331 \
    -51 50068650;4184408971877 -49 50068649;-1816764886891 -49 50068647;-11867418009979 -50 50\
    068646;-2575645179249 -50 50068645;-6300448453481 -49 50068623;-6759106040647 -51 50068621\
    \x3b9664926753083 -50 50068620;1301993184477 -50 50068619;2325054501727 -51 50068618;48465\
    51915513 -51 50068617;-41777204359625 -51 50068615;13698387462899 -51 50068614;5387041544\
    9 -51 50068613;59624444493 -46 50068612;-2269471862309 -49 50068591;17000195615989 -51 500\
    68589;41335245724069 -51 50068588;10224324788645 -50 50068587;20312445331809 -51 50068586;\
    44038606000893 -51 50068585;-5653329373835 -49 50068583;-35207002798681 -51 50068582;43969\
    84173761 -50 50068581;540564282883 -47 50068580;-18754463554095 -51 50068579;842248872590\
    9 -49 50068559;16442499503971 -50 50068557;-22827989207177 -51 50068556;-441860696917 -48 \
    50068555;-30994327616109 -51 50068554;-23688610874797 -51 50068553;16112109563527 -51 5006\
    8551;-11579218976215 -50 50068550;14080315421165 -51 50068549;1933393369785 -50 50068548;-\
    16408912900371 -51 50068547;326699791933 -49 50068546;-4273021120291 -50 50068527;10932903\
    792915 -50 50068525;-558852371283 -46 50068524;14304775312539 -51 50068523;2195721841795 -\
    49 50068522;6240066555239 -51 50068521;-24827807706725 -51 50068519;29062515427941 -51 500\
    68518;41711764201483 -51 50068517;-10891209386469 -50 50068516;2320482070279 -51 50068515;\
    -1802067576379 -47 50068514;13878626614465 -51 50068513;2995118361657 -48 50068495;-197557\
    04191519 -51 50068493;6627972549237 -51 50068492;1273244007965 -50 50068491;-1189228559821\
    5 -49 50068490;-19930915606117 -50 50068489;5979393541635 -50 50068487;-2341468645611 -48 \
    50068486;-7628161621931 -51 50068485;26602216665761 -51 50068484;46450719497 -46 50068483;\
    -48790501638833 -51 50068482;1308470813977 -51 50068481;-37018521565749 -51 50068480;-1533\
    36400747 -49 50067951;7487176388229 -51 50067887;138537474055 -43 50067885;13119560139 -4\
    5 50067855;-784604943839 -50 50067853;-20685255079149 -51 50067852;-312826739977 -51 50067\
    823;-10243270238657 -51 50067821;14781799141219 -51 50067820;-20193272699657 -51 50067819;\
    -3858567066427 -50 50067791;4513130434635 -50 50067789;-17698201129193 -51 50067788;-11060\
    693135635 -50 50067787;-8038730323199 -51 50067759;-11970728053231 -51 50067757;7204780440\
    87 -47 50067756;1519922210743 -51 50067755;-6575369965811 -50 50067754;9314979700475 -51 5\
    0067753;-2806711740823 -49 50067695;-6077091064015 -51 50067693;-5565475759057 -50 5006769\
    2;1499486480089 -47 50067691;-9265739436375 -51 50067690;4175153791211 -49 50067689;-46833\
    48256851 -50 50067687;-619452693721 -45 50067663;-31856863004235 -51 50067661;-11482677780\
    933 -50 50067660;2722246036761 -51 50067659;10345167673743 -51 50067658"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 521).take 370) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.rows).drop
        9).take 370 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.one 9 370
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 5049).take 471) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows).drop
        441).take 471 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 441 471
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 841
    (certificateNumeral% "119757038044525830144542266483299206288071946800064206912190626868698\
    9876178266420082119816083957826539189480976708754824878929223511147469157354862881383667\
    6476818836918993363215361263888947829514022056018631821923379945095365561836970293080448\
    9593065474892339790103532272171170667133296946230228520358554282")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 521).take 370)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 5049).take 471)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3514798529823 -51 50067657;-271995686\
    53805 -51 50067655;2804535516507 -51 50067654;39109889225 -48 50067631;-2462877504461 -49 \
    50067629;1660674991549 -51 50067628;-789103356017 -49 50067627;1263361825231 -51 50067625;\
    -867418555659 -49 50067623;6013443866527 -51 50067622;-6591946036703 -50 50067599;-2969947\
    8882509 -51 50067597;-5929270902809 -50 50067596;-18906705718959 -51 50067595;217396473426\
    1 -51 50067594;-18512420472373 -51 50067593;-1553259619721 -50 50067591;-4171807587943 -5\
    0 50067590;-4471010248919 -50 50067589;-832147415815 -51 50067588;-8925541667461 -51 50067\
    567;7052945327197 -49 50067565;1187330668449 -50 50067564;-1147304903321 -50 50067563;-798\
    5341744617 -51 50067562;-2093622148753 -49 50067561;-18510535747837 -51 50067559;268914706\
    75385 -51 50067558;-775203412973 -50 50067557;-7133562216233 -51 50067556;-11014579692227 \
    -51 50067555;1643228826435 -51 50067535;683676233 -46 50067533;-106316060817 -47 50067532;\
    -15902313442071 -51 50067531;192482944583 -48 50067530;6066559519763 -50 50067529;-1156092\
    646521 -51 50067527;-6665535853737 -51 50067526;-2044503600021 -49 50067525;616039106939 -\
    50 50067524;2487211225285 -50 50067523;422810673551 -50 50067503;18584164138373 -51 500675\
    01;7037962243529 -51 50067500;-12369591585125 -51 50067499;58950359375 -50 50067498;-10901\
    411825161 -51 50067497;-4033736858191 -50 50067495;-15696354327225 -51 50067494;3375292083\
    689 -51 50067493;-10066503338591 -51 50067492;-7698645404649 -51 50067491;2982708140847 -5\
    1 50067490;-1907506377895 -50 50067489;-5473645502857 -50 50066927;-2367919781347 -49 5006\
    6863;-4615287592271 -50 50066861;-3426347056591 -49 50066831;11036180703445 -50 50066829;7\
    308630164467 -51 50066828;-32742626664999 -51 50066799;-24103017133799 -51 50066797;549913\
    657189 -47 50066796;2068498396741 -49 50066795;7525996141873 -50 50066767;34851818244893 -\
    51 50066765;-8223423386449 -51 50066764;13156714959473 -50 50066763;422608421645 -50 50066\
    762;1555301097285 -48 50066735;1758491136443 -47 50066733;4621250302473 -48 50066732;-4065\
    61626779 -48 50066731;2751095206273 -47 50066730;-20691075477687 -51 50066729;48220949460\
    5 -50 50066671;-6966007733337 -51 50066669;29445242322145 -51 50066668;-23712749301461 -5\
    1 50066667;14922660856481 -49 50066666;-8006295556241 -50 50066665;188718650745 -43 500666\
    63;-19235951004195 -51 50066639;4846003792303 -51 50066637;1349140334127 -49 50066636;-123\
    64129596239 -51 50066635;6029795598935 -51 50066634;-25630220489763 -51 50066633;767479852\
    7127 -51 50066631;18602354489335 -51 50066630;2662547922509 -48 50066607;-10016708108117 -\
    50 50066605;6642844511225 -49 50066604;-3614694728563 -48 50066603;15640501381887 -51 5006\
    6602;20885487503315 -51 50066601;-6422595273437 -49 50066599;4356253992163 -49 50066598;-6\
    00412178047 -49 50066597;-70020929699 -50 50066575;-21135949264577 -51 50066573;-166785356\
    791 -46 50066572;-12959355686841 -51 50066571;-5221980363237 -50 50066570;-65363040497 -4\
    6 50066569;-6783423976817 -49 50066567;-703804022067 -51 50066566;-8648916400153 -51 50066\
    565;3479167760891 -51 50066564;-17470353956695 -51 50066543;-18182663394803 -51 50066541;-\
    3405736111595 -50 50066540;-12924043896995 -51 50066539;-1374276036457 -50 50066538;280090\
    1509757 -49 50066537;-22542791718023 -50 50066535;-2159004485983 -49 50066534;179198942240\
    45 -51 50066533;93186924809 -49 50066532;-8556988154201 -51 50066531;40143488611417 -51 50\
    066511;5586860645861 -50 50066509;-27780598118677 -51 50066508;5671743609031 -50 50066507;\
    -2427866778481 -50 50066506;-10932237846531 -50 50066505;-31961016483297 -51 50066503;-429\
    0167394901 -50 50066502;47656193443661 -51 50066501;12308189037167 -51 50066500;4783461165\
    0747 -51 50066499;355475827917 -49 50066498;-43300187504673 -51 50066447;-1225484677501 -5\
    0 50066445;-3514992404593 -51 50066444;-11996223140207 -50 50066443;15058153951643 -51 500\
    66442;-5366992223471 -49 50066441;814105451277 -49 50066439;20349884230741 -51 50066438;10\
    20203962483 -50 50066437;1389303049785 -51 50066436;-21450637409405 -51 50066435;-29458205\
    56295 -50 50066434;9079661885981 -50 50066432;-12693176582269 -51 50065903;222234014737 -4\
    7 50065839;-5604204767595 -50 50065837;-638215970331 -47 50065807;-1011263724925 -47 50065\
    805;-2618648416927 -49 50065804;-3307329908119 -50 50065775;-636719971419 -51 50065773;111\
    15620806901 -51 50065772;-743702765663 -49 50065771;45308160917 -43 50065743;-108543715120\
    37 -51 50065741;8615610474259 -51 50065740;316266436487 -49 50065739;-870774121973 -50 500\
    65711;10885599066851 -50 50065709;8360850785881 -51 50065708;2157994451099 -51 50065707;80\
    54976173127 -51 50065706;-188624333623 -47 50065705;13218568432813 -51 50065647;-782417459\
    8039 -51 50065645;-941083430395 -48 50065644;23467851260121 -51 50065643;15953580609241 -5\
    1 50065642;3466439872175 -48 50065641;16150219403349 -51 50065639;-3547639512205 -49 50065\
    615;15592702183313 -51 50065613;4848663536719 -51 50065612;-385408863457 -48 50065611;1281\
    3209018519 -51 50065610;8068071945013 -51 50065609;6216352745977 -50 50065607;101255874377\
    5 -50 50065606;13909094546029 -51 50065551;-4019093661089 -49 50065549;9425098541199 -50 5\
    0065548;-6214562426687 -51 50065547;129248940993 -47 50065546;2899000331199 -49 50065545;-\
    14440257913531 -51 50065543;-11125749154297 -51 50065542;-11463333600191 -51 50065519;1556\
    948862945 -48 50065517;-955629049501 -48 50065516;2555897364075 -51 50065515;-27887703209\
    9 -49 50065514;-24960120341607 -51 50065513;146732861193 -47 50065511;-107435036211 -48 50\
    065510;-12324633167847 -51 50065487;-3066691717379 -51 50065485;12867805685803 -51 5006548\
    4;-5179538267987 -51 50065483;204083250903 -51 50065482;3259787342161 -50 50065481;6867829\
    71777 -48 50065479;9044763437279 -50 50065478;3266259569925 -51 50064879;-12769328095335 -\
    50 50064815;-9980443160545 -51 50064813;31022364989329 -51 50064751;-823787115169 -49 5006\
    4749;-470921911639 -50 50064748;19856841502685 -51 50064747;-5990827712817 -50 50064559;-1\
    669084875619 -47 50064557;-5807451428861 -51 50064556;6483125166607 -51 50064555;-11588207\
    464673 -51 50064554;-7067330391269 -51 50064549;1294412687319 -49 50064527;-2901759259945 \
    -50 50064525;-8231775957249 -51 50064524;12968750275909 -50 50064523;15034376412815 -51 50\
    064522;26373964970571 -51 50064521;-10354589902053 -51 50064517;1744160973273 -48 50064516\
    \x3b-3743653256963 -48 50064495;-196487461655 -51 50064493;-1269027123377 -46 50064492;-34\
    75434837573 -48 50064491;-47121585943 -47 50064490;-10531429340015 -51 50064489;9258177368\
    31 -48 50064487;-13265894747305 -50 50064485;4970379041181 -48 50064484;3323503497895 -49 \
    50064483;40104225420021 -51 50064431;18237185553415 -51 50064429;-15202943460021 -51 50064\
    428;-959365531153 -47 50064427;-724656835083 -49 50064426;-15167900352193 -51 50064425;-56\
    82008086355 -50 50064423;11963612340531 -51 50064422;435382667755 -51 50064421;-2875071683\
    1755 -50 50064420;27359016254017 -51 50064419;15916221063225 -50 50064417;6079418543293 -5\
    1 50064399;-2890727434745 -51 50064397;402294189385 -51 50064395;9119637935841 -51 5006438\
    9;-27168668526575 -51 50064388;-2572939331275 -50 50064387;-15463889922097 -51 50064385;40\
    27161699097 -51 50064384;-17401305960193 -51 50063855;1477478239275 -49 50063791;448164902\
    9817 -51 50063789;-133570720527 -50 50063727;9751579414417 -51 50063725;-1817900531783 -4\
    8 50063724;1753312757355 -49 50063723;3587672194049 -50 50063535;26304324969787 -51 500635\
    33;36873411906963 -51 50063532;4545867759517 -51 50063531;1386962303861 -50 50063503;-6819\
    767628911 -49 50063501;-9529386438337 -51 50063500;1773619351393 -48 50063499;-12930096294\
    559 -51 50063498;-6207987743259 -50 50063497;-32912208483 -48 50063493;761230883607 -49 50\
    063492;-10796019615093 -50 50063471;5807822095349 -50 50063469;16649917339023 -51 50063468\
    \x3b-50262961969773 -51 50063467;3117959688869 -50 50063466;1967184933375 -50 50063465;317\
    9456494103 -50 50063463;-28883516705397 -51 50063461;580647953817 -49 50063460;-2318647421\
    8703 -51 50063459;-30736584435199 -51 50063407;-26277209472709 -51 50063405;3112134271012\
    9 -51 50063404;12977515087069 -51 50063403;-1172538925571 -48 50063402;-29896854824821 -5\
    1 50063401;-26051556176839 -51 50063399;27762069845049 -51 50063398;5557328211289 -50 5006\
    3397;18395787109749 -50 50063396;105459559779 -50 50063395;1838124381459 -48 50063393;-435\
    9565071827 -51 50060783;26643820735671 -51 50060719;-7521655539689 -51 50060717;-207494788\
    46119 -51 50060687;242954258115 -49 50060685;-4946319812725 -50 50060684;2117457558471 -5\
    1 50060655;-184255132575 -51 50060653;-409803562867 -47 50060652;-1398969290225 -47 500606\
    51;2996859316291 -51 50060463;-15963162378123 -51 50060461;1007165769125 -48 50060460;1782\
    759284917 -50 50060459;-461480662575 -47 50060431;-576737701353 -50 50060429;1400320647347\
    1 -51 50060428;-17652542745943 -51 50060427;1835860571999 -50 50060426;-7110817972571 -51 \
    50060425;-6941501781455 -51 50060421;-2633004305633 -50 50060420;-22175425428405 -51 50060\
    367;8665814632615 -51 50060365;9987902809687 -51 50060364;-10453181840781 -50 50060363;406\
    814283185 -48 50060362;-13216258521413 -51 50060361;8038347311281 -51 50060359;34561016072\
    7 -46 50060357;-2319812268841 -50 50060356;-1803374068815 -50 50060354;5877561045679 -51 5\
    0060335;7426547508237 -50 50060333;367676405617 -47 50060332;12333741157945 -50 50060331;2\
    511860607555 -49 50060330;-10282225838271 -50 50060329;11411794437721 -51 50060327;-747896\
    374783 -51 50060326;-927086281783 -48 50060325;-209632775215 -46 50060324;1090922639723 -4\
    7 50060322;-4609359698129 -49 50060321;-10333880765315 -51 50060303;150635184591 -46 50060\
    301;-12080907176507 -51 50060300;-3555655227355 -51 50060299;-4941114068485 -51 50060293;-\
    4490843231567 -49 50060292;135683525133 -46 50060290;-2382565583945 -50 50060289;-14835746\
    4785 -48 50059759;19994856469381 -51 50059695;6460222802735 -51 50059693;9453795900901 -5\
    0 50059663;5418482169933 -51 50059661;4874713166705 -51 50059660;-24542934107623 -51 50059\
    631;17118928145935 -50 50059629;4130054558935 -51 50059628;-5230033613869 -51 50059627;478\
    2625384875 -50 50059439;-2306162241961 -50 50059437;-621762876779 -51 50059436;-1116640994\
    735 -51 50059435;7841755757215 -51 50059407;-10253041516769 -51 50059405;8313151624989 -5\
    0 50059404;2873318614901 -50 50059403;-1396966002811 -50 50059402;-9458430369829 -51 50059\
    401;-1804546116665 -49 50059397;-3531359648573 -51 50059396;-12678354244119 -50 50059343;1\
    0264006401997 -51 50059341;-4764688796345 -50 50059340;-22051580279975 -51 50059339;218356\
    40144171 -51 50059338;5891625662291 -51 50059337;135576225109 -51 50059335;-2235527188925 \
    -51 50059333;1564490688639 -50 50059332;8204471693199 -51 50059330;4658917149103 -50 50059\
    311;14889800454385 -51 50059309;-11363072247075 -50 50059308;24677167620135 -51 50059307;-\
    7474017141653 -50 50059306;-15866082561697 -51 50059305;19595003453353 -51 50059303;960468\
    8028389 -51 50059302;3309396560233 -50 50059301;11834717902739 -51 50059300;-308141083598\
    3 -51 50059298;-6498948691165 -50 50059297;-600763286551 -50 50003439;488459443059 -49 500\
    03375;516134166663 -47 50003373;4211041748463 -50 50003343;-912714486619 -48 50003341;1520\
    678011409 -50 50003340;-20163400425553 -51 50003311;-12760888623043 -51 50003309;646279377\
    645 -50 50003308;3333901786257 -51 50003279;-7090586459571 -50 50003277;-5635990781599 -5\
    1 50003276;26602352287 -48 50003275;-5397665616735 -51 50003274;-12867986449777 -51 500032\
    47;2059166165303 -49 50003245;-18436162921379 -51 50003244;10234989111989 -51 50003243;264\
    01288561771 -51 50003242;-7282782620089 -49 50003241;5701036655243 -49 50003183;-412311508\
    887 -49 50003181;13579877598901 -51 50003180;4852459679155 -50 50003179;-2090544252203 -4\
    8 50003178;8720632184219 -50 50003177;-6172961625967 -50 50003175;12475943321541 -50 50003\
    119;8672272896459 -51 50003117;422230289333 -45 50003116;-28914481606647 -51 50003115;-408\
    43708803935 -51 50003114;5940728450651 -51 50003113;10001240637345 -50 50003111;1248474404\
    8435 -50 50003109;-10827531821435 -51 50003087;-22017682708937 -50 50003085;-163492447968\
    1 -50 50003084;-15281916189193 -50 50003083;-9418294064401 -51 50003082;-119356162015 -50 \
    50003081;-1668393264673 -50 50003079;-3875990451653 -51 50003077;22159115510863 -51 500030\
    76;1024442990111 -50 50003055;-5050887672713 -49 50003053;13181126805581 -50 50003052;-693\
    917135981 -51 50003051;-9652551763823 -51 50003050;-32300879658703 -51 50003049;-349384217\
    775 -51 50003047;-5025333211111 -51 50003045;1017094303557 -49 50003044;-15091414916213 -5\
    0 50003043;31335457758077 -51 50003023;-613106449451 -51 50003021;-41050484608249 -51 5000\
    3020;-4181614517715 -51 50003019;-1011492599359 -50 50003018;-8406352995431 -51 50003017;5\
    890621284645 -50 50003015;-2868934093597 -50 50003013;-9180666330429 -51 50003012;-3417170\
    586913 -51 50003011;2266219451093 -50 50003010;-16215078738945 -51 50002991;2452611989164\
    1 -51 50002989;2875708974345 -50 50002988;6484169359923 -51 50002987;15607419387661 -51 50\
    002986;-2238146050595 -47 50002985;-2125111878891 -50 50002983;-7288033342143 -50 50002981\
    \x3b15693390624387 -51 50002980;-2550811497601 -49 50002979;-31711723851043 -51 50002978;-\
    1454376967359 -49 50002977;17061340277015 -50 50002959;-9230248995501 -51 50002957;1405423\
    825897 -48 50002956;1609584259717 -49 50002955;-5351470124939 -50 50002954;-7625808191743 \
    -50 50002953;-46526097638973 -51 50002951;-2706715786989 -49 50002949;54716771553 -51 5000\
    2948;8799950396019 -50 50002947;-18364451944469 -51 50002946;-15811853319727 -51 50002945;\
    -4049063477527 -49 50002944;-16437212344203 -51 50001391;-436274331 -41 50001327;100069710\
    7393 -50 50001295;924560863517 -48 50001263;33708765737935 -51 50001231;-3835779988205 -5\
    1 50001229;1598569262507 -47 50001228;2112739459153 -48 50001227;-9912344620511 -51 500012\
    26;-10670108920285 -51 50001199;-9762191782743 -50 50001197;-6610861264053 -51 50001196;11\
    199152816873 -51 50001195;14757154146581 -51 50001194;-3894877473863 -51 50001193;38444245\
    741689 -51 50001135;-15741366429529 -51 50001133;-37817013348797 -51 50001132;125315160714\
    03 -50 50001131;1156434430005 -47 50001130;21070089359393 -51 50001129;29271176675033 -51 \
    50001127;-7911481027677 -51 50001071;-3528214660139 -49 50001069;16936295814617 -51 500010\
    68;-8555945880725 -50 50001067;-6676288785393 -50 50001066;27747197485 -44 50001065;350805\
    9034611 -51 50001063"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 891).take 480) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.rows).drop
        379).take 480 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 379 480
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 5520).take 346) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows).drop
        400).take 346 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.two 400 346 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 826
    (certificateNumeral% "119846208990821060515287010395757863692828233623186949468846504709382\
    6273413018172210194794151170253848793108679762731396711315227608843511119394606145212070\
    4507179284340389630248460571116608744249638827181161167021777669891204040498977437349336\
    6983518429733332015007021392291091285748375923244749096109823338")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 891).take 480)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 5520).take 346)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-17794998834479 -51 50001061;23860103\
    398711 -50 50001039;-2854957340839 -50 50001037;433781149785 -49 50001036;9628713117907 -5\
    0 50001035;29587506064131 -51 50001034;-4650677831941 -51 50001033;3202779620421 -48 50001\
    031;-123900734465 -46 50001029;3970156954423 -51 50001028;-39581946938997 -51 50001007;103\
    71580032221 -51 50001005;1528361545817 -49 50001004;11566372838039 -51 50001003;-128038189\
    19 -44 50001002;6997002528411 -51 50001001;-18096869329777 -50 50000999;-9885727697585 -5\
    1 50000997;36116783379015 -51 50000996;-13811897618873 -50 50000995;-1313357257247 -51 500\
    00975;468267678993 -51 50000973;16518046817863 -51 50000972;-9692422188413 -51 50000971;-1\
    708198131533 -47 50000970;24397728598469 -51 50000969;26504511602747 -51 50000967;89318106\
    17255 -51 50000965;-2049699909473 -48 50000964;38782505638843 -51 50000963;4152722078479 -\
    50 50000962;-24647313904603 -51 50000911;-2809722495163 -50 50000909;-1141517013597 -48 50\
    000908;152722816641 -47 50000907;1331948115057 -46 50000906;3690794903017 -48 50000905;-32\
    491101516421 -51 50000903;21679201839655 -51 50000901;5809270960111 -51 50000900;-11148393\
    537379 -51 50000899;26303031405059 -51 50000898;-6547226563499 -51 50000896;2828452104093 \
    -49 49999343;-10912101763673 -50 49999279;3073107512351 -50 49999277;13547876664739 -51 49\
    999247;-17450924246115 -51 49999245;-6936940978079 -50 49999244;17152850143479 -50 4999921\
    5;17929527747183 -50 49999213;16817433635535 -51 49999212;1885829238271 -48 49999211;-6118\
    541898537 -51 49999183;-12170655244101 -51 49999181;-3162222343167 -51 49999180;6851064892\
    649 -50 49999179;4271911836887 -50 49999178;-3411140412135 -50 49999151;332922155197 -46 4\
    9999149;-9003468481989 -50 49999148;1316731710907 -49 49999147;-2584978800257 -51 49999146\
    \x3b-4951946038009 -50 49999145;-3870047112793 -50 49999087;-104319120601 -46 49999085;-89\
    7994200455 -51 49999084;-902179193435 -49 49999083;-83034614035 -47 49999082;221876065397 \
    -45 49999081;-494800716553 -51 49999023;-18975766643849 -51 49999021;19831167063323 -51 49\
    999020;-32357564968399 -51 49999019;2432861463153 -51 49999018;8607901901123 -51 49999017;\
    2792016193423 -51 49999015;9677902886795 -51 49999013;9607421725879 -51 49998991;-67215121\
    21849 -51 49998989;-22590241230779 -51 49998988;-1712577887057 -50 49998987;1731106840777 \
    -49 49998986;-15988355288169 -51 49998985;12495005031703 -51 49998983;-2851942595233 -49 4\
    9998981;3755615509557 -49 49998980;429574428497 -47 49998959;-677436105317 -51 49998957;-9\
    261073922723 -51 49998956;-54683350060151 -51 49998955;-84650511961 -46 49998954;133945074\
    15541 -51 49998953;3375100256481 -50 49998951;-5180148175149 -49 49998949;-17332613628739 \
    -51 49998948;3517780010825 -50 49998947;2858179465633 -51 49998895;5019768104751 -49 49998\
    893;635741057085 -47 49998892;-11894488301899 -51 49998891;-8102837011395 -51 49998890;781\
    0771120275 -51 49998889;838799762047 -50 49998887;-27070948059239 -51 49998885;-1592489050\
    6751 -51 49998884;6957822785337 -51 49998883;-4966630960517 -50 49998881;-12336922045843 -\
    51 49998863;1906207920735 -47 49998861;-3503563063245 -51 49998860;3397877364133 -50 49998\
    859;4042637072303 -51 49998858;8531205766677 -51 49998857;-4041654917891 -50 49998855;-179\
    11864466765 -51 49998853;-26947527842839 -50 49998852;15910740244265 -51 49998851;-5955785\
    01099 -49 49998849;-8708819727613 -51 49998848;24056713116845 -51 49998319;-1108949095759\
    1 -50 49998255;-13441110323131 -51 49998253;6996636299415 -49 49998223;-2225664344685 -48 \
    49998221;27971814038497 -51 49998220;-1712678381951 -47 49998191;-3905822316615 -51 499981\
    89;-11935034077823 -50 49998188;19023365221677 -51 49998187;4748845123365 -49 49998127;-29\
    42415380035 -50 49998125;-1232562542751 -49 49998124;2395349654851 -48 49998123;1985144829\
    5957 -51 49998063;1063464278905 -47 49998061;-3832356756431 -51 49998060;-1554638047373 -5\
    1 49998059;17902849666637 -51 49997999;-2202984927827 -51 49997997;-3971912320053 -51 4999\
    7996;902621337391 -50 49997995;-2409424088431 -49 49997993;15232273350021 -50 49997991;574\
    3487856783 -51 49997967;5172940703017 -51 49997965;-3244966683017 -50 49997964;-8548047571\
    205 -50 49997963;7485874854025 -51 49997961;-853005968419 -51 49997959;-5720630048835 -51 \
    49997957;-2164827094067 -51 49997956;3245061313447 -49 49997935;2285879265723 -50 49997933\
    \x3b16818230936979 -50 49997932;-19593182777437 -51 49997931;-2932197225669 -51 49997929;-\
    11223066221907 -51 49997927;-4345705755643 -51 49997925;-1499995019377 -49 49997924;213076\
    13315561 -51 49997923;8829029343387 -51 49997871;3585467012099 -51 49997869;727305550933 -\
    47 49997868;41713002849 -48 49997867;-5395726030725 -50 49997865;-10143646455153 -51 49997\
    863;2647885386993 -50 49997861;-10010610941 -43 49997860;-2726377651627 -51 49997859;-6535\
    543753943 -50 49997857;2538642890499 -49 49995247;-6095312990781 -50 49995183;-19964246645\
    51 -50 49995181;-21971286072791 -51 49995151;-3076665556977 -51 49995149;-9538513098903 -5\
    1 49995148;-2161043300307 -51 49995119;-10429205894575 -51 49995117;13640487302465 -51 499\
    95116;-6748718104121 -50 49995115;958631533719 -48 49995085;1330265090449 -50 49995084;449\
    791250657 -50 49995083;-4516561218203 -50 49995082;-11182583828567 -51 49995055;6567020172\
    491 -51 49995053;1076551796365 -47 49995052;1026181486453 -50 49995051;198709974021 -51 49\
    995050;3739688767543 -51 49995049;-5857335616855 -50 49994991;-3677752904525 -49 49994989;\
    -254724149827 -48 49994988;-522118839737 -51 49994987;194990648317 -51 49994986;6492759012\
    425 -51 49994985;-535578008355 -50 49994983;34641800661027 -51 49994927;-8665239832331 -5\
    1 49994925;173371502175 -50 49994924;212313986417 -51 49994923;15101873548841 -50 49994922\
    \x3b6433386352293 -50 49994921;-8511306590227 -51 49994919;-4271863246433 -49 49994917;-25\
    28527202277 -50 49994895;1380124197863 -46 49994893;-290181597365 -51 49994892;-4154763414\
    349 -50 49994891;3525890011193 -51 49994890;-4419662711097 -51 49994889;-2514233263195 -5\
    1 49994887;-3332894576113 -50 49994885;5393670979547 -50 49994884;5446330823237 -50 499948\
    31;-290906361651 -50 49994829;1517818917279 -49 49994828;-3929276031187 -49 49994827;24349\
    32773229 -51 49994826;-21389217314897 -51 49994825;4616069888771 -49 49994823;-33310799511\
    513 -51 49994821;-14849973385845 -51 49994820;-5120891708539 -49 49994818;30199215070605 -\
    51 49994799;24614347645 -47 49994797;-3626654277563 -49 49994796;384232671799 -46 49994795\
    \x3b-1866987581281 -51 49994794;8249768127493 -51 49994793;-18239608306867 -51 49994791;77\
    1433515027 -49 49994789;-4418278875023 -51 49994788;-1988391710237 -50 49994786;1009518230\
    0405 -51 49994785;-2683382668719 -50 49994767;4378876289739 -51 49994765;-10914445364155 -\
    51 49994764;-1586695267 -38 49994763;-1567650594555 -51 49994762;5793446652795 -51 4999476\
    1;-4420689178929 -49 49994759;-13707637978657 -50 49994757;-16919700827155 -50 49994756;-4\
    375724617287 -49 49994754;4131332224781 -50 49994753;-104603494337 -50 49994752;-562903624\
    8927 -51 49994223;-615046062891 -48 49994159;18675558549035 -51 49994157;-20621019704875 -\
    51 49994127;1361550306789 -47 49994125;5672579142945 -51 49994124;-1268668142161 -51 49994\
    095;-5682333268515 -51 49994093;-537754072731 -50 49994092;53729780013 -43 49994091;-14164\
    078265485 -51 49994031;8010782496823 -51 49994029;6830203255867 -50 49994028;665808194653\
    3 -51 49994027;4601528686005 -49 49993967;1101908710831 -48 49993965;-3773496234049 -51 49\
    993964;10841164754279 -51 49993963;-13009095364317 -51 49993903;3433903051247 -51 49993901\
    \x3b13377245664379 -51 49993900;2529511509513 -51 49993899;8917421913083 -51 49993897;-191\
    9868916185 -51 49993895;-330019609855 -48 49993871;788697625861 -48 49993869;756763956064\
    7 -50 49993868;-4557661407583 -51 49993867;-6233009187059 -50 49993865;-2113737129415 -48 \
    49993863;6353038093799 -49 49993861;25382710055 -44 49993860;-783003745829 -47 49993807;-3\
    6245355136333 -51 49993805;6992663206809 -50 49993804;2370682449775 -48 49993803;111448916\
    33455 -51 49993801;-14807264387897 -51 49993799;-7380333672441 -50 49993797;7993635427533 \
    -50 49993796;2417159832271 -51 49993794;-451357381689 -51 49993775;3394129711981 -49 49993\
    773;18411127587643 -51 49993772;-11962725620929 -51 49993771;9502278232883 -50 49993769;14\
    28738603157 -51 49993767;6071637694373 -51 49993765;9594511776463 -51 49993764;30807365776\
    3 -46 49993762;1070087604049 -51 49993761;25216750684389 -51 49937839;-4594924920991 -51 4\
    9937775;764546845183 -48 49937773;-255870239555 -47 49937772;-5309301898615 -51 49937771;3\
    546777811665 -49 49937743;-216385157253 -48 49937741;-7552050029445 -51 49937739;116138671\
    79507 -51 49937738;6984506038653 -49 49937711;2792972426033 -49 49937707;-18881179440049 -\
    51 49937706;-341275242957 -50 49937615;-18645044099127 -50 49937613;18476454012743 -51 499\
    37611;4037343798049 -50 49937610;-3535980157483 -50 49937609;-1857183994345 -47 49937606;-\
    9098097489047 -51 49937583;4152456716399 -49 49937581;-4120846253297 -50 49937579;10681711\
    504659 -51 49937578;1959221091293 -48 49937577;28176274739949 -51 49937574;-1094346568540\
    1 -50 49937573;-14231577742657 -50 49937551;-26598738513731 -51 49937547;5590619831253 -5\
    1 49937546;-10958218148815 -51 49937542;-15464053980411 -51 49937541;174993448335 -51 4993\
    7487;26159304567343 -51 49937485;4391809784419 -50 49937484;-14856112737161 -51 49937483;-\
    15555035339213 -51 49937482;6551230653959 -51 49937481;14386432153945 -50 49937478;-630555\
    1542099 -51 49937477;-1742788363527 -49 49937476;1301144479699 -50 49937475;2736509881337 \
    -50 49937474;-18690472370067 -51 49937455;19914763197601 -51 49937453;2264397081521 -51 49\
    937451;-4291229877333 -51 49937450;2662026275999 -51 49937449;14234630966305 -51 49937446;\
    -4532351145601 -51 49937445;-999064465559 -49 49937444;-13620405295483 -51 49937442;100369\
    10128409 -51 49937441;-1068685966555 -48 49937423;-7372406214567 -51 49937421;83389400623 \
    -45 49937419;398515370039 -51 49937418;-8396416638409 -50 49937417;-2203416677637 -49 4993\
    7414;-3036648148209 -49 49937413;9365774641765 -51 49937412;-4770755257295 -49 49937410;96\
    40756594759 -51 49937409;10510019211531 -50 49937408;-8785105548643 -51 49936815;-27722407\
    89325 -51 49936813;1985786078079 -48 49936751;-19365560434313 -51 49936749;-4560683398523 \
    -51 49936748;-3078553724383 -50 49936747;-2077644325079 -51 49936719;5469318911061 -51 499\
    36717;-4722284919951 -51 49936715;2691849763755 -51 49936687;-837319644089 -47 49936685;-1\
    5572909401095 -51 49936683;-1106585334673 -50 49936682;80757398621 -47 49936681;4067994528\
    21 -50 49936591;1448165686871 -49 49936589;-8460287008175 -50 49936587;-820382134825 -49 4\
    9936586;2492361282741 -51 49936585;936575752009 -51 49936582;-9671125827469 -51 49936559;8\
    785680652945 -50 49936557;-11791339813843 -51 49936555;2581823144255 -51 49936553;73627799\
    72345 -51 49936550;-1604324359479 -49 49936527;-829480816329 -48 49936525;32245843691333 -\
    51 49936523;-10461313616125 -51 49936522;2323481082807 -48 49936521;81463348345 -47 499365\
    18;-10270131723601 -51 49936517;-11134456222319 -50 49936516;530590650909 -49 49936463;166\
    59659682475 -51 49936461;399495283075 -47 49936460;29075635537713 -51 49936459;24399041271\
    213 -51 49936458;-20655020601979 -51 49936457;3230310060591 -51 49936454;1833409864513 -5\
    1 49936453;3547202770403 -48 49936452;-18833014075 -44 49936451;1100618975223 -50 49936450\
    \x3b-1324473187531 -49 49936431;-9984565616591 -51 49936429;4536035766987 -51 49936427;-40\
    0975753727 -51 49936426;15632126919847 -51 49936425;1696202778849 -51 49936422;-2351884223\
    9 -43 49936421;11427476387247 -50 49936420;4418509917007 -49 49936418;7256753653519 -50 49\
    936417;1804995606989 -48 49935789;-315475895355 -49 49935725;28381704493331 -52 49935724;7\
    94374583581 -49 49935693;897974489837 -51 49935691;32708504840573 -52 49935690;-2424706525\
    397 -51 49935661;5296085961939 -50 49935659;-448381910309 -46 49935658;41832867289111 -52 \
    49935657;2922840298419 -50 49935565;-388546770207 -51 49935563;2753205097119 -51 49935562;\
    -4036252572553 -50 49935561;2981975059819 -49 49935558;-3387614351735 -51 49935533;-407750\
    7387333 -50 49935531;-1556183180243 -50 49935530;-1041771203421 -50 49935529;-104894647788\
    95 -51 49935526;14780000517207 -51 49935525;-1726178137523 -48 49935501;305650535041 -46 4\
    9935499;-6727945654859 -51 49935498;16385769325509 -51 49935497;-2244133532071 -51 4993549\
    4;-4826990332451 -50 49935493;43558475396313 -52 49935492;-9687609086067 -51 49935437;2374\
    445126735 -51 49935436;-3965480410251 -50 49935434;-13907956191 -43 49935433;126719698118\
    9 -51 49935430;8595663850529 -51 49935429;-12850995102625 -51 49935428;8272944047209 -50 4\
    9935427;3561618903711 -51 49935373;419312265697 -50 49935371;4657427437297 -50 49935370;-1\
    4736284183587 -51 49935369;201566462959 -51 49935366;-538167842751 -50 49935365;-936023730\
    8233 -51 49935364;278730235911 -48 49935362;31962530180151 -52 49935360;-13626886485301 -5\
    1 49929711;2032580937469 -50 49929647;3246353199459 -50 49929645;1835406697599 -47 4992961\
    5;1278698900687 -48 49929613;-4833867561909 -50 49929612;-44818166376831 -51 49929583;5610\
    495072145 -51 49929581;-816403899921 -48 49929580;12600322805633 -51 49929579;331920653586\
    5 -50 49929551;3628709666571 -50 49929549;-16602939303737 -51 49929548;324130297953 -50 49\
    929547;-2492632270819 -48 49929546;30169502035 -43 49929519;2363075904109 -50 49929517;-10\
    83312871945 -48 49929516;10369169094675 -51 49929515;-9072784717641 -51 49929514;-20817811\
    122347 -51 49929423;1746767324453 -49 49929421;4989468482409 -50 49929420;5466425032881 -5\
    0 49929419;7589775089845 -51 49929418;-235713980849 -49 49929417;-8317743636609 -51 499294\
    14;2674298622733 -49 49929391;-43980154964465 -51 49929389;557567537813 -47 49929388;25184\
    204360623 -51 49929387;3374263343 -48 49929386;6071527271211 -49 49929385;-79921291607 -4\
    5 49929382;6244594167249 -51 49929381;3260751886051 -49 49929359;263891834083 -48 49929357\
    \x3b-11161201605551 -50 49929356;-6386868267999 -51 49929355;-7960591072307 -51 49929354;-\
    798983852409 -50 49929353;4619124032673 -51 49929350;-1561978720101 -49 49929349;896863841\
    31 -46 49929348;3800731634243 -51 49929295;-10814075574719 -50 49929293;7970012421545 -51 \
    49929292;-56126654378943 -51 49929291;-11983584413229 -50 49929290;19223836302703 -51 4992\
    9289;-5820840187555 -50 49929286;8899079837163 -51 49929285"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 1371).take 302) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.rows).drop
        347).take 302 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 347 302
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 5866).take 378) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows).drop
        234).take 378 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 234 378 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 680
    (certificateNumeral% "119142589383686083300841205813781097539538596924836001626581555699390\
    3014199990420938298596498065152021712009044596217729278334992673904177671126450894303818\
    5424446447552927649054889627137193660032585319165181613976207647257203815870739438701462\
    7919833175014389538895707587927126613047578517183877855202945672")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 1371).take 302)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 5866).take 378)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9551659753121 -51 49929284;142349173\
    5687 -49 49929282;43030598501797 -51 49929263;13827159973681 -51 49929261;5121958851085 -5\
    1 49929260;36945138371841 -51 49929259;1361845455945 -50 49929258;-40997161756831 -51 4992\
    9257;-33844825377357 -51 49929254;-29098158412359 -51 49929253;-8023107002013 -50 49929252\
    \x3b-5244833439081 -51 49929250;923460589991 -48 49929249;5322929294187 -51 49929231;-6393\
    063066847 -51 49929229;-2996316308127 -51 49929228;34250691576519 -51 49929227;17608240795\
    901 -50 49929226;-7779771610637 -50 49929225;-26400485580241 -51 49929222;18691065653963 -\
    51 49929221;8537858816831 -51 49929220;-951588213187 -51 49929218;12739515260287 -51 49929\
    217;3164393855011 -49 49929216;438657777189 -47 49928687;-6250414552425 -49 49928623;-1072\
    763377699 -51 49928621;4323945702283 -48 49928591;-43940437340521 -51 49928589;86035524215\
    1 -48 49928588;-2888750768265 -49 49928559;4959672015193 -51 49928557;-16473234046297 -51 \
    49928556;-3989202954883 -50 49928555;15464085974535 -51 49928527;-2451417529421 -51 499285\
    25;-491087310355 -51 49928524;-7954614919247 -50 49928523;-24639114542769 -51 49928495;-19\
    113248248751 -51 49928493;2696304293605 -49 49928492;1879032929617 -49 49928491;-411557503\
    7017 -51 49928490;-4311501314237 -50 49928489;-17777481269937 -51 49928399;14646331925059 \
    -51 49928397;813536143199 -51 49928396;-27648382972273 -51 49928395;-10527403753823 -51 49\
    928394;-12479334139351 -51 49928393;-1362703376635 -50 49928390;17118615620613 -50 4992836\
    7;369853164899 -48 49928365;-30602034834995 -51 49928364;-29395903687397 -51 49928363;9889\
    986710861 -50 49928361;3308363921097 -50 49928358;-3140165460235 -51 49928335;-30028758725\
    51 -51 49928333;12098734198157 -50 49928332;11207704228029 -51 49928331;1339565001795 -51 \
    49928330;8461018242695 -51 49928329;4026268874839 -51 49928326;13336242204663 -51 49928325\
    \x3b2792361552631 -51 49928324;6615191383117 -51 49928271;-22440512275905 -51 49928269;120\
    1051518751 -51 49928268;22743315293317 -51 49928267;-4804159002221 -51 49928266;4802059171\
    477 -51 49928265;-1304627120407 -47 49928262;11236160876137 -51 49928261;-1624670446131 -5\
    1 49928260;-32438742747 -51 49928258;-8559820564727 -50 49928239;-2659695091877 -50 499282\
    37;22706619441781 -51 49928236;-65012858370945 -51 49928235;-3242946187753 -49 49928234;42\
    787622612005 -51 49928233;7071859362537 -50 49928230;-2711032340267 -51 49928229;-25785703\
    981229 -51 49928228;4101637597171 -49 49928226;-1970814083541 -49 49928225;4115832875161 -\
    50 49927597;690074600195 -50 49927565;-1590135128775 -50 49927533;5533282501077 -51 499275\
    32;-2659023486957 -50 49927501;-3456690648921 -50 49927500;-17424238939789 -51 49927499;-1\
    637182431147 -51 49927498;-1545474707389 -50 49927469;62129347351 -44 49927468;13959197008\
    951 -51 49927467;-8125549644681 -51 49927466;3045770145189 -49 49927465;3445272006901 -51 \
    49927373;-2360976796801 -51 49927372;-17277805656731 -51 49927371;-668571899711 -46 499273\
    70;-10800904749843 -50 49927369;2267255965521 -51 49927366;-12541847896487 -51 49927341;-2\
    061900132853 -50 49927340;-7079572652123 -51 49927339;1138655750837 -47 49927338;-35870718\
    34169 -49 49927337;2345456391663 -50 49927334;12510026964093 -51 49927333;258670130551 -4\
    7 49927309;-3962552311841 -51 49927308;2596092542219 -50 49927307;-1827639547613 -50 49927\
    306;-3100190349049 -50 49927305;1338870166401 -50 49927302;-1446450214455 -48 49927301;270\
    3096330371 -51 49927300;96880759601 -50 49927245;3508078640271 -50 49927244;4059507147065 \
    -49 49927242;-11919806731151 -51 49927241;5001669107899 -50 49927238;-983166199189 -51 499\
    27237;-9369222886227 -50 49927236;103162972427 -49 49927181;-3260047907929 -50 49927180;40\
    465855687 -47 49927179;-2744594259167 -50 49927178;7687528045357 -49 49927177;-76500299347\
    7 -50 49927174;-6664117321407 -51 49927173;-2924613289469 -50 49927172;-1283811418319 -49 \
    49927170;-9815215838415 -51 49927168;-605311065665 -50 49872303;9582387566475 -50 49872301\
    \x3b2218895109521 -51 49872239;157046206861 -46 49872237;16948116196339 -51 49872236;38542\
    18254511 -51 49872235;4255931323501 -51 49872207;-14729719326301 -51 49872205;322371390073\
    7 -51 49872203;11403507320891 -51 49872202;-1548484894915 -51 49872175;11087905854131 -51 \
    49872173;6949193737699 -51 49872171;-9011550028817 -50 49872170;6169548056225 -50 49872169\
    \x3b-6031727225223 -51 49872047;1901095023511 -50 49872045;-9361591896513 -51 49872043;-31\
    70655979619 -51 49872042;23018615938899 -51 49872041;32509100392889 -52 49872037;547369959\
    4905 -51 49872015;-1972581962609 -47 49872013;8808766942867 -50 49872011;3848015001339 -5\
    1 49872010;706714929813 -50 49872009;-8359052051951 -51 49872005;39154669987789 -52 498720\
    04;7159258648467 -50 49871951;-28400230862997 -51 49871949;16748048660541 -50 49871948;179\
    40866623601 -51 49871947;-10672802913121 -51 49871946;20625073539211 -51 49871945;31872495\
    01861 -50 49871941;-691820278581 -48 49871940;50824070403953 -52 49871939;4862286630013 -5\
    1 49871938;10910915944989 -51 49871919;2076332664737 -51 49871917;-5486342580563 -50 49871\
    915;-80221907171 -51 49871914;11339387280325 -51 49871913;-698117250327 -47 49871909;-4595\
    17552615 -45 49871908;2796582180383 -48 49871906;28496722631 -48 49871905;-2919468624649 -\
    51 49871887;-2160033879929 -50 49871885;-9946498592679 -50 49871883;13329514148691 -51 498\
    71882;-684484510603 -50 49871881;2401413622567 -50 49871877;3650651591533 -50 49871876;380\
    5326820813 -50 49871874;1656831696621 -50 49871873;30315459906013 -52 49871872;-4568089923\
    771 -49 49864175;-450411654731 -51 49864111;-10760891991749 -51 49864109;-5250703017083 -5\
    1 49864079;515559129023 -51 49864077;1846596420869 -51 49864076;-10792524225809 -50 498640\
    47;-5752625375449 -49 49864045;-4104039417467 -51 49864044;-1666385483031 -51 49864043;-15\
    2393187009 -50 49864015;-2460453020175 -50 49864013;-1140753791077 -50 49864012;-381701374\
    107 -48 49864011;4984013388673 -51 49864010;-4394005414785 -51 49863983;-771202975411 -50 \
    49863981;-4350343737117 -50 49863980;2535503631261 -48 49863979;398157585371 -45 49863978;\
    -24067866959259 -51 49863977;-4164270381689 -50 49863855;3057898886155 -50 49863853;-46832\
    07137997 -51 49863852;-489169445835 -51 49863851;25031097943097 -51 49863850;1313990573267\
    9 -51 49863849;-226682749249 -49 49863845;-3758422295895 -51 49863823;8861385161765 -51 49\
    863821;-2143684346905 -51 49863820;-7215311871593 -50 49863819;8097103532795 -51 49863818;\
    -3140523974505 -51 49863817;35251553277 -51 49863813;-21882717875805 -51 49863812;-5300047\
    440181 -51 49863759;341798780379 -49 49863757;1019991855553 -51 49863756;13379980172513 -5\
    1 49863755;-6370328345679 -50 49863754;-1421312923803 -50 49863753;12372347973263 -50 4986\
    3749;11117988640307 -49 49863748;-3675351241623 -51 49863746;5892203523043 -50 49863727;16\
    86261357721 -48 49863725;18537245452623 -51 49863724;7590297922851 -50 49863723;-331349210\
    7065 -49 49863722;4050558982145 -50 49863721;-4767989983037 -50 49863717;-1876985165925 -5\
    1 49863716;1857822483629 -50 49863714;9387518319015 -50 49863713;19953513278945 -51 498636\
    95;2917779839065 -49 49863693;-6986162144107 -51 49863692;-4510979985259 -51 49863691;-134\
    9547201585 -51 49863690;-6721850856831 -50 49863689;7835031390051 -50 49863685;-2633554119\
    3869 -51 49863684;464044020565 -51 49863682;-7841070330015 -51 49863681;-3340232311207 -5\
    0 49863680;18528655013919 -51 49863151;25191373907871 -51 49863087;1432101843441 -51 49863\
    085;-23051674856365 -51 49863055;-159918444525 -50 49863053;4468930442113 -49 49863052;198\
    7871002689 -50 49863023;-11798614226633 -50 49863021;-20167487730541 -51 49863020;-1069494\
    5793875 -51 49863019;-573794500621 -47 49862959;-171337057379 -45 49862957;6569316982737 -\
    50 49862956;-522265165643 -51 49862955;-12333813232181 -51 49862831;-15746719660221 -50 49\
    862829;-1921716958883 -49 49862828;949191994679 -50 49862827;223248391959 -48 49862825;-16\
    139690586813 -50 49862799;16897401379247 -51 49862797;-6810048165109 -51 49862796;-3395832\
    08679 -48 49862795;550269726325 -51 49862793;9174197606453 -51 49862789;4652993136691 -50 \
    49862788;-4750025634013 -51 49862735;3921374332837 -51 49862733;-5253197737697 -48 4986273\
    2;1140010148735 -51 49862731;-121858439909 -48 49862729;1398935233261 -48 49862725;-227142\
    77659039 -51 49862724;14635943334695 -51 49862722;-1364856900445 -49 49862703;267954096819\
    1 -51 49862701;-4915275364679 -51 49862700;-6998612870277 -51 49862699;4537278278725 -50 4\
    9862697;39339411711207 -51 49862693;-2855093307661 -49 49862692;3600287644863 -48 49862690\
    \x3b-2300162400895 -51 49862689;26192452735729 -52 49860013;1109717236489 -50 49859949;174\
    38225334221 -52 49859948;-1467466119441 -48 49859917;-18308801053269 -51 49859915;10396619\
    096553 -50 49859914;-954767733617 -49 49859885;-445390295969 -51 49859883;742659230625 -5\
    1 49859882;56614628738941 -52 49859881;7068983643557 -51 49859757;-1615912382537 -51 49859\
    755;-3971502797735 -51 49859754;-32865466418951 -51 49859753;74222146667609 -52 49859749;-\
    4558212026949 -51 49859725;-3791264263805 -50 49859723;1064646285255 -49 49859722;11284103\
    807063 -51 49859721;-11865084461735 -50 49859717;53933627413669 -52 49859716;884188515437\
    9 -51 49859629;277250422223 -51 49859627;512456917735 -51 49859626;-6706713705691 -51 4985\
    9625;23180029641363 -51 49859621;-17450415783421 -51 49859620;12437457824515 -50 49859617;\
    -3931100007459 -50 49859597;1573120458099 -50 49859595;-2013680781451 -51 49859594;-142682\
    9302317 -49 49859593;9879178351933 -51 49859589;369411052339 -49 49859588;-5893235619313 -\
    50 49859585;27218195230967 -52 49859584;3562127028939 -49 49806669;25314621005781 -50 4980\
    6666;3338717178397 -50 49806573;-256358236437 -49 49806572;-12359053840465 -51 49806570;55\
    37333196871 -48 49806568;-2270659746027 -50 49806538;1390573244719 -49 49806535;4751941109\
    8925 -52 49806534;685822581633 -50 49806477;-4185342040461 -49 49806475;165802233083 -50 4\
    9806474;5890201382751 -51 49806471;5627024812785 -51 49806470;-6703731697597 -51 49806469;\
    56763609409651 -52 49806468;-3059519477743 -48 49806410;-5634000538811 -50 49806408;-66087\
    28192051 -51 49806406;2704469394669 -49 49806404;9238168664299 -50 49806403;-39445193549 -\
    46 49806349;5559720095349 -51 49806347;-574797822477 -48 49806346;-3385816830641 -51 49806\
    343;-231366316651 -50 49806342;3090446714187 -49 49806341;-177586504203 -50 49806340;70528\
    8769463 -49 49806338;1236935307465 -48 49806337;59819778639319 -52 49806336;382453379707 -\
    50 49804719;-274978583889 -47 49804655;2372162848195 -50 49804653;5643892279595 -51 498046\
    52;-651246191303 -51 49804651;409927505757 -50 49804623;1166408745853 -48 49804621;1994083\
    918275 -51 49804619;432197724633 -51 49804618;-904562142365 -51 49804527;-15098410533301 -\
    51 49804525;23742795369985 -51 49804524;2680357917749 -50 49804523;23145968965307 -50 4980\
    4522;-17347565264157 -51 49804520;-8397149394671 -50 49804519;-1613883561055 -50 49804495;\
    2748873182165 -50 49804493;-23549385310767 -51 49804491;-4371702219785 -50 49804490;153687\
    66745001 -51 49804487;-18281053491925 -51 49804486;-654054822505 -51 49804463;-19329647074\
    47 -50 49804461;11544896543201 -51 49804459;3431729458745 -51 49804458;5325445886123 -50 4\
    9804455;3517994614215 -49 49804454;-679315927985 -48 49804453;413395424345 -50 49804431;-1\
    8097746831 -48 49804427;-163674811391 -50 49804426;-1737650619123 -48 49804423;-1633883335\
    37 -49 49804422;-2114396498147 -49 49804421;30022956281 -47 49804367;-355817646975 -51 498\
    04365;-4054141520339 -50 49804364;3625024625135 -51 49804363;-66807403209 -50 49804362;-97\
    8251201761 -49 49804360;-15527424217491 -51 49804359;8411821888031 -51 49804358;1526602133\
    5873 -51 49804357;-4802590817893 -50 49804356;4099063438211 -51 49804355;3004537853533 -5\
    1 49804354;5541740445381 -51 49804303;-345715773251 -50 49804301;8148606428549 -51 4980429\
    9;-2871115006963 -48 49804298;1008546559991 -47 49804295;2856866334427 -49 49804294;-27767\
    25349349 -50 49804293;10255250663061 -51 49804292;-9601195822921 -50 49804290;794734831999\
    1 -51 49804288;-8219999409359 -51 49798639;858646987679 -51 49798479;8811709530129 -50 497\
    98477;5836363506001 -49 49798474;25011707430257 -51 49798415;-8991260781757 -50 49798413;1\
    2182585358477 -50 49798412;233329873805 -49 49798410;-164965268349 -49 49798408;8679543977\
    9 -50 49798383;-22783615302421 -51 49798381;-13715508218975 -50 49798380;-2380383548011 -5\
    1 49798379;6616238673017 -51 49798378;14501798472179 -51 49798376;627071874263 -48 4979837\
    5;43259757148741 -51 49798351;8282280103599 -50 49798346;-14153374009369 -50 49798344;-184\
    24408945663 -51 49798343;-6001201182085 -51 49798342;2493782675089 -51 49798287;3485613409\
    4087 -51 49798285;6600635296307 -50 49798284;7771300338333 -51 49798283;-39021072935553 -5\
    1 49798282;-7675975102829 -50 49798280;-40067231693181 -51 49798279;-12210040933211 -49 49\
    798278;-4321122655775 -50 49798277;979102091559 -47 49798276;20499435268869 -51 49798223;-\
    6782222820753 -50 49798218;-7028014427199 -51 49798216;8670358002913 -51 49798215;-2495825\
    641003 -48 49798214;-10614071227525 -51 49798212;5875899051453 -50 49798210;1045614479469\
    7 -50 49798159;31127248217743 -51 49798157;-1476292324111 -46 49798156;-22239310637613 -5\
    1 49798155;-7373443609399 -50 49798154;17448677577507 -50 49798152;-86013688261641 -51 497\
    98151;8765747263145 -50 49798150;2611350970613 -47 49798149;860895635669 -51 49798148;-750\
    2871012981 -50 49798146;-4159590241303 -49 49798145;5909482023031 -51 49798144;-3954602497\
    145 -49 49796591;12810133742987 -51 49796527;8097148700803 -50 49796495;6784473288883 -50 \
    49796493;-12034798509605 -51 49796463;-3036431576197 -50 49796461;1598894129233 -51 497964\
    60;-9846235576967 -51 49796459;15243794896845 -50 49796431;5027113730607 -50 49796429;2619\
    882234405 -48 49796428;-5593164549689 -50 49796427;-2516429595657 -49 49796426;-7794086590\
    61 -49 49796367;-10104631184455 -51 49796365;-2866210217477 -50 49796364;-2064683020331 -4\
    9 49796363;-2948272946275 -49 49796362;-2337603345781 -51 49796360;-6565291074419 -51 4979\
    6335;5125728410127 -51 49796333;10922498987155 -50 49796332;17780281138715 -51 49796331;22\
    566894971667 -50 49796330;-2294604629679 -51 49796328;8403223031669 -51 49796327;-37576451\
    50723 -51 49796303;-1436899825301 -51 49796301;-3262208722055 -50 49796300;1792913430931 -\
    50 49796299;4662824858465 -50 49796298;-10934838141933 -51 49796296"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 1673).take 235) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.rows).drop
        137).take 235 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 137 235
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 6244).take 451) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows).drop
        100).take 451 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 100 451
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 686
    (certificateNumeral% "116159521537265221441904122525613892768421496829882136554964654120932\
    0179412228974482667725260114996221374795301472582646751346933429900011734983092198618292\
    5965208068382661947581417347276572608070682548007270105247212307910281092029614251918247\
    9454121075439671523893853610232562215259279650172577183844440746")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 1673).take 235)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 6244).take 451)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-12462608169221 -51 49796295;63080288\
    67955 -51 49796294;-16091212386055 -51 49796271;4656200236863 -51 49796269;249432993005 -4\
    5 49796268;-11649328517989 -51 49796267;1813882827167 -48 49796266;17406762053065 -50 4979\
    6264;-5741030159425 -50 49796263;-8172636300263 -50 49796262;-6237571635969 -51 49796261;-\
    3517082668479 -51 49796239;3388430830435 -51 49796236;74173319967 -48 49796235;-5720145556\
    757 -50 49796234;-4776359773431 -50 49796232;-33424785559329 -51 49796231;159435615669 -4\
    6 49796230;-17627666892231 -51 49796229;3142258424339 -50 49796175;-1482167023549 -51 4979\
    6173;7556650613487 -51 49796172;35559141655287 -51 49796171;-674489336645 -48 49796170;-20\
    525950565127 -51 49796168;-1281666165245 -48 49796167;-33460554267 -47 49796166;-105381910\
    47037 -51 49796165;398250590161 -47 49796164;2198757588745 -51 49796162;21341832806461 -5\
    1 49796111;-557502657217 -49 49796109;-20576258931589 -51 49796108;1313769415675 -49 49796\
    107;-857430582149 -47 49796106;4607815929317 -51 49796104;37245282575023 -51 49796103;-187\
    1218901819 -51 49796102;-2153506218203 -50 49796101;-2056768317315 -49 49796100;-940310733\
    8393 -50 49796098;-1948789990041 -51 49796096;4813011404311 -50 49794383;3316123170555 -5\
    1 49794381;70003798583441 -52 49794378;2496427853937 -51 49794287;-1817844727165 -50 49794\
    285;-1803429489579 -51 49794284;2876439690907 -50 49794283;13997636692841 -49 49794282;611\
    13379556849 -51 49794280;26462583840535 -51 49794279;-78897168741 -49 49794255;-1870321032\
    0335 -51 49794250;-6653066708401 -50 49794247;-7295664240711 -51 49794246;-38941611360725 \
    -51 49794191;11777307594653 -50 49794189;24305782196405 -51 49794187;-30053406558087 -51 4\
    9794186;-5305733295015 -48 49794183;-55579654693455 -51 49794182;-15123886369163 -51 49794\
    181;48188385679155 -51 49794180;-10089615476297 -50 49794063;-13941737083755 -51 49794061;\
    35229279741 -43 49794059;10033415253255 -51 49794058;2802761246023 -49 49794055;1455193942\
    563 -49 49794054;17049225096379 -50 49794053;19087538463897 -50 49794052;-200409612609 -4\
    9 49794049;3584491408205 -47 49794048;-11887314659935 -51 49741135;5954978646391 -50 49741\
    133;-10750409486227 -51 49741130;1378750181653 -48 49741039;16904438389209 -50 49741037;36\
    59847899039 -50 49741036;-1339799969841 -51 49741035;-14178396330005 -51 49741034;-1696528\
    363093 -48 49741032;-4004677505645 -49 49741031;3993605184133 -50 49740943;8999981949769 -\
    51 49740941;933960958051 -48 49740939;9757298181753 -51 49740938;-10755863085533 -51 49740\
    935;-12031919915061 -51 49740933;-8337553479143 -50 49740932;-3222970839123 -51 49740879;-\
    12626791869211 -51 49740874;5154244637009 -51 49740872;3518193728995 -51 49740871;23534705\
    495969 -51 49740868;1364401784701 -51 49740867;-5091136162013 -51 49740866;-9368113610215 \
    -51 49740815;-1682709188687 -50 49740813;24207495809847 -51 49740811;-25550428564709 -51 4\
    9740810;42948644288375 -51 49740807;-7608316081977 -50 49740805;1675488559759 -50 49740804\
    \x3b10877566351945 -51 49740802;1866399065147 -50 49740801;-12006081825967 -51 49740800;-6\
    37904740703 -48 49733103;-30944846153325 -51 49732943;1187182233521 -49 49732941;-10720973\
    668459 -51 49732938;-13526831920775 -50 49732879;1693218748439 -49 49732877;1715061205619 \
    -50 49732876;-9222692559937 -51 49732874;1078654185721 -49 49732872;-591949783173 -51 4973\
    2847;-24032137477 -45 49732845;2244605142055 -50 49732844;-609245432611 -48 49732843;-5684\
    248257837 -50 49732842;-7525474505665 -50 49732840;-2847820039009 -50 49732839;-3335621352\
    665 -50 49732751;23290784301879 -51 49732749;-17505778444537 -51 49732748;19270992473149 -\
    51 49732747;3414489846065 -51 49732746;-14991832886831 -51 49732744;15169127226243 -50 497\
    32743;10165672032821 -51 49732741;-9755631830489 -50 49732740;-4208019329057 -51 49732687;\
    1912450501657 -49 49732682;-16443462998961 -51 49732680;8125275356739 -50 49732679;4700022\
    8035945 -51 49732676;9827526366979 -51 49732674;29995764223693 -51 49732623;-867092917171\
    9 -51 49732621;229064308833 -48 49732620;6902075610999 -50 49732619;13373038893 -46 497326\
    18;4296415386383 -51 49732616;-7976615276945 -51 49732615;34523553726599 -51 49732613;-225\
    4657004375 -49 49732612;20423662232563 -51 49732610;-575057123895 -50 49732609;31698009783\
    55 -51 49732608;4506601528193 -51 49731055;2223184256259 -51 49730959;2598643032777 -50 49\
    730927;3448153362287 -50 49730895;798010707419 -51 49730892;8792591302101 -51 49730891;516\
    3771073103 -51 49730890;2375349530003 -50 49730831;-2849866991211 -51 49730828;-5756735439\
    509 -51 49730827;1652280297871 -47 49730826;7413801813261 -51 49730824;-25878116567003 -5\
    1 49730799;-2050872465483 -51 49730796;-107869374341 -49 49730795;13550949685975 -51 49730\
    794;4142908933233 -50 49730792;-4806837952845 -50 49730791;6545537058555 -51 49730735;-294\
    2784186307 -48 49730732;-4138746147013 -51 49730731;-10411111087093 -50 49730730;-11787109\
    887187 -50 49730728;-3934454420557 -49 49730727;931648829489 -50 49730725;614846074519 -4\
    9 49730703;2789147664461 -50 49730700;2036870657673 -49 49730699;-392221518901 -46 4973069\
    8;4796589819005 -51 49730696;7192256811215 -50 49730695;2125045727717 -51 49730693;3485722\
    304141 -51 49730639;19593531352715 -51 49730636;5287781934547 -51 49730635;1804865665757 -\
    50 49730634;-3133083626449 -50 49730632;95558865303 -45 49730631;4476385326107 -50 4973062\
    9;-5840812000757 -50 49730628;-8765544232675 -51 49730626;8466565310605 -51 49730575;29651\
    69558297 -50 49730572;2564222058039 -50 49730571;3700512944995 -49 49730570;5856858563605 \
    -51 49730568;-8906204337769 -50 49730567;2789127307923 -50 49730565;-5142249844781 -51 497\
    30564;2823615837105 -51 49730562;4861886416607 -50 49730560;-1861765994933 -49 49274351;-1\
    1085390396931 -50 49274159;-3962219127075 -50 49274157;-663771402463 -48 49274153;13489769\
    19235 -49 49274127;15171927915907 -51 49274125;-2251532714561 -50 49274124;-4660033312397 \
    -51 49274121;1750290962045 -48 49274120;12195404192479 -50 49274095;-16805524432335 -50 49\
    274093;-1395269075509 -50 49274092;16814834591657 -51 49274091;-6992712876523 -49 49274089\
    \x3b1666078559213 -51 49274088;-721012818395 -50 49274087;-607868302685 -50 49274063;-5001\
    467915689 -51 49274057;-2837853004835 -50 49274056;5054768516373 -51 49274055;-27255835288\
    3 -47 49274031;-3816555931611 -50 49274025;10166109640239 -51 49274024;564992469781 -50 49\
    274023;82411290395 -46 49274022;-585602506775 -49 49273999;-1119101277543 -50 49273993;-11\
    773184883541 -51 49273992;-1381415913137 -51 49273991;2643735858857 -51 49273990;900251152\
    7515 -51 49273989;8054311018609 -50 49273988;-12513100178887 -51 49273935;11092737748353 -\
    50 49273929;-8949074560459 -50 49273928;-25895037509155 -51 49273927;-3762038406355 -50 49\
    273926;3955748999167 -50 49273925;-20277132348305 -51 49273924;9164021769 -43 49273922;-13\
    004630716721 -51 49273871;2673955030953 -48 49273869;117425423733 -48 49273868;-1852300938\
    2605 -51 49273867;6140528957517 -49 49273865;-6982020615647 -51 49273864;1115652227801 -5\
    1 49273863;5313539130913 -50 49273862;295656183669 -50 49273861;9765818890317 -51 49273860\
    \x3b-1625495803055 -51 49273858;1088312273841 -49 49273857;12004312277529 -51 49273856;-15\
    3336400747 -49 49272303;8146374118503 -51 49272239;7417051011525 -51 49272237;-37574269704\
    49 -49 49272207;154828959775 -49 49272205;-10796370608313 -51 49272204;1643228826435 -51 4\
    9272175;-317353204527 -51 49272173;5039185273837 -51 49272172;6025534173165 -51 49272111;-\
    29566860149659 -51 49272109;14208443462353 -51 49272108;4257926420373 -50 49272107;3504881\
    5106571 -51 49272105;14321134998117 -51 49272079;12414489149047 -51 49272077;-179010391945\
    3 -51 49272076;2337669015315 -50 49272075;-9018650074593 -50 49272073;-163907094447 -45 49\
    272072;-312826739977 -51 49272047;3475663008597 -50 49272045;-84206153825 -51 49272044;-15\
    902313442071 -51 49272043;1007167918109 -50 49272041;23908526136293 -51 49272040;-20193272\
    699657 -51 49272039;9558191739157 -51 49272015;-1230409670963 -51 49272013;1006207768775 -\
    48 49272012;-1665554375247 -50 49272011;20133731017215 -51 49272009;301465499151 -49 49272\
    008;-1625810165531 -48 49272007;-471234547927 -49 49272006;8895285169249 -51 49271983;1372\
    964419139 -49 49271981;3937694979487 -51 49271980;124450586133 -51 49271979;4706640871727 \
    -51 49271977;-906734264685 -48 49271976;-8817190882687 -50 49271975;7812381284745 -51 4927\
    1974;-8830723210361 -50 49271951;-2811646497439 -48 49271949;-3727987846077 -51 49271948;9\
    242461092389 -51 49271947;-3916919439211 -48 49271945;2947820383033 -48 49271944;-34918320\
    09211 -51 49271943;-17363921632269 -51 49271942;-5228089711931 -51 49271941;2312673650649 \
    -48 49271940;-2806711740823 -49 49271887;4647763053427 -51 49271885;-26551665658063 -51 49\
    271884;-1156092646521 -51 49271883;5183556594071 -51 49271881;3554622063775 -50 49271880;1\
    499486480089 -47 49271879;-1845220179425 -51 49271878;-11252873694775 -51 49271877;9133925\
    027669 -50 49271876;-4683348256851 -50 49271874;-38508530686391 -51 49271823;6356881995 -5\
    0 49271821;713400576071 -47 49271820;1445318898697 -50 49271819;-56536615678189 -51 492718\
    17;-2032019180155 -49 49271816;7207395974915 -50 49271815;-7616561557925 -50 49271814;2101\
    565529641 -50 49271813;7276174455125 -51 49271812;-8724981933653 -50 49271810;135520399006\
    31 -51 49271808;8857998817099 -51 49268143;-678574944443 -48 49268141;4232228659447 -51 49\
    268079;-4955551072827 -51 49268077;11336904692177 -51 49268076;110903264785 -49 49268075;-\
    808728166545 -50 49268015;6425373696367 -49 49268013;9184069479153 -50 49268011;-333096783\
    4037 -49 49268009;2339271728671 -51 49267951;-1103787066727 -50 49267949;-14808373717635 -\
    51 49267948;7938730479253 -50 49267947;16736362085599 -51 49267945;4740701237591 -51 49267\
    944;-14015741327975 -51 49267943;295583391119 -51 49267919;-390953914825 -50 49267917;2223\
    8883417039 -51 49267915;1303271232801 -49 49267913;-10322280449101 -50 49267911;-824970875\
    7461 -51 49267910;-8038518736685 -51 49267887;18689367743 -51 49267885;-5647360184467 -51 \
    49267883;8470425161611 -51 49267881;-2237376102407 -48 49267879;-2690695353221 -49 4926787\
    8;2595747948311 -50 49267855;-6138409959327 -51 49267853;-3121179291851 -49 49267851;86694\
    72569505 -51 49267849;-248390467081 -51 49267847;-5299019494997 -51 49267846;-347306899495\
    1 -51 49267845;7573377217627 -51 49267844;-378933259123 -46 49267727;-10365963037981 -51 4\
    9267725;-10824177147253 -50 49267723;4817152565205 -50 49267721;-3571938789171 -50 4926771\
    9;-11455143852879 -51 49267718;1589143243243 -50 49267717;10047480754361 -50 49267716;2043\
    627049843 -50 49267712;2022539859279 -49 49264047;1055059252185 -51 49264045;-529003741536\
    7 -50 49263983;434383033041 -50 49263981;-5838532429749 -51 49263980;17288174553509 -51 49\
    263979;4190658419511 -50 49263919;-20162192675973 -51 49263917;-421759396223 -48 49263915;\
    -51134205989 -47 49263913;8293569105477 -51 49263855;23651995781055 -51 49263853;111917379\
    97941 -50 49263852;19837354509399 -51 49263851;-16691453279685 -51 49263849;-251064912369 \
    -47 49263848;229153728779 -47 49263847;4528590438043 -51 49263823;-22640979052779 -51 4926\
    3821;-2799416190641 -50 49263819;15358899821167 -51 49263817;-5226501167725 -50 49263815;1\
    219241224905 -50 49263814;-4233768689955 -51 49263791;-6906152036075 -51 49263789;32502806\
    81195 -51 49263787;7973947849587 -51 49263785;-10776036672217 -51 49263783;198614180481 -4\
    7 49263782;-1904049454403 -50 49263695;-7412302039625 -50 49263693;-3070123062561 -49 4926\
    3692;22596161917937 -51 49263691;-3455386462843 -51 49263689;1712795307137 -51 49263688;-2\
    948560360261 -50 49263687;8950571259543 -51 49263686;17644636429795 -51 49263685;869477738\
    8913 -51 49263683;-1767881094985 -50 49263682;139166770315 -50 49263631;-6672314161883 -5\
    1 49263629;-10781371044625 -49 49263627;12797558982419 -51 49263625;1767971641999 -49 4926\
    3623;3821530527829 -49 49263622;-5418100912811 -51 49263621;-7744669078949 -50 49263618;91\
    45646497441 -51 49263616;1286100467891 -50 49208815;-1067458889731 -49 49208623;-248344601\
    6001 -51 49208621;-7562399637953 -51 49208617;-3537051256089 -51 49208591;-1005581615611 -\
    48 49208589;-705505172175 -50 49208588;9474858123319 -51 49208585;7308630164467 -51 492085\
    84;-523782954733 -51 49208559;-18270123091181 -51 49208557;-34703688431721 -51 49208556;43\
    43514800605 -51 49208555;-4732711586021 -49 49208553;13281964233789 -51 49208552;206849839\
    6741 -49 49208551;18449755987557 -51 49208495;3196062602167 -51 49208489;-1519111299493 -4\
    8 49208488;7065918807659 -51 49208487;-10069885121839 -51 49208463;10495030783507 -51 4920\
    8457;-5759894878199 -51 49208456;-12866432797579 -51 49208455;25808635506785 -51 49208453;\
    -20841971347871 -51 49208452;8473636974677 -50 49208399;-772795637647 -47 49208393;8535663\
    607605 -50 49208392;-10889583402727 -49 49208391;8780384459237 -50 49208389;-555186616225\
    1 -50 49208388;-218981996293 -49 49208386;-11925746573613 -50 49208335;-875433733875 -47 4\
    9208333;-982104559267 -49 49208332;-11503660739145 -51 49208331;3217238592421 -49 49208329\
    \x3b16282510079835 -51 49208328;-15312588539123 -51 49208327;-2454639278955 -49 49208325;-\
    2348643047451 -49 49208324;226446767687 -47 49208322;-7598499677987 -51 49208321;190328987\
    59541 -51 49208320;-9381749492893 -51 49206767;4901921593879 -49 49206703;-3885773222097 -\
    49 49206671;-964723376915 -48 49206669;-502317571867 -49 49206668;-6126821685431 -50 49206\
    639;5828408968255 -51 49206637;17185505538717 -51 49206636;4210434906015 -50 49206635;-257\
    9675281715 -50 49206575;-4019093661089 -49 49206573;1528684918789 -47 49206572;-9938681806\
    5 -44 49206571;-5604204767595 -50 49206569;-8586945083423 -50 49206543;1459459407031 -51 4\
    9206541;5805992261031 -51 49206540;-7646533927467 -51 49206539;-1851357549295 -50 49206537\
    \x3b-4137877350509 -50 49206536;-24143157104727 -51 49206511;8866726485623 -51 49206509;14\
    824819626639 -51 49206508;-931834868085 -49 49206507;-336878333465 -47 49206505;-531535118\
    0239 -49 49206504;-7210150963999 -51 49206503;860868609605 -47 49206447;2403184009683 -49 \
    49206445;284210460837 -51 49206444;-1243698894227 -50 49206443;-5692656020471 -50 49206441\
    \x3b2669601654761 -49 49206440;-1462937834865 -51 49206439;-5181921550321 -51 49206415;289\
    9000331199 -49 49206413;-17159903918855 -51 49206412;3587879230573 -50 49206411;1088559906\
    6851 -50 49206409;11211429813561 -50 49206408;2917996852249 -49 49206407"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 1908).take 332) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.rows).drop
        372).take 332 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.two 372 332 (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 6695).take 346) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows).drop
        39).take 346 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 39 346
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 678
    (certificateNumeral% "114140639959275619213927951011160507890767870495971186649758063620425\
    3999265358562410178497911324553526743574143484030637059963339375327978055947300191337060\
    9950262684979582550647486655773723108511469725115953231884590243368844695219673399107135\
    3152765309137770950762755757153917816911588784135246913865427558")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 1908).take 332)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 6695).take 346)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1860419371347 -51 49206405;-18862433\
    3623 -47 49206404;4081023291359 -51 49206351;-10454213743319 -51 49206349;1428163023831 -5\
    0 49206348;8771032261829 -50 49206347;-2319038368717 -50 49206345;9307821480443 -50 492063\
    44;26862837395833 -51 49206343;4494413123475 -49 49206341;880583931449 -46 49206340;293355\
    2589091 -50 49206338;-3700033646615 -50 49206287;-15192411886737 -51 49206285;588461727587\
    7 -50 49206284;-7587864906273 -50 49206283;666482497285 -49 49206281;36159388352403 -51 49\
    206280;14851179278391 -50 49206279;2482071436727 -50 49206277;2129552005571 -51 49206276;2\
    857352748733 -51 49206274;-5437238175863 -51 49206272;522362116585 -50 46136751;3433263738\
    299 -50 46136749;8117374622331 -51 46136685;-78616224393 -44 46136683;-5586836130213 -51 4\
    6136493;-470845663081 -49 46136491;21651571037857 -50 46136431;-2491375710121 -48 46136429\
    \x3b21672140997987 -51 46136427;-8119244499581 -51 46136426;-2787957859695 -50 46136425;23\
    44262369379 -50 46136424;1595822288615 -50 46136421;4910735367953 -51 46136420;-7732946584\
    679 -50 46136419;1029181510683 -51 46136367;7822248424309 -49 46136365;7376617190169 -51 4\
    6136363;-444029032881 -49 46136362;2660802849969 -51 46136361;-1779991771613 -48 46136360;\
    -5454848422169 -51 46136359;-16780296985297 -51 46136358;-5007376737197 -50 46136357;57409\
    84522669 -50 46136356;785496895565 -48 46136355;-2119162501989 -50 46136354;-565691031079 \
    -51 46136353;-4226887710597 -50 46136333;1347660371177 -51 46136331;8065589568943 -51 4613\
    6325;944586095519 -49 46136323;3484266310713 -51 46136321;-8697372887173 -51 46135727;-669\
    7631225045 -50 46135725;-25627008969073 -51 46135661;-797914914693 -50 46135659;4600977574\
    301 -49 46135469;-79543156087 -51 46135467;6610994024669 -50 46135407;2697593374401 -50 46\
    135405;15822998858951 -50 46135403;2888518572243 -49 46135402;-1618771893931 -51 46135401;\
    -4069702683661 -51 46135400;8707135996149 -50 46135397;-10242759283709 -51 46135396;143949\
    76790227 -51 46135395;5527958462957 -51 46135343;-2157269884095 -50 46135341;-120831835240\
    27 -50 46135339;-923561632103 -51 46135338;2888431050091 -49 46135337;-13420000236985 -51 \
    46135336;31000668261 -48 46135335;-10053746177173 -51 46135334;11219611656381 -51 46135333\
    \x3b-18173451595261 -51 46135332;1754283801345 -50 46135331;3630508929995 -49 46135330;-17\
    403945210735 -51 46135329;-6229539151133 -50 46005743;-13091415644909 -51 46005679;-193638\
    44527259 -51 46005677;-33397525772105 -51 46005615;149077723717 -48 46005613;3233415561986\
    7 -51 46005611;-3618109199615 -48 46005583;-32035034480477 -51 46005581;4403022969759 -50 \
    46005579;16314501123377 -51 46005578;-2852301306251 -49 46005551;-33211101112137 -51 46005\
    549;15525280307617 -50 46005547;4195032885731 -51 46005546;-886944009935 -49 46005545;-188\
    55199539077 -51 46005519;10909684493691 -50 46005517;15035886150115 -50 46005515;977869143\
    3745 -50 46005514;5218480972019 -48 46005513;26297989569753 -51 46005512;-6261873088955 -5\
    0 46005455;-272616622489 -49 46005453;-6337297591553 -50 46005451;-8665005141451 -50 46005\
    450;145245485915 -44 46005449;-19829477934071 -50 46005448;1981407408585 -49 46005446;4615\
    6883536241 -51 46005423;-3320404450113 -51 46005421;-3987087592217 -49 46005419;-449140402\
    55747 -51 46005418;6632255377181 -51 46005417;44965272786539 -51 46005416;17944840459617 -\
    51 46005414;-7869014516637 -50 46005413;3823108482491 -49 46005391;-17511329748937 -51 460\
    05389;-9850469930413 -51 46005387;-9856915179959 -51 46005386;21681943121783 -51 46005385;\
    13412785732691 -51 46005384;8217049007673 -51 46005382;27339194132017 -51 46005381;1653064\
    828241 -49 46005380;6473757572233 -51 46005359;10592683222097 -50 46005357;-578586017705 -\
    50 46005355;1088838300429 -49 46005354;241439903195 -49 46005353;5681096408835 -51 4600535\
    2;-5887540609445 -50 46005350;-3052211574809 -49 46005349;-6347227015813 -51 46005348;-272\
    3872092657 -48 46005347;-17945331135049 -51 46005327;-13764390556147 -51 46005325;-2564028\
    7228327 -50 46005323;14531898579691 -50 46005322;13373937580611 -50 46005321;152659488788\
    7 -49 46005320;22058341366281 -51 46005318;17504098532313 -51 46005317;-6887208653029 -51 \
    46005316;501576152711 -46 46005315;8818854759671 -51 46005314;-22532897146033 -51 46005295\
    \x3b-3068192829855 -50 46005293;-30400744687449 -51 46005291;30993360020221 -51 46005290;-\
    2446432999931 -50 46005289;7593325850537 -49 46005288;41338051107827 -51 46005286;11734564\
    600919 -51 46005285;-28161057058089 -51 46005284;7403572804641 -48 46005283;179990325045 -\
    50 46005282;-1750283649909 -51 46005281;10119787927413 -51 46005263;-13184573132101 -50 46\
    005261;-7862677423363 -49 46005259;-17895943230283 -50 46005258;-2112718479099 -49 4600525\
    7;-14099272534543 -51 46005256;-29857146087993 -51 46005254;6681295440753 -51 46005253;-31\
    08572155347 -51 46005252;-8046110048441 -50 46005251;1713114268525 -48 46005250;-644385295\
    4553 -50 46005249;214048063855 -47 46005248;7594362061835 -50 46004719;16330292189601 -51 \
    46004655;11283221041921 -51 46004653;7403962138637 -51 46004591;4158025360279 -50 46004589\
    \x3b20674097763763 -51 46004587;-3007910866805 -50 46004559;8589227078605 -50 46004557;-74\
    32931351425 -51 46004555;-16026210436481 -51 46004527;17969953041759 -51 46004525;18964000\
    86755 -51 46004523;-13494753943 -51 46004522;-2771207656771 -51 46004521;-1093960160609 -5\
    0 46004495;34803984693 -49 46004493;-19023647475249 -51 46004491;238139106117 -49 46004490\
    \x3b-10486752924903 -51 46004489;-2815849674539 -50 46004431;6186571086887 -51 46004429;13\
    016639210177 -51 46004427;10860550553751 -51 46004426;-4718369977529 -51 46004425;-2174856\
    185321 -50 46004424;-128262499945 -50 46004422;-10630224821465 -51 46004399;-846610694139 \
    -51 46004397;-1498385946677 -49 46004395;-14171274696123 -51 46004393;1480496736551 -49 46\
    004392;-80433189113 -44 46004390;-1315887803161 -48 46004367;-2495200418031 -47 46004365;-\
    11352702628063 -51 46004363;307967207275 -47 46004362;17506865025253 -51 46004361;-8302780\
    981053 -50 46004360;19558325915953 -51 46004358;-369697681957 -48 46004357;9019951185419 -\
    51 46004356;3890816247677 -51 46004335;-2022088777711 -49 46004333;6193838215053 -51 46004\
    331;-803080933397 -48 46004330;10082906521247 -51 46004329;11227108946633 -51 46004328;102\
    90778211159 -51 46004326;-2494993555663 -48 46004325;-3411917014971 -49 46004324;-18381224\
    14387 -49 46004323;2994067504809 -49 46004303;-39069515332353 -51 46004301;-1990743903489\
    9 -50 46004299;-2421750843013 -49 46004298;-654808422751 -51 46004297;15759441011933 -51 4\
    6004296;-8034112646463 -50 46004294;13684451539329 -50 46004293;-8763892066683 -51 4600429\
    2;3146253790079 -50 46004291;153296867707 -44 46004290;3359334900749 -50 46004271;60844804\
    28977 -50 46004269;3599897621673 -51 46004267;7025908293673 -50 46004266;9810511832119 -5\
    0 46004265;535123933223 -50 46004264;7340879404321 -51 46004262;-18967494356749 -51 460042\
    61;7801065164141 -50 46004260;2164731511351 -51 46004259;-16206247550297 -51 46004258;9763\
    3788387 -45 46004257;-2101589184727 -51 46003631;6343977961323 -49 46003629;-960087389451\
    7 -51 46003565;37075162021249 -51 46003375;-476081045607 -48 46003373;4101132425651 -49 46\
    003371;-15883294440913 -50 46003370;8301577757623 -50 46003365;-125234172039 -46 46003343;\
    17480475477021 -51 46003341;10369092157775 -51 46003339;-26702492452159 -51 46003338;-6793\
    476481711 -51 46003336;53512601817577 -51 46003333;-4170864689975 -51 46003332;18685378058\
    91 -50 46003311;-20735766086295 -50 46003309;-273436834217 -50 46003307;-1731371616129 -4\
    9 46003306;23234719309901 -51 46003305;-15078104245465 -51 46003304;12183133825191 -50 460\
    03301;31172605315703 -51 46003300;84020252495 -50 46003299;14354055794331 -51 46003279;477\
    202581315 -48 46003277;-2245801412001 -51 46003275;4253558247111 -51 46003274;-50107155337\
    91 -48 46003273;-20550695188387 -49 46003272;9172203696675 -50 46003270;-1956345858689 -4\
    9 46003269;4627086795867 -48 46003268;-45175942444301 -50 46003267;24178261720395 -51 4600\
    3266;-11394358243259 -51 46003213;33423355369753 -51 46003211;-49923678799103 -51 46003205\
    \x3b10556538547517 -51 46003204;29057629625059 -51 46003203;5226894142563 -51 46003202;278\
    3595378481 -48 46003200;1727190249177 -51 45940143;-7474563991829 -50 45940141;-1740128696\
    3475 -50 45940077;20299918259499 -51 45940075;-36151351532565 -50 45940045;2055455279215 -\
    48 45940043;688276955291 -50 45940042;216471009245 -48 45939983;1932805557361 -47 45939981\
    \x3b-20093185706903 -50 45939979;-10990824882403 -50 45939978;-4692966441277 -49 45939977;\
    -3301642004413 -48 45939976;14791278413479 -50 45939885;14720291932113 -50 45939883;-65401\
    83658475 -50 45939882;255024463801 -45 45939880;5436233402719 -51 45939877;912255771581 -5\
    0 45939823;31138514962681 -51 45939821;29797741677557 -50 45939819;4064466383035 -48 45939\
    818;22017848584763 -50 45939817;-1090221835309 -48 45939816;20946541286823 -51 45939813;23\
    35025777089 -49 45939812;12378615421891 -50 45939811;1588238698415 -51 45939759;-686410773\
    5451 -50 45939757;24068744188121 -51 45939755;26385309233391 -51 45939754;31370293996113 -\
    51 45939753;-41152849026849 -51 45939752;-10020460835191 -50 45939749;-14136431033207 -51 \
    45939748;-392538938379 -47 45939747;542392963415 -51 45939746;-73528394950725 -51 45939745\
    \x3b5802236923069 -51 45939725;25528475458843 -51 45939723;19558367777397 -51 45939722;927\
    0829322147 -51 45939720;39540838018141 -51 45939717;-243186861457 -45 45939715;-8272019698\
    449 -49 45939713;-2432629655677 -49 45939712;-3618299232349 -51 45939119;-3427781320351 -5\
    1 45939117;247590566857 -50 45939053;2101923384009 -51 45939051;-13266867470141 -51 459389\
    59;-2371464008953 -50 45938957;-21109110037049 -51 45938955;-1446014162611 -49 45938861;-5\
    344019866561 -50 45938859;-1243595390311 -50 45938856;-6014005968799 -50 45938799;-2178124\
    761373 -49 45938797;-22881778099009 -51 45938795;2859476854513 -51 45938793;3331992875351 \
    -51 45938792;4867587095115 -51 45938789;2915221374509 -50 45938788;10988306710139 -51 4593\
    8787;1919896293863 -51 45938735;4578119279241 -49 45938733;-326223243067 -46 45938731;7007\
    597959235 -50 45938729;198289547027 -45 45938728;-9784268277447 -51 45938725;709361370177 \
    -50 45938724;-3111199768111 -51 45938723;-5926562418741 -51 45938722;-17149180640627 -51 4\
    5938721;2709149181065 -50 45936047;13712959201673 -51 45936045;-12152110929497 -50 4593598\
    1;5234333650001 -51 45935951;2135438053049 -50 45935949;-4504714690525 -51 45935947;-17051\
    543220537 -51 45935946;-3861928367073 -50 45935919;-802262537919 -51 45935917;108184213799\
    5 -48 45935915;-6411585852107 -51 45935914;19164992460179 -51 45935913;-19745163458041 -5\
    1 45935887;-499570155627 -46 45935885;-11152643220897 -51 45935883;19863832314803 -51 4593\
    5882;-4063434343313 -49 45935881;281617873713 -47 45935880;627349818359 -49 45935791;-7744\
    065077257 -50 45935789;-9976783213183 -51 45935787;-984444834827 -49 45935786;-21973448505\
    517 -51 45935785;-2748198737185 -51 45935784;15767308839959 -51 45935781;11355865785801 -5\
    1 45935759;25618830963697 -51 45935757;-3020767248599 -51 45935755;-3198425765329 -47 4593\
    5754;10502351672767 -51 45935753;-1326561914157 -48 45935752;-38422368922735 -51 45935749;\
    3394071218079 -51 45935748;7834888177961 -51 45935727;1992946586515 -48 45935725;-67601187\
    7909 -48 45935723;-1681868959771 -50 45935722;-11140411145471 -51 45935721;-3473775826077 \
    -51 45935720;586989908299 -50 45935717;14164563528261 -51 45935716;-4528247211767 -51 4593\
    5715;4014524608977 -51 45935663;-21372062042213 -51 45935661;-13954901631695 -51 45935659;\
    18733074829219 -51 45935658;-4496364267003 -49 45935657;-17054951446165 -50 45935656;46169\
    75331037 -50 45935653;50808547175 -51 45935652;-4521500918989 -50 45935651;1735795387533 -\
    49 45935649;-793061973429 -47 45935631;-4973160762161 -50 45935629;722254680471 -51 459356\
    27;-7136772286557 -50 45935626;7864231165739 -49 45935625;-14109180495789 -51 45935624;-66\
    59730961881 -51 45935621;-4820028179715 -50 45935620;-3578452990849 -50 45935619;-85836599\
    37649 -49 45935617;10326963166433 -50 45935616;2815959658019 -50 45612527;-1702746253881 -\
    47 45612463;4104305965857 -51 45612461;-11996345222479 -51 45612399;-1060929906231 -47 456\
    12397;-2501612695495 -50 45612395;4018892061657 -50 45612367;8447473067629 -50 45612365;-1\
    715520824839 -51 45612363;5085147345953 -51 45612362;-2924847144629 -50 45612303;-50265828\
    65627 -50 45612301;-3968968840017 -50 45612299;-24826986354153 -51 45612298;9134071692993 \
    -51 45612296;1027773419689 -51 45612271;-144215369601 -50 45612269;-1864365130877 -49 4561\
    2267;6189007792785 -50 45612266;-12927308435415 -51 45612264;-1856084522543 -50 45612239;4\
    929382929181 -51 45612237;6909548818165 -49 45612235;-4678151661217 -50 45612234;-19268578\
    868457 -51 45612232;3096472704267 -51 45612231;4166040417789 -50 45612230;-2576355444567 -\
    51 45612207;25956491052515 -51 45612205;-666857234563 -48 45612203;24919512120955 -51 4561\
    2202;-1452065047 -44 45612200;-3990602224349 -50 45612199;-6265767095903 -51 45612198;-668\
    9144626047 -50 45612197;-96697601257 -49 45612175;-18166231843545 -51 45612173;10218266415\
    199 -50 45612171;14176994497749 -50 45612170;4698780838277 -50 45612168;2354102054437 -49 \
    45612167;9610700656881 -51 45612166;-94506595939 -46 45612165;283514093583 -49 45612164;34\
    03883979271 -50 45612143;11143996259483 -51 45612141;7034173064919 -51 45612139;-281856751\
    88147 -51 45612138;-2555756441309 -51 45612136;-7554685480347 -51 45612135;-1464738857936\
    5 -50 45612134;-254114468869 -48 45612133;-31636712278213 -51 45612132;7233601482261 -51 4\
    5612131;-4802461752131 -51 45612111;-4653578510077 -49 45612109;73103378277 -47 45612107;1\
    1113458880249 -51 45612106;-15377410929325 -50 45612104;583218912577 -51 45612103;-1850853\
    314717 -50 45612102;-10592924524365 -51 45612101;6894941324113 -51 45612100;-628318041693\
    3 -50 45612099;6287472039955 -51 45612098;-5575724834367 -50 45612079;-62406818275267 -51 \
    45612077;-40520422738559 -51 45612075;-88152310013 -50 45612074;34192562161153 -51 4561207\
    2;17570969405177 -50 45612071;-15982207625421 -50 45612070;1188106987791 -50 45612069;-814\
    8688924535 -51 45612068;5910012053525 -51 45612067;-7790365803787 -51 45612066;67366423507\
    67 -50 45612065;10971237629943 -51 45612047;-18651635579735 -51 45612045;21440862111331 -5\
    0 45612043;-14867161769325 -51 45612042;13297337937471 -50 45612040;2387990968593 -51 4561\
    2039;1738234003029 -47 45612038"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 2240).take 496) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.rows).drop
        192).take 496 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 192 496 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 7041).take 380) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows).drop
        385).take 380 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.two 385 380 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 876
    (certificateNumeral% "969951293513291701649802897298619746733125513110198375487182985508965\
    9234967264830978392549231363096390053331325361957739716155471797311334970438041852512383\
    3925158039038872191761037970320602233441799329439647833053899123173438406070270229570724\
    966882042525106605738527393212078166785113879104722534094514850")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 2240).take 496)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 7041).take 380)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice015
end
end

/- ENReplay.Coefficients.Block345UpperMerge06Part0000Slice016 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-348637718593 -49 45612037;-122270645\
    76051 -51 45612036;5983528900077 -51 45612035;-8703309004725 -51 45612034;-27707862044465 \
    -50 45612033;11169183730615 -51 45612032;-51524099525 -43 45611503;-4024313403881 -49 4561\
    1439;-6053493030169 -51 45611437;-2323996704267 -49 45611375;3937101975983 -49 45611373;91\
    02656165901 -50 45611371;-2475344903251 -51 45611343;-2354007567039 -51 45611341;-10682116\
    98621 -50 45611339;-1283053811041 -49 45611279;-9661817920467 -49 45611277;2000844721399 -\
    51 45611275;4895926213995 -50 45611274;-12868460724989 -50 45611247;-5299676552827 -49 456\
    11245;-17420635654581 -50 45611243;213928008933 -47 45611242;-3771299434083 -51 45611240;1\
    403160177999 -49 45611239;-512320568299 -49 45611215;-28133222676395 -51 45611213;-6319087\
    4473 -45 45611211;-2393536875899 -49 45611210;2833749419895 -51 45611208;14682844537 -47 4\
    5611207;2950284951413 -51 45611206;34225729524635 -51 45611183;-7779318671963 -51 45611181\
    \x3b6502593960953 -50 45611179;41707748842017 -51 45611176;31331751495317 -51 45611175;-44\
    17835218059 -51 45611174;-8675043911393 -51 45611151;-11640532363323 -50 45611149;-1299967\
    7925159 -51 45611147;5111518537545 -51 45611146;9491020076197 -51 45611144;20408086708713 \
    -51 45611143;6915119462881 -50 45611142;-775824460089 -49 45611141;-2097695106787 -50 4561\
    1140;2926254845011 -50 45611119;-20765525996659 -51 45611117;15516684752241 -50 45611115;1\
    928209566253 -50 45611114;984372416797 -50 45611112;-3265983037643 -49 45611111;-703516022\
    529 -49 45611110;9387673840895 -51 45611109;1586251584261 -51 45611108;1467205053033 -51 4\
    5611107;-1761019527807 -49 45611087;8102716931553 -49 45611085;-8145819293589 -51 45611083\
    \x3b-910167642021 -48 45611082;-26150032925829 -51 45611080;3469327763909 -51 45611079;-51\
    6411192195 -50 45611078;-4653346011123 -50 45611077;3817556091069 -49 45611076;16251098329\
    269 -51 45611075;-6268681058895 -51 45611074;-126385758661 -43 45611055;-9372318272027 -5\
    0 45611053;-3569692327543 -49 45611051;282945916371 -49 45611050;75120098975 -45 45611048;\
    -773441183753 -48 45611047;-25814705005405 -51 45611046;11181511794743 -50 45611045;100803\
    51594015 -51 45611044;-10473808267147 -51 45611043;-7043533095899 -51 45611042;29622107969\
    195 -51 45611041;850146770317 -48 45610415;-4391458743441 -51 45610351;5473913108389 -51 4\
    5610349;-3355854617013 -51 45610347;9688079258927 -51 45610319;-1843844050215 -51 45610317\
    \x3b22512524850295 -51 45610315;2887753349205 -51 45610314;58094909577 -44 45610253;150765\
    00058701 -51 45610251;-10148845256175 -51 45610250;161348633523 -48 45610223;261292780048\
    9 -51 45610221;37595098582641 -51 45610219;-3338273853463 -50 45610218;-28961334737411 -5\
    1 45610216;-776885845309 -47 45610215;4554635241797 -51 45610191;7242558446041 -51 4561018\
    9;-5971969127717 -50 45610187;-1139230043467 -48 45610186;28518473552555 -51 45610184;-307\
    2569944547 -51 45610183;-7734433065091 -51 45610182;10147835501953 -51 45610159;9556307925\
    671 -51 45610157;-33275015632859 -51 45610155;453140278473 -48 45610154;-646710614731 -51 \
    45610152;24302783038793 -51 45610151;8909302803071 -51 45610150;1939290886173 -49 45610149\
    \x3b68888348469 -47 45610127;-1487158205875 -51 45610123;-22727248573793 -51 45610122;-309\
    5816850415 -51 45610120;-20914263539619 -51 45610119;-1127322052507 -49 45610118;-10306819\
    654809 -51 45610117;-113577727759 -48 45610093;-4964243268107 -51 45610091;-4524944127273 \
    -50 45610090;-2816298911395 -50 45610087;-7101948040043 -50 45610086;1912817399533 -49 456\
    10085;4433333763951 -49 45610084;-2605172590115 -51 45610063;2203184226593 -50 45610061;-1\
    709756781921 -50 45610059;-15634678420385 -51 45610058;-1303874163819 -49 45610056;3350195\
    602091 -50 45610055;4527539111019 -50 45610054;3550451915147 -51 45610053;3581805064665 -5\
    1 45610052;14830512062223 -51 45610051;23210818849721 -51 45610050;-2601181027945 -51 4560\
    9999;-8561329825885 -51 45609997;-15622838443673 -50 45609995;-1324338496511 -49 45609994;\
    10908248613065 -51 45609992;-552689528215 -46 45609991;-3339786899897 -50 45609990;7221620\
    69997 -49 45609989;-4349845885241 -50 45609988;-204488652291 -50 45609987;-9337062248209 -\
    51 45609986;195801150217 -50 45609984;13719085346021 -51 45609455;406587156105 -50 4560939\
    1;3636089573093 -50 45609327;729396040491 -50 45609325;-6248998302791 -51 45609323;-112024\
    3566715 -49 45609295;-838118199871 -51 45609293;7618854351223 -51 45609291;682932919925 -5\
    0 45609231;-14122893323539 -51 45609229;5688335288051 -51 45609227;595168978693 -49 456092\
    26;-492164530509 -49 45609224;-900912288433 -51 45609199;835351823243 -50 45609197;1012196\
    703103 -50 45609195;-2057600194467 -51 45609194;14798483266963 -51 45609192;1557142861813 \
    -51 45609191;8745002641541 -51 45609167;2879795793929 -51 45609165;-132241517459 -45 45609\
    163;-251007741725 -51 45609162;3056361635739 -50 45609160;-7330345872213 -50 45609159;4895\
    136891479 -51 45609158;6813166839461 -50 45609135;4044548625339 -51 45609133;100760702921\
    5 -51 45609131;9239071396961 -51 45609128;5556542633717 -51 45609127;2999141203379 -51 456\
    09126;3645311023841 -49 45609103;3299070895373 -51 45609099;-1662028886125 -51 45609098;-2\
    95393207743 -46 45609096;-2227520368407 -50 45609095;5610404118853 -51 45609094;-294265523\
    5783 -50 45609093;3941911674033 -50 45609071;4399459932257 -50 45609069;316848828089 -49 4\
    5609067;226775300377 -48 45609066;-3277693073761 -50 45609064;-6656835318367 -50 45609063;\
    597568369705 -49 45609062;4156493741629 -50 45609061;6067322816529 -51 45609060;2604766614\
    69 -47 45609059;-3599680265935 -51 45609039;1117483523411 -50 45609037;-12480276209055 -5\
    1 45609035;-2153086745491 -51 45609034;-1841047834595 -50 45609032;3655889470961 -50 45609\
    031;-4515874498905 -50 45609030;-10318296744359 -51 45609029;-6542484269131 -51 45609028;-\
    2016085918045 -51 45609027;1863485026601 -51 45609026;2390512703575 -51 45608431;-96008066\
    48571 -50 45608367;9978642721675 -51 45608365;-221335762251 -48 45608303;-39265661990051 -\
    51 45608301;11741296663519 -50 45608299;-4723384560031 -51 45608271;38735295624675 -51 456\
    08269;6012525299709 -48 45608267;-24425877125053 -51 45608266;8800507896607 -50 45608207;-\
    21408164341897 -51 45608205;20773548672155 -51 45608203;7870565171821 -51 45608202;2704355\
    630023 -51 45608200;-1933835269105 -48 45608175;17945538664497 -50 45608173;-613171861121\
    5 -51 45608171;-28848313933733 -51 45608170;38544574902011 -51 45608168;9575377220153 -51 \
    45608167;-19085451158645 -51 45608143;8122396821171 -49 45608141;26673139411897 -51 456081\
    39;8117715666895 -51 45608138;-1126136821181 -51 45608136;-1803114807325 -48 45608135;-160\
    39169525143 -50 45608134;8132985087519 -50 45608111;5544836410125 -50 45608109;-6403233560\
    7469 -51 45608107;15405190983895 -51 45608106;-10009572707 -49 45608104;2313097989825 -50 \
    45608103;-2365594493037 -50 45608102;-52801706179 -48 45608101;-10123876485575 -51 4560807\
    9;4460056250705 -50 45608077;6586290100081 -50 45608075;-14635730767937 -50 45608074;-1137\
    7368283707 -50 45608072;-476089688017 -44 45608071;-40433102314197 -51 45608070;7791869855\
    881 -50 45608069;3071965904095 -50 45608068;-9368391521403 -51 45608047;3428846507283 -51 \
    45608045;7859639777981 -50 45608043;-509489294231 -47 45608042;10596230999429 -51 45608040\
    \x3b-62317253149035 -51 45608039;28815823943507 -51 45608038;-7095279387743 -51 45608037;1\
    1142898361459 -51 45608036;7242219696643 -49 45608035;-2565079670349 -50 45607983;-1557748\
    8837541 -50 45607981;-5671404345673 -51 45607979;-17243777508959 -51 45607978;486626746781\
    5 -51 45607976;23031970928381 -50 45607975;-16202072305793 -51 45607974;4936348759871 -49 \
    45607973;-6672558878265 -48 45607972;407892363823 -49 45607971;1125907026031 -49 45607969;\
    14657758161501 -51 45607951;43883589620361 -51 45607949;-6146396201267 -50 45607947;656509\
    2625991 -50 45607946;-1045512768083 -46 45607944;4623521727035 -51 45607943;2044521334428\
    9 -50 45607942;15067969909205 -50 45607941;-14681781374239 -50 45607940;-19702522453357 -5\
    1 45607939;-40842528340599 -51 45607937;2945891389695 -50 45607936;2348764602701 -51 45606\
    383;-3468110247907 -51 45606319;-1436354120251 -47 45606255;-294243940169 -50 45606253;219\
    7572782845 -49 45606251;-10593072596295 -51 45606223;-941554906695 -51 45606221;-104799680\
    6617 -50 45606219;-11001546666537 -51 45606218;-2275649431051 -49 45606159;-2185693161085 \
    -51 45606157;9644808370095 -50 45606155;-9670814254649 -51 45606154;-11662281659455 -50 45\
    606152;-474750228491 -51 45606127;-3253383956813 -50 45606125;-8407343358407 -51 45606123;\
    -10526162411495 -50 45606122;-3397685855389 -50 45606120;-10162715095753 -51 45606119;-276\
    4618745143 -49 45606095;-2803012783775 -50 45606093;-829964216197 -47 45606091;-1003578556\
    8931 -51 45606090;6953072838537 -50 45606088;12314365585205 -50 45606087;1643611166243 -5\
    1 45606086;-3542600522137 -50 45606063;-6618565576855 -51 45606061;-4157999318139 -49 4560\
    6059;-11742553813885 -51 45606058;3225812905361 -49 45606056;9117430027313 -51 45606055;20\
    83722296949 -50 45606054;1571370690155 -50 45606053;-5534996928327 -50 45606031;-558380245\
    5197 -50 45606027;-8133168836719 -51 45606026;20545574539433 -51 45606024;-8595606812063 -\
    49 45606023;5735488743719 -51 45606022;-224297892601 -48 45606021;15863245098783 -50 45605\
    999;893179994229 -51 45605997;9673231392235 -51 45605995;-3978609834737 -49 45605994;-4404\
    915887237 -49 45605992;5294118976083 -49 45605991;-4156067485849 -51 45605990;-39638723571\
    53 -50 45605989;-2107494973717 -49 45605988;913388660093 -50 45605987;-12191551108171 -50 \
    45605903;-122926602623 -48 45605901;7302390004537 -50 45605899;-448775856077 -49 45605898;\
    -3900891472599 -51 45605896;-49172382437065 -51 45605895;-1576760307847 -49 45605894;-6789\
    435465755 -50 45605893;-56710641095 -50 45605892;-1161440252843 -50 45605891;245938266490\
    1 -50 45605888;3217262120897 -50 45604269;26654618620785 -51 45604205;38505805012115 -51 4\
    5604015;1299060452937 -51 45604013;6746562588325 -51 45604011;-1675974832633 -51 45604010;\
    2196537775917 -51 45604005;18424635001703 -51 45603983;-41631901781323 -51 45603981;-12466\
    99341895 -48 45603979;598770060233 -50 45603978;4156508055457 -50 45603976;23739681744093 \
    -51 45603973;-2565906816049 -50 45603972;-357823830197 -51 45603919;-15175347515273 -51 45\
    603917;41612988073 -48 45603915;-17858199890105 -51 45603914;-14693830608243 -51 45603912;\
    -1609580347211 -49 45603910;3578701117135 -50 45603909;5648932563975 -51 45603908;-1779557\
    7448263 -51 45603906;451245324495 -48 45603887;-5848252927119 -51 45603885;9620186557387 -\
    50 45603883;204672676247 -46 45603882;-9379441797045 -49 45603880;19261361007031 -50 45603\
    879;13896400822969 -51 45603878;10010424604341 -51 45603877;-53265459045137 -51 45603876;3\
    390294770129 -51 45603874;1221821194907 -51 45603873;-7006126427991 -49 45603853;-70652138\
    14925 -50 45603851;2414577380747 -50 45603845;-319076901023 -49 45603844;30427023254549 -5\
    1 45603842;1768597232921 -50 45603841;3596813927753 -49 45603840;11770384474821 -51 456032\
    47;-4777555386881 -50 45603245;9220634747261 -51 45603181;-4838325030143 -50 45603179;1768\
    4100087 -44 45602991;-4108545961777 -51 45602989;3526584693845 -50 45602987;4121553916891 \
    -51 45602959;-13911430157885 -51 45602957;-12983765823305 -51 45602955;519332323777 -49 45\
    602954;1571647634197 -49 45602952;3866208553331 -51 45602949;4312576078879 -50 45602948;24\
    38215949581 -49 45602895;9598397247003 -51 45602893;-19558464178059 -51 45602891;-67196277\
    58511 -50 45602890;-13563345258831 -51 45602888;-3320704910361 -50 45602886;-531400350583 \
    -49 45602885;18642112740229 -51 45602884;-4650343616711 -50 45602882;12779311759273 -51 45\
    602863;6280396783925 -51 45602861;12126472566871 -50 45602859;2059588767167 -48 45602858;-\
    1729283497325 -48 45602856;7610311221945 -51 45602855;11817567740263 -50 45602854;-3890008\
    497181 -51 45602853;-1239581542713 -51 45602852;18066447204505 -51 45602850;5493894010931 \
    -51 45602849;-1106777390377 -49 45546991;10640319170635 -51 45546927;9667279001327 -51 455\
    46925;-7966935539339 -49 45546863;-38990283777927 -51 45546861;-21620910867241 -51 4554685\
    9;-6949039036313 -50 45546831;-9153973207911 -50 45546829;-9489448527481 -51 45546827;1067\
    7431949081 -51 45546826;2553671994589 -50 45546767;5736391167623 -49 45546765;164148219895\
    99 -50 45546763;910712146471 -49 45546762;74230458933 -51 45546735;5791995937045 -48 45546\
    733;-6781825165807 -49 45546731;150181834207 -50 45546730;-3397292514797 -50 45546728;-182\
    68719319027 -51 45546727;17248772253605 -51 45546671;3785728384087 -50 45546669;-134379555\
    55253 -51 45546667;-27146859291403 -51 45546666;-3127402382231 -51 45546664;3765698485399 \
    -50 45546663;-832606392893 -51 45546661;-5725805329107 -51 45546639;-8091268156361 -51 455\
    46637;-13858829204315 -51 45546635;-516613301631 -46 45546634;-6071709980645 -51 45546632;\
    -1286379186989 -48 45546631;427892677541 -47 45546629;881504409187 -49 45546628;8658862752\
    9 -46 45546607;-20730129413 -45 45546605;6641653927575 -50 45546603;-4131953235639 -49 455\
    46602;-10784657136717 -51 45546600;2140019523485 -50 45546599;-24367794463 -50 45546597;30\
    46052382605 -48 45546596;-5734453979263 -51 45546595;-42267451704049 -51 45546575;54646702\
    34659 -50 45546573;33614198985791 -51 45546571;-4102937037843 -51 45546570;-9406651518577 \
    -51 45546568;830881101139 -49 45546567;-48400752167807 -51 45546565;-7456102168823 -51 455\
    46564;16539383897905 -51 45546563;-529937621703 -51 45546562;-6182268104715 -50 45546543;-\
    47821118690073 -51 45546541;3721780102301 -50 45546539;11739805376573 -51 45546538;9259107\
    822179 -50 45546536;23693585079329 -51 45546535;9058993434063 -51 45546533;-9621045188493 \
    -51 45546532;2230510150555 -50 45546531;-3253460473257 -51 45546530;-4678612521467 -50 455\
    46529;399088565915 -47 45546511;-10362325482655 -51 45546509;-2809654088855 -49 45546507;-\
    3121997338859 -48 45546506;818084864995 -51 45546504;3580964342113 -51 45546503;1052401630\
    6271 -50 45546501;605058993893 -49 45546500;-1584149793969 -51 45546499;416914259345 -46 4\
    5546498;15422761477213 -51 45546497;2305862248845 -49 45546496;-741627819037 -51 45545967;\
    479448664871 -51 45545903;-585979455279 -49 45545901;-12028893880463 -51 45545839;85901534\
    13485 -51 45545837;1916895756639 -48 45545835;562683152127 -51 45545807;1268125249351 -50 \
    45545805;-6413819650041 -50 45545803;4828540667 -47 45545743"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 2736).take 300) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.rows).drop
        176).take 300 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.one 176 300 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 7421).take 451) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows).drop
        253).take 451 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 253 451 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 751
    (certificateNumeral% "105093978495756608034198711406323387498156860816827919855825573596749\
    4754995427693471801430219095250339094040338943983021116811216303979651757731301449592486\
    2632233436424030431770620660675745562213194289025150300179944322966868007747341002979235\
    9865863959573424219209919153990655562069696247430509890309357610")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 2736).take 300)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 7421).take 451)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3988818251689 -50 45545741;-688468988\
    8641 -50 45545739;9469109286407 -51 45545738;-8215813924791 -50 45545736;837563067151 -51 \
    45545711;1203385685963 -48 45545709;25661328690847 -51 45545707;5731025046669 -51 45545706\
    \x3b51791451303 -47 45545704;-173058181149 -51 45545703;-4238804812049 -50 45545647;-17608\
    037873371 -51 45545645;867859229141 -50 45545643;-8885448233313 -51 45545640;-252547750784\
    9 -48 45545639;11739411086711 -51 45545615;-27237880914555 -51 45545613;-4541176981541 -5\
    1 45545611;3541934975145 -51 45545610;15226886921459 -51 45545608;-3743401649047 -51 45545\
    607;-4846930073271 -49 45545605;6335700381811 -51 45545604;3081371992859 -48 45545583;6882\
    214934457 -51 45545581;-9485876888545 -49 45545579;-57212004403 -45 45545578;1236206720737\
    3 -50 45545576;147236131709 -45 45545575;16294197272089 -51 45545573;1105645460641 -51 455\
    45572;318917944153 -48 45545571;-210496728951 -47 45545551;-12248101182277 -50 45545549;-1\
    645277788593 -51 45545547;5127331537355 -51 45545546;-3700114760565 -50 45545544;-24520516\
    344793 -51 45545543;-5175515335305 -50 45545541;4623187055399 -51 45545540;22197530438285 \
    -51 45545539;-2644462522389 -50 45545538;875113761293 -49 45545519;-12958843741655 -51 455\
    45517;-3406157146935 -51 45545515;-1153151302331 -51 45545514;11343508134961 -50 45545512;\
    -5711614870209 -51 45545511;-23024074586589 -51 45545509;16882005764231 -51 45545508;-4057\
    47191455 -51 45545507;4736055828725 -48 45545506;5581638896881 -51 45545505;2110412816269\
    9 -51 45542895;13150440066933 -51 45542767;24390134438279 -51 45542735;-6194534769439 -51 \
    45542731;-7686942936731 -51 45542730;6875806760441 -50 45542671;188834377921 -45 45542667;\
    656826955477 -50 45542666;67942666163 -45 45542664;8475871351239 -50 45542639;-11957564669\
    1 -49 45542635;945497958011 -47 45542634;-7976894493321 -51 45542632;17542481494623 -51 45\
    542631;-8568726984555 -51 45542575;2051015428643 -50 45542571;2712960258269 -49 45542570;1\
    7679399184875 -51 45542568;-49600929945 -42 45542567;8334744852741 -51 45542565;-199515380\
    44415 -51 45542543;3962187125429 -50 45542539;2019838189065 -49 45542538;2229238980027 -4\
    8 45542536;31770316245 -45 45542535;1890376277783 -49 45542533;-17607528932981 -51 4554251\
    1;2812614971793 -50 45542507;16091081096197 -51 45542506;5691259184415 -50 45542504;-26876\
    151861989 -50 45542503;-15429324973743 -51 45542501;-9038182606079 -51 45542500;-184030691\
    83955 -51 45542499;462281742689 -50 45542447;-8727177175327 -50 45542442;3929890703375 -5\
    1 45542440;4070051545013 -50 45542439;8598066366285 -50 45542437;-4082452913733 -50 455424\
    36;2511380297461 -48 45542435;737599752545 -51 45542415;1251239161087 -51 45542411;-443082\
    4185 -48 45542410;-377184411745 -45 45542408;24233850143741 -51 45542407;-4596736621743 -5\
    0 45542405;-1335111014667 -49 45542404;810977981605 -48 45542403;587364391389 -48 45542401\
    \x3b1080837170695 -51 45542400;-506926609615 -48 45540847;-10512078387697 -51 45540719;-46\
    1759507661 -46 45540687;3354239400019 -50 45540683;9089043389875 -50 45540682;72458702750\
    5 -50 45540623;-2983373962123 -50 45540619;-9057750481757 -50 45540618;9375668157835 -51 4\
    5540616;-14944127000165 -50 45540591;3272738661457 -50 45540587;5989492450847 -49 45540586\
    \x3b8229812918697 -51 45540584;678413881529 -48 45540583;414941595349 -46 45540527;2244480\
    939753 -50 45540523;878801414917 -50 45540522;-977778994895 -51 45540520;6377635088863 -5\
    0 45540519;120295794047 -47 45540517;-12029564584573 -50 45540495;-1618732254705 -51 45540\
    491;5690415013339 -50 45540490;-2968991978437 -49 45540488;-7057030463815 -50 45540487;647\
    9983030055 -51 45540485;-19430084953575 -51 45540463;-1547956390625 -50 45540459;-70021842\
    76355 -49 45540458;13557689387509 -51 45540456;-9203544147931 -51 45540455;-6920634603967 \
    -51 45540453;-25232920914827 -51 45540452;12238530243423 -50 45540451;456599499259 -49 455\
    40367;7034728202885 -50 45540363;833892412757 -51 45540362;-6860690146091 -51 45540360;813\
    7236094615 -51 45540359;-6331386613119 -50 45540357;15557210763589 -50 45540356;-408643984\
    1825 -50 45540355;-119192106833 -44 45540352;5179908158989 -51 45538799;548318887715 -48 4\
    5538735;766414333287 -50 45538733;-10973721566517 -50 45538671;-5909467329165 -51 45538669\
    \x3b887965601249 -50 45538667;13294689527237 -51 45538639;2936444692795 -51 45538637;99520\
    15716059 -51 45538635;8036903098667 -50 45538634;-2883887478263 -51 45538575;178392781029\
    7 -51 45538573;44006620495579 -51 45538571;46807314887729 -51 45538570;-13213504715173 -5\
    1 45538568;-8112148725933 -51 45538543;7216510659741 -51 45538541;-27983370022429 -51 4553\
    8539;-11837415952751 -51 45538538;13122834290329 -51 45538536;20279911588647 -51 45538535;\
    5460730222153 -50 45538479;29409485750001 -51 45538477;-21879856528321 -51 45538475;386985\
    740107 -45 45538474;-2727747250537 -50 45538472;10041848575 -41 45538471;-17645749332065 -\
    50 45538469;27915657875133 -51 45538447;-2586225031167 -50 45538445;-5047505778899 -51 455\
    38443;304013913075 -50 45538442;-1385464478679 -49 45538440;-6598199529187 -51 45538439;12\
    264693318219 -50 45538437;-1391433276751 -48 45538436;-1800535735799 -49 45538383;-7841933\
    28815 -48 45538381;4625751767405 -49 45538379;-4581732239119 -48 45538378;9569123603173 -5\
    1 45538376;7876138084059 -50 45538375;-4725741084079 -50 45538373;-14291216294435 -50 4553\
    8372;11731384681769 -51 45538370;812004975965 -50 45538351;-66072638107 -45 45538349;-2072\
    8049591527 -51 45538347;10545390637 -41 45538346;-26479002034705 -51 45538344;603035122655\
    3 -50 45538343;-1298359748607 -46 45538341;-10859135986023 -51 45538340;5509671493133 -49 \
    45538338;2872993674191 -50 45538337;7682031439953 -51 45538319;-10347134612175 -51 4553831\
    7;3078914201797 -51 45538315;2873592361259 -50 45538314;47030324594761 -51 45538312;137146\
    82544281 -50 45538311;-2508687386127 -51 45538309;-9152554846183 -51 45538308;-84473960408\
    35 -51 45538306;-9844246076369 -50 45538305;21608849718449 -51 45538304;-18385789734279 -5\
    1 45530543;-9377127126273 -50 45530479;-2900803416263 -51 45530477;-322851605301 -49 45530\
    475;29257489136231 -51 45530447;10624290861423 -51 45530445;1828118904933 -50 45530443;-40\
    05879509481 -51 45530442;-1721114222523 -50 45530381;-4082183997005 -50 45530379;285916410\
    9983 -49 45530378;-377201126317 -51 45530351;-16257625845063 -51 45530349;9381735371551 -5\
    1 45530347;4086452188221 -49 45530346;481695184457 -47 45530344;8007768658871 -51 45530343\
    \x3b-15196445683531 -51 45530287;6902817234133 -51 45530285;12155317213041 -51 45530283;-1\
    1284618484787 -51 45530282;-6123735915245 -51 45530280;-709373076187 -47 45530279;-3796856\
    90755 -47 45530277;8470723038895 -51 45530221;3256582170305 -49 45530219;11231469693051 -5\
    1 45530218;-10314401441515 -51 45530215;28922774033197 -51 45530213;-3051630460801 -49 455\
    30191;9269451308179 -51 45530189;19192622144763 -51 45530187;1400516764137 -49 45530186;33\
    9086667307 -47 45530184;40114649070603 -51 45530183;-19752989379679 -51 45530181;-11629392\
    703177 -50 45530179;2072032825643 -51 45530178;-10859117765737 -50 45530159;2515776323913 \
    -50 45530157;-831165053907 -51 45530155;-20139997506503 -51 45530154;6076571819729 -50 455\
    30152;-1810062864951 -51 45530151;-1357984807333 -49 45530149;9639494213659 -50 45530147;5\
    155615200671 -50 45530146;4158656775649 -49 45530145;-11896984250079 -51 45530127;39149057\
    29247 -50 45530125;15775775969273 -51 45530123;-298578605385 -47 45530122;-1353118426707 -\
    49 45530120;1424736672287 -51 45530119;-6674537057433 -51 45530117;-11975533685799 -51 455\
    30115;-2580681330951 -48 45530114;33812810537891 -51 45530113;-341797578187 -51 45530112;-\
    7169409339017 -51 45529583;-1882051605011 -49 45529519;1164460931387 -50 45529455;18618477\
    63807 -50 45529453;29767626980129 -51 45529451;2691594778819 -51 45529423;-1394128930505 -\
    51 45529421;-658051594875 -49 45529419;-3628238085429 -48 45529359;2490930611289 -49 45529\
    357;6367572533507 -50 45529355;-1622675865709 -49 45529354;13987336123457 -51 45529352;-35\
    181872804391 -51 45529327;5365354006215 -50 45529325;46631753056217 -51 45529323;-21422527\
    46167 -50 45529322;2651774413 -45 45529320;7673836778343 -49 45529319;-3773337251543 -51 4\
    5529263;-972001888593 -51 45529261;-19735328876299 -51 45529259;467546529647 -46 45529256;\
    -11289554113479 -51 45529255;9209507976563 -51 45529199;-289567638427 -45 45529197;-420587\
    57900597 -51 45529195;634850327649 -50 45529194;-2109023109433 -49 45529192;-5225050612214\
    3 -51 45529191;-3320519456479 -49 45529189;13855452886831 -51 45529187;14845725935493 -50 \
    45529167;-2031936720351 -50 45529165;-11281057211651 -50 45529163;-90602820861 -47 4552916\
    2;-5438712974469 -50 45529160;-1204009567181 -48 45529159;21665755717997 -51 45529157;1781\
    8702963361 -51 45529155;-37314143257 -42 45529154;21857750914235 -51 45529135;62227118423 \
    -45 45529133;-33855112478633 -51 45529131;3288641352489 -50 45529130;-1150819229837 -48 45\
    529128;-54449911959 -45 45529127;-7236983701 -51 45529125;-5053191355757 -51 45529123;-256\
    8554368127 -48 45529122;-2029203657237 -49 45529121;-6925739769115 -51 45481455;9529616222\
    09 -50 45481295;16887918468875 -51 45481293;952412919055 -47 45481290;-6729143798003 -51 4\
    5481231;-15633152450421 -50 45481229;3497200440573 -51 45481227;56389620933 -51 45481226;1\
    8183642788795 -50 45481224;599054410265 -47 45481167;-27339362974399 -51 45481162;19814790\
    694893 -50 45481160;-19835462799291 -51 45481158;128892173455 -45 45481103;-918249803443 -\
    49 45481101;-23126930160373 -51 45481099;-4166117391335 -51 45481098;-10692988177941 -51 4\
    5481096;-8154247171015 -50 45481094;-11022484183157 -51 45481093;1940356053681 -50 4548109\
    2;-8179354857115 -50 45481039;-24582860966997 -51 45481037;-1953671459809 -48 45481035;532\
    4746639921 -48 45481034;-28789241675367 -51 45481032;-18685898595163 -51 45481030;10068635\
    112195 -50 45481029;19888284301719 -51 45481028;-10899738073665 -50 45481027;-107721558986\
    01 -51 45481026;35737292341147 -51 45480975;-1175748010573 -50 45480973;-11646382120183 -5\
    1 45480971;-7038577666525 -50 45480970;-9547426495163 -51 45480968;-1691189907901 -51 4548\
    0966;-402306576371 -49 45480965;-16332310502051 -49 45480964;3346739836571 -49 45480963;-4\
    576624568773 -50 45480962;38010676047 -51 45480961;3416211183697 -50 45480960;-13455655002\
    47 -49 45479407;-963481217513 -51 45479279;-442914564815 -50 45479247;-6208450218507 -51 4\
    5479243;-1301034362781 -49 45479242;-3897310115589 -49 45479183;3503541276939 -49 45479179\
    \x3b28633285432805 -51 45479178;2938852962871 -50 45479176;20410501731279 -51 45479119;-77\
    6401032317 -49 45479114;9525245065859 -51 45479112;3909071103531 -49 45479087;190671115387\
    3 -51 45479083;35150529446263 -51 45479082;3926409808729 -50 45479080;-10484052743017 -51 \
    45479078;-8491258206705 -50 45479077;10701562488073 -51 45479055;-179534145389 -49 4547905\
    1;-865407576583 -50 45479050;12360533239423 -51 45479048;1672251374035 -49 45479046;-10749\
    95322407 -46 45479045;128161042809 -45 45479023;-6125672991111 -50 45479019;-1206675742490\
    9 -50 45479018;-12498227051789 -51 45479016;-10403346519447 -51 45479014;1719094708121 -4\
    7 45479013;-453652334347 -49 45479012;-388323862879 -49 45479011;-1544355272841 -50 454789\
    91;-3422234245867 -49 45478987;-24524540691049 -51 45478986;-3878707234673 -51 45478984;-9\
    737928774141 -51 45478982;23173513881275 -51 45478981;287225729621 -47 45478980;-423571852\
    5313 -51 45478979;4193339069877 -51 45478978;2179194854089 -48 45478927;1337409622099 -48 \
    45478923;765136150391 -51 45478922;-10232186143391 -50 45478920;4972336883515 -51 45478918\
    \x3b-10521536153321 -51 45478917;-1781639830293 -50 45478916;-12813721688245 -51 45478915;\
    -16646589003007 -51 45478914;2798510138881 -50 45478912;-419937947855 -51 45473199;8371856\
    567499 -51 45473197;3001897571919 -48 45473135;19627547645419 -51 45473133;1823603679611 -\
    51 45473131;-2003418782215 -50 45473103;-2120842982171 -50 45473101;-24956161688803 -51 45\
    473099;2083412101977 -49 45473098;-17890456296353 -51 45473037;-8967344876391 -51 45473035\
    \x3b13712738628561 -50 45473034;1769250637555 -49 45472975;34786806766085 -51 45472973;-68\
    99275739975 -51 45472971;5187548461247 -51 45472970;-45190548468747 -51 45472968;168117878\
    36755 -51 45472966;6034961054477 -51 45472943;-6993177216171 -51 45472941;1519761596785 -5\
    1 45472939;-7116402898615 -51 45472938;-1111936650773 -48 45472936;12481905435641 -50 4547\
    2934;7161173500353 -51 45472933;14381757373657 -51 45472911;-373539240573 -46 45472909;140\
    90738416075 -51 45472907;22951112446781 -51 45472906;-65163260559 -48 45472904;26471894735\
    139 -51 45472902;-7849351582201 -50 45472901;12428951544675 -51 45472900;-824008115487 -5\
    1 45472847;-5864449027919 -49 45472845;6846695365381 -51 45472843;-1559994978995 -51 45472\
    842;5962615269099 -49 45472840;-11253063598769 -50 45472838;16238229866941 -51 45472837;-2\
    433585544159 -51 45472836;-1096454838447 -49 45472834;2401106792727 -48 45472815;293798972\
    1487 -49 45472813;-20444967940233 -51 45472811;5951691185563 -50 45472810;-1454333475737 -\
    49 45472808;13730125611929 -49 45472806;411638118289 -50 45472805;19479058171671 -51 45472\
    804;508144033601 -51 45472802;19754581284221 -51 45472801;-8679107565201 -50 45472783;-206\
    85653254395 -51 45472781;11383378127487 -51 45472779;-16316633281385 -51 45472778;10135433\
    268403 -51 45472776;-21417151592233 -50 45472774;24240441302565 -51 45472773;242704327337 \
    -46 45472772;20665709750109 -51 45472770;-4362604682759 -51 45472769;4321501151385 -50 454\
    72768;-823855975967 -50 45469005;-1389282506961 -50 45469002;-15325454615203 -51 45468941;\
    -536761259275 -48 45468939;635674335611 -46 45468938;-4624957066043 -50 45468874;256070110\
    2185 -51 45468872;7242398904809 -51 45468870;2161759961175 -50 45468813;9840639757543 -50 \
    45468811;12305847997403 -51 45468810;1778926441407 -50 45468808;6761020737133 -51 45468806\
    \x3b4396312794769 -51 45468805;5345002135079 -50 45468804;2812832500545 -50 45468685;-2393\
    683187293 -49 45468683;-466701628465 -51 45468682;-5944620809635 -51 45468680;834260727 -4\
    2 45468678;17470227064069 -51 45468677;-20779336557847 -51 45468676;16287690873597 -51 454\
    68673;4079410314829 -50 45468672;-2004559958065 -49 45415919;2491744031689 -50 45415759;48\
    59523882629 -51 45415757;7338393747871 -50 45415754;22977768372685 -51 45415695;-141403174\
    92569 -51 45415693;4943536963907 -50 45415691;169859833797 -46 45415690"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 3036).take 377) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows).drop
        476).take 377 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 476 377
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 7872).take 316) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows).drop
        192).take 316 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.one 192 316 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 693
    (certificateNumeral% "119449379349844983700631817970958238737366685404275399221011276133184\
    2540425375374720039895058961851686157458359448828200248563559407073435117810684697089093\
    2222920185504683657549051467646361437674061949080573995584740687571108485448122556299184\
    0887037418648484093954707113670072151631554145488692650640239194")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 3036).take 377)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 7872).take 316)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1941573352313 -51 45415688;-31199017\
    06431 -49 45415567;-8316830048533 -51 45415565;-591324495795 -46 45415563;10742223190109 -\
    51 45415562;7936708886737 -50 45415560;16991081969187 -51 45415557;-15612191115757 -51 454\
    15556;-407957677393 -48 45415503;-6180264340799 -50 45415501;415424634899 -50 45415499;-21\
    388936128007 -51 45415498;682269123181 -46 45415496;9913915953025 -49 45415493;-1997591766\
    4669 -51 45415492;7975476165303 -51 45415491;-12985428117361 -51 45415490;16839004500785 -\
    50 45415439;-33550142087705 -51 45415437;-5474172399785 -48 45415435;19154036648203 -50 45\
    415434;-1211850246923 -50 45415432;48900450379791 -51 45415429;-4118249831661 -50 45415428\
    \x3b-5436586137619 -50 45415427;-16103237889591 -51 45415426;2121335340103 -49 45415425;46\
    73337570731 -50 45415424;-3020394577275 -48 45413871;-3758843296947 -49 45413743;-16118446\
    35749 -50 45413711;-8955216579063 -51 45413707;19010431843299 -51 45413706;689897364011 -5\
    0 45413647;-2653068305537 -49 45413643;7322264591569 -51 45413642;-1894032021147 -49 45413\
    640;-843982069439 -50 45413551;9955358273275 -51 45413547;-14164594523957 -51 45413546;-21\
    465280281863 -51 45413544;-282941470903 -49 45413541;9230724675797 -51 45413519;1599071672\
    0497 -51 45413515;-5184526549549 -50 45413514;-15055638731041 -51 45413512;8489977106245 -\
    51 45413509;26787341256333 -51 45413487;4207410298153 -51 45413483;-33074365209237 -51 454\
    13482;774866322521 -48 45413480;32297537612983 -51 45413477;595060658419 -50 45413476;1766\
    218225515 -51 45413475;1333317238533 -47 45413455;-4747344050301 -51 45413451;-58434774580\
    13 -51 45413450;11488355903371 -50 45413448;-361680318897 -48 45413445;-6728327111417 -50 \
    45413444;11080034488785 -51 45413443;-741963396011 -48 45413442;447262707891 -46 45413391;\
    7942859518781 -51 45413387;5136544027691 -50 45413386;-28165300956563 -51 45413384;-160191\
    8005009 -50 45413381;1488857725413 -51 45413380;-2782037725785 -51 45413379;3315792046901 \
    -50 45413378;10363341630023 -50 45413376;-27133149774251 -51 45350221;-172445865103 -50 45\
    350218;3072179078039 -48 45350095;312744279797 -47 45350090;7820623194929 -50 45350087;391\
    7534720845 -49 45350086;2564298863725 -50 45349999;-19565894520477 -50 45349994;-794116945\
    7551 -50 45349991;-4733565062705 -50 45349990;1041707936619 -49 45349988;104686600593 -46 \
    45349987;19642895890813 -51 45349901;-2388781894475 -50 45349899;24289165635777 -51 453498\
    98;-3981763111811 -49 45349894;-825007503311 -51 45349893;1927663734171 -50 45349891;10352\
    884248863 -51 45349889;11387900971729 -51 45349888;19171200636421 -51 45346127;-7536225407\
    79 -49 45346125;646464066463 -50 45346122;3383597831731 -50 45346031;4799851813515 -48 453\
    46029;-8393462510239 -50 45346027;-15124906735161 -50 45346026;910102906697 -47 45346023;-\
    2673501923929 -49 45345999;-3064074037031 -50 45345994;-29066840345963 -51 45345991;143516\
    9148173 -50 45345990;-831237648693 -49 45345935;10643074322809 -50 45345933;1037607449461 \
    -47 45345931;-7996978873611 -51 45345930;-10412115161905 -51 45345927;20220358747283 -51 4\
    5345926;-1719823556039 -50 45345925;9187813986881 -51 45345924;1920493518063 -49 45345898;\
    11475732252585 -50 45345895;2942718296535 -51 45345894;-9983869745039 -51 45345892;-198254\
    94549469 -51 45345807;-5053652899263 -51 45345805;-12047563487423 -49 45345803;36847869903\
    55 -49 45345802;-38809238456829 -51 45345799;-16183784314269 -51 45345798;-1852768587961 -\
    49 45345797;-1354676408403 -51 45345796;-9983468828423 -50 45345795;-4474340622789 -51 453\
    45793;-2408776688791 -50 45345792;522362116585 -50 45088175;3433263738299 -50 45088173;811\
    7374622331 -51 45088109;-78616224393 -44 45088107;24409359940155 -51 45088015;29885457647\
    9 -49 45088013;5970352111607 -51 45088011;3409170669075 -50 45087951;15394173413907 -51 45\
    087949;10063703674391 -51 45087947;-5586836130213 -51 45087917;-470845663081 -49 45087915;\
    -8119244499581 -51 45087912;-444029032881 -49 45087910;18893782135559 -51 45087855;-528160\
    5996721 -49 45087853;3925447221595 -49 45087851;-2787957859695 -50 45087849;2344262369379 \
    -50 45087848;1731759491885 -51 45087847;-6662877647251 -50 45087846;1595822288615 -50 4508\
    7845;4910735367953 -51 45087844;-7732946584679 -50 45087843;-5789159827467 -51 45087791;15\
    894820283329 -51 45087789;-1343543242111 -50 45087787;232260839521 -49 45087785;-457089439\
    201 -50 45087784;-5454848422169 -51 45087783;-16780296985297 -51 45087782;-5007376737197 -\
    50 45087781;5740984522669 -50 45087780;785496895565 -48 45087779;-2119162501989 -50 450877\
    78;-565691031079 -51 45087777;-4226887710597 -50 45087757;1347660371177 -51 45087755;80655\
    89568943 -51 45087749;944586095519 -49 45087747;3484266310713 -51 45087745;-8697372887173 \
    -51 45087151;-6697631225045 -50 45087149;-25627008969073 -51 45087085;-797914914693 -50 45\
    087083;824706033291 -49 45086991;-615343417871 -48 45086989;5795408223729 -50 45086987;111\
    2760678159 -49 45086927;-1926001948911 -50 45086925;-1395968348831 -49 45086923;4600977574\
    301 -49 45086893;-79543156087 -51 45086891;2888518572243 -49 45086888;-923561632103 -51 45\
    086886;4961581958087 -50 45086831;5158967045885 -50 45086829;5013795317611 -49 45086827;-1\
    618771893931 -51 45086825;-4069702683661 -51 45086824;361502924987 -49 45086823;-522993645\
    451 -51 45086822;8707135996149 -50 45086821;-10242759283709 -51 45086820;14394976790227 -5\
    1 45086819;1076915750321 -51 45086767;-14454245949 -46 45086765;-9291246826365 -50 4508676\
    3;157933007819 -45 45086761;-6448503295767 -50 45086760;31000668261 -48 45086759;-10053746\
    177173 -51 45086758;11219611656381 -51 45086757;-18173451595261 -51 45086756;175428380134\
    5 -50 45086755;3630508929995 -49 45086754;-17403945210735 -51 45086753;3266259569925 -51 4\
    5084143;-4215148858205 -51 45084079;-28480218793623 -51 45084015;-1911224778693 -51 450839\
    51;1014555044467 -48 45083949;6596806375827 -50 45083947;-9980443160545 -51 45083945;91953\
    01703569 -51 45083919;10188190840537 -50 45083917;-603062685291 -47 45083915;-114249490386\
    49 -51 45083913;9837509833391 -51 45083912;4838299766747 -49 45083887;-473548229075 -51 45\
    083885;-3751973085093 -50 45083883;-2927954907293 -51 45083881;-1795130234311 -48 45083880\
    \x3b-584511799755 -51 45083879;2152031060969 -49 45083855;-2331456317973 -51 45083849;-378\
    0111548641 -50 45083848;11545922299647 -51 45083847;6059111204047 -51 45083823;-1263210299\
    7015 -51 45083821;8292541506671 -50 45083819;7980438014367 -51 45083817;-13428318786969 -5\
    1 45083816;8469449373777 -51 45083815;-350228403125 -51 45083814;-2344330212313 -50 450837\
    91;26373964970571 -51 45083789;-5934135873471 -51 45083787;-6959979437813 -50 45083785;124\
    9032659867 -47 45083784;-2917843510827 -51 45083783;-12921232964519 -51 45083782;-18509281\
    129669 -51 45083781;1744160973273 -48 45083780;-22635882485649 -51 45083759;169629134535 -\
    48 45083757;3716072053221 -49 45083755;-558089427975 -48 45083753;-23922579176657 -51 4508\
    3752;-77815786115 -48 45083751;1256516694281 -51 45083750;-2983517931019 -51 45083749;1582\
    8141738233 -51 45083748;1686236524891 -48 45083747;1782706807735 -49 45083695;518032955743\
    7 -51 45083689;3922770793067 -51 45083688;767113034139 -51 45083687;-1547369562789 -50 450\
    83685;-3308312435315 -49 45083684;-11636906261065 -51 45083683;15062787766655 -51 45083663\
    \x3b-1159095567 -49 45083661;-1635595160949 -49 45083659;7110128831361 -51 45083657;-52204\
    136927869 -51 45083656;8094414273037 -51 45083655;-262360950999 -49 45083654;2182021332698\
    7 -51 45083653;-28570352421817 -51 45083652;5144017685667 -50 45083651;-3077530872975 -50 \
    45083649;12268961844767 -50 45083648;-16017897125767 -51 45083055;851417795447 -47 4508305\
    3;20161549803931 -51 45082991;-26772771604657 -51 45082989;11864634798629 -51 45082987;-12\
    072064787713 -51 45082927;28938405568185 -51 45082925;-38287761948509 -51 45082923;3362449\
    450727 -49 45082921;3475963722661 -51 45082893;-1595426887057 -50 45082891;2606631874469 -\
    51 45082889;4315233315651 -51 45082863;-2656018285115 -48 45082861;5957687767125 -51 45082\
    859;-1974659083231 -50 45082857;-1690399642797 -50 45082856;1466000978989 -51 45082855;267\
    4278832073 -51 45082831;9490616280161 -51 45082829;-21548050578025 -51 45082827;8892578283\
    303 -51 45082825;-16093369338929 -51 45082824;-12962076211821 -51 45082823;4626455209961 -\
    50 45082822;453822355481 -49 45082799;12753788144909 -51 45082797;-68607335805 -50 4508279\
    5;-849923271875 -48 45082793;-2077881562003 -50 45082792;-604218924253 -51 45082791;103366\
    9421655 -51 45082790;-1593328819943 -50 45082767;1491909080985 -48 45082765;1353966396167 \
    -51 45082763;-1458715961935 -48 45082761;1670054454515 -50 45082760;10659555401847 -51 450\
    82759;241071363021 -50 45082758;-4222181569259 -50 45082757;88366647155 -48 45082756;84297\
    2250793 -50 45082733;8185851373501 -50 45082731;-1504039634993 -51 45082729;276955748793 -\
    47 45082727;3390736488775 -51 45082726;-1060425785247 -50 45082725;-1816245528707 -51 4508\
    2724;6556990971813 -51 45082671;10667472451231 -51 45082669;-48316084329 -43 45082667;-152\
    76236334435 -51 45082665;33226810651 -42 45082664;11982488756629 -51 45082663;-19531585418\
    303 -51 45082662;-116768643871 -50 45082661;-5107726322957 -50 45082660;8774495623047 -51 \
    45082659;-1194356653103 -49 45082657;11938061246993 -51 45082031;-6732392955145 -49 450820\
    29;-2910817998987 -51 45081965;-6265112664665 -51 45081963;-27600251299871 -50 45081871;-1\
    070649518607 -49 45081869;2399597618139 -50 45081867;4755490647899 -50 45081865;-116180582\
    40271 -50 45081864;2113935380977 -49 45081807;14225121416157 -51 45081805;-384989858927 -4\
    8 45081803;-28569593053555 -51 45081801;4509904649005 -51 45081800;-17538542368829 -51 450\
    81799;6177153075153 -51 45081798;122643892477 -47 45081773;7727663928873 -51 45081771;4738\
    7814320855 -51 45081768;1942727454603 -49 45081766;-4998452560239 -48 45081711;16214584285\
    89 -49 45081709;12154400588679 -51 45081707;13621311197485 -51 45081705;3996185883561 -50 \
    45081704;-16941338684411 -51 45081703;19180265831435 -50 45081702;-17934343778813 -51 4508\
    1701;-11084397397273 -51 45081700;-13302435452819 -50 45081699;-35087916873109 -51 4508161\
    3;-33854287901033 -51 45081611;18883367707227 -51 45081608;24012400006177 -51 45081606;863\
    254836293 -50 45081605;44700045867083 -51 45081603;19250699774001 -51 45081600;16464918881\
    11 -50 45071791;-4359565071827 -51 45071789;-9604774635747 -51 45071725;1602590743113 -51 \
    45071663;-20749478846119 -51 45071661;-3536661692473 -51 45071659;-4946319812725 -50 45071\
    657;2479101902963 -50 45071631;26643820735671 -51 45071629;-181122554481 -50 45071627;2429\
    54258115 -49 45071625;-7521655539689 -51 45071624;-3340779000041 -50 45071597;-52461723028\
    77 -51 45071593;10041663938931 -51 45071592;-1501809480721 -50 45071567;2117457558471 -51 \
    45071565;-5773465363159 -50 45071563;-409803562867 -47 45071561;-184255132575 -51 45071560\
    \x3b5478010101 -40 45071559;-1398969290225 -47 45071558;1835860571999 -50 45071535;2996859\
    316291 -51 45071533;406814283185 -48 45071531;1007165769125 -48 45071529;-15963162378123 -\
    51 45071528;2511860607555 -49 45071527;1782759284917 -50 45071526;-7110817972571 -51 45071\
    471;-5338337188711 -50 45071469;-3011002403573 -51 45071467;6200307865179 -50 45071465;-76\
    3959901079 -48 45071464;11104133370569 -51 45071463;-14648923784501 -51 45071462;-69415017\
    81455 -51 45071461;-2633004305633 -50 45071459;-10333880765315 -51 45071437;-1208090717650\
    7 -51 45071433;150635184591 -46 45071432;-3555655227355 -51 45071430;-4941114068485 -51 45\
    071429;-4490843231567 -49 45071427;-637828507365 -47 45071407;-6285325396329 -50 45071405;\
    8038347311281 -51 45071403;845285281385 -47 45071401;9028059741577 -51 45071400;-314953520\
    343 -46 45071399;-2339858238811 -49 45071398;345610160727 -46 45071397;-2319812268841 -50 \
    45071395;135683525133 -46 45071394;-1803374068815 -50 45071393;-31668585047111 -51 4507137\
    5;12559119045761 -51 45071373;21490307088697 -51 45071371;11128994792749 -51 45071369;4811\
    431077543 -51 45071368;-747896374783 -51 45071367;6724258814521 -50 45071366;-92708628178\
    3 -48 45071365;-209632775215 -46 45071363;-2382565583945 -50 45071362;1090922639723 -47 45\
    071361;-4609359698129 -49 45071360;7941878703367 -50 45070767;8994131800343 -50 45070765;-\
    10272550138669 -51 45070703;-1280759363353 -48 45070701;4708062992031 -50 45070699;-430212\
    0472991 -51 45070639;634368573261 -50 45070637;31110518717573 -51 45070635;-5843531134411 \
    -51 45070633;-11967717262929 -51 45070605;3809378088577 -50 45070603;1983583363947 -50 450\
    70601;-4900116735225 -50 45070575;7958209199027 -51 45070573;-1687456561681 -47 45070571;-\
    461224920189 -47 45070569;283901693373 -46 45070568;4586799390207 -51 45070567;17906660942\
    899 -51 45070543;21833633477877 -51 45070541;-1677752894021 -49 45070539;-387752967377 -4\
    8 45070537;135080506309 -46 45070536;-4287176036515 -51 45070535;-763141673603 -49 4507053\
    4;9948310979515 -51 45070511;173876308345 -46 45070509;-8965568799813 -51 45070507;-167192\
    3943833 -51 45070505;2388201038621 -51 45070504;3243557511657 -51 45070503;11443673039889 \
    -51 45070502;4201922935219 -51 45070445;-1509770451843 -49 45070443;-974781282809 -48 4507\
    0441;-536735942045 -49 45070439;-9766723756445 -51 45070438;8315223694583 -51 45070437;-98\
    31538366961 -51 45070415;4827091436987 -50 45070413;-12982195992835 -51 45070411;720763814\
    1421 -51 45070409;-1028178217757 -47 45070408;-233885518057 -50 45070407;4758968131625 -5\
    1 45070406;-4062559059401 -51 45070405;1264682533451 -51 45070403;5722386404699 -51 450704\
    02;57337834079 -50 45070383;-5529483041533 -51 45070381;-13745088508637 -51 45070379;-1453\
    7846869477 -51 45070377;-3125404121501 -50 45070376;6891991838095 -51 45070375;-7432383127\
    9 -48 45070374;1570913730821 -50 45070373;840254410119 -48 45070371;-2454196889533 -50 450\
    70370;9998193994895 -51 45070369;2689567771799 -51 45069743;-3867510182833 -51 45069741;13\
    151331586943 -51 45069679;3862697669989 -51 45069677;-384204728729 -50 45069675;-665384596\
    7717 -51 45069615;-506984997357 -50 45069613;18309468335797 -51 45069611;-3504315413571 -4\
    8 45069609;1966088543543 -50 45069581;-9994070694823 -51 45069579;15204669026921 -51 45069\
    577;-1240055220415 -49 45069551;25845724370341 -51 45069549;14303927668611 -51 45069547;-6\
    846876648777 -51 45069545;-471304322083 -48 45069544;14883447944927 -51 45069543;247241579\
    4607 -51 45069519;4066260764813 -51 45069517"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 3413).take 366) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows).drop
        341).take 366 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.two 341 366 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 8188).take 236) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows).drop
        508).take 236 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 508 236
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 602
    (certificateNumeral% "150614077797771599836516367678845723113821122102567112804332597791544\
    2086508188982063642724855868771651724685170671233540157793491218367357664312254583043883\
    5878195200222269577028453656540371607384630741183994229741464202")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 3413).take 366)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 8188).take 236)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-301734106263 -50 45069515;-285647612\
    07 -51 45069513;-832773746081 -50 45069512;-13180050960181 -51 45069511;-1846905447429 -5\
    1 45069510;2431803480839 -51 45069487;-4396294593495 -51 45069485;-1042465529983 -51 45069\
    483;-2097281930179 -50 45069481;-2071194824803 -50 45069480;-2094739768745 -49 45069479;26\
    85173756435 -51 45069478;-233076176387 -47 45069421;-14364503977303 -51 45069419;-17136708\
    92831 -51 45069417;2985241376131 -49 45069415;375289106999 -49 45069414;-2339317000007 -5\
    0 45069413;-8655503588823 -51 45069391;-466683782359 -46 45069389;7759375002393 -50 450693\
    87;-10211084266961 -51 45069385;1642053028433 -50 45069384;-866571044613 -50 45069383;-740\
    9002571207 -51 45069382;4193465712723 -51 45069381;4587197049305 -51 45069379;169646755838\
    3 -49 45069378;-6193927005865 -51 45069327;547137509941 -50 45069325;2213822536879 -49 450\
    69323;-35867380688171 -51 45069321;5110209930513 -51 45069320;-261781715081 -50 45069319;-\
    252269296231 -47 45069318;-1481069766441 -49 45069317;-20859590451747 -51 45069315;8459311\
    724475 -51 45069314;4000335456265 -51 45069312;-6111234754179 -51 45068783;-1173626246791 \
    -51 45068719;4432599669147 -51 45068655;1348561099659 -48 45068653;182273596107 -45 450686\
    51;1161855223267 -47 45068591;-83682295965 -43 45068587;1188412629941 -49 45068559;-113517\
    5227651 -51 45068557;4955480361361 -50 45068555;17480016240287 -51 45068553;-1088827031820\
    1 -51 45068552;5434476495431 -51 45068527;10775805253741 -51 45068525;8735987659041 -51 45\
    068523;-2451495730743 -51 45068521;-8276674764245 -51 45068520;-3350674661219 -50 45068519\
    \x3b111082468239 -50 45068495;-307569737065 -46 45068493;-465620645409 -48 45068491;803123\
    8572259 -50 45068489;14560443879893 -51 45068488;1163466393823 -51 45068487;-895517482140\
    9 -50 45068486;1434572401155 -50 45068463;-1873573518473 -50 45068461;-93212924875 -47 450\
    68459;-8026496252613 -51 45068457;457018862431 -48 45068456;-6212728569921 -51 45068455;17\
    52549202569 -49 45068454;-467371988653 -50 45068399;-587660615615 -48 45068397;-1266045151\
    2053 -51 45068395;-11439301029025 -51 45068393;5377248453901 -51 45068392;-1791967864209 -\
    50 45068391;3917020465015 -51 45068390;-542288448739 -51 45068389;-195397050909 -49 450683\
    87;3318432523817 -50 45068367;-3723176655771 -51 45068365;-1758210375517 -51 45068363;-631\
    5293628005 -50 45068361;-6384596596387 -51 45068360;-9188218057479 -51 45068359;2229795821\
    7411 -51 45068358;-1935189177613 -51 45068357;-13853552409611 -51 45068355;775463108505 -4\
    9 45068354;32595222750327 -51 45067695;-148357464785 -48 45067693;-2385857539985 -51 45067\
    629;7186987373231 -51 45067567;9453795900901 -50 45067565;-10407122609709 -51 45067563;487\
    4713166705 -51 45067561;-12224665975225 -51 45067535;19994856469381 -51 45067533;561071449\
    3665 -51 45067531;5418482169933 -51 45067529;6460222802735 -51 45067528;9817005968525 -51 \
    45067501;-4170937555599 -51 45067497;3590730123489 -50 45067496;1049741660593 -50 45067471\
    \x3b-24542934107623 -51 45067469;-9174559226975 -51 45067467;4130054558935 -51 45067465;17\
    118928145935 -50 45067464;17919909063041 -51 45067463;-5230033613869 -51 45067462;-1396966\
    002811 -50 45067439;4782625384875 -50 45067437;21835640144171 -51 45067435;-621762876779 -\
    51 45067433;-2306162241961 -50 45067432;-7474017141653 -50 45067431;-1116640994735 -51 450\
    67430;-9458430369829 -51 45067375;-3094183374139 -48 45067373;-2572280808773 -49 45067371;\
    9439315876747 -51 45067369;246453057307 -48 45067368;-2416434718571 -50 45067367;455894238\
    577 -48 45067366;-1804546116665 -49 45067365;-3531359648573 -51 45067363;16180748897383 -5\
    1 45067311;-22970850948253 -51 45067309;135576225109 -51 45067307;877745017019 -51 4506730\
    5;1163322977083 -49 45067304;17734611415649 -51 45067303;-1609627631625 -48 45067302;-2235\
    527188925 -51 45067301;1564490688639 -50 45067299;8204471693199 -51 45067297;-110332131245\
    55 -51 45067279;-499171670319 -51 45067277;232549004713 -48 45067275;-18555206938551 -51 4\
    5067273;7708340207407 -51 45067272;9604688028389 -51 45067271;3378629278547 -50 45067270;3\
    309396560233 -50 45067269;11834717902739 -51 45067267;-3081410835983 -51 45067265;-6498948\
    691165 -50 45067264;-161210665701 -45 45065711;-745604829895 -49 45065647;10567033512407 -\
    51 45065583;6188372032273 -51 45065581;7808475020683 -51 45065579;-2109439464927 -48 45065\
    519;-2613249688329 -51 45065515;32773585369959 -51 45065487;-465865479953 -48 45065485;706\
    638788577 -50 45065483;41404163509 -48 45065481;1935899218747 -51 45065480;-6121952698905 \
    -49 45065455;-3227517364019 -50 45065453;8594940809345 -51 45065451;-3348092084041 -51 450\
    65449;15521021766861 -51 45065448;-4124061152621 -50 45065447;-1908938467523 -50 45065423;\
    4416336774821 -51 45065421;40047227530955 -51 45065419;8062630422573 -49 45065417;-4084519\
    7122023 -51 45065416;-12551485444147 -51 45065415;4390579158561 -51 45065414;229797946103\
    7 -50 45065391;-2460566101209 -50 45065389;878957657443 -51 45065387;-2087021552169 -50 45\
    065385;-4848299322243 -51 45065384;-2905625085835 -51 45065383;1747373924165 -50 45065382;\
    -22850779892087 -51 45065327;-3496564783749 -50 45065325;5326003985089 -51 45065323;168499\
    98522763 -51 45065321;-4001608477429 -51 45065320;11318751046973 -51 45065319;229883355471\
    65 -51 45065318;-9709195840043 -51 45065317;-4636405251519 -50 45065315;11230419060433 -5\
    1 45065231;-3467825184669 -51 45065229;-4121517108933 -51 45065227;4427355993911 -50 45065\
    225;3319790751935 -49 45065224;-20972205633649 -51 45065223;21708412362319 -51 45065222;89\
    27975986577 -51 45065221;-1285199339357 -49 45065219;856799436899 -49 45065216;-1769009060\
    107 -47 45062575;-12853287754363 -51 45062573;-7767451974351 -50 45062509;3356710074625 -5\
    0 45062507;-1106915085477 -49 45062415;65854038275 -50 45062413;595501321545 -49 45062411;\
    -389570756365 -45 45062409;-16215997245141 -51 45062408;-19722810072439 -51 45062351;-6153\
    760789165 -50 45062349;12045356932029 -50 45062347;-4637841384581 -50 45062345;-8284979531\
    631 -51 45062344;3399883330949 -51 45062343;10313410554917 -49 45062342;3422063062387 -51 \
    45062317;20600806477161 -51 45062315;20075994874915 -51 45062312;261685754951 -46 45062310\
    \x3b-7712435599563 -50 45062191;-10913527237763 -50 45062189;-23078841751327 -51 45062187;\
    -9946378202685 -51 45062185;-1961892097787 -48 45062184;-5865305973601 -51 45062183;112992\
    89952447 -51 45062182;1331309409275 -51 45062181;-2975613408873 -51 45062178;743606817451\
    1 -50 45062177;7920613274245 -51 44957167;-7300206595215 -50 44956975;-22216131870671 -51 \
    44956973;-19363844527259 -51 44956969;-5882771795507 -50 44956943;-1653514687181 -50 44956\
    941;93541199343 -47 44956939;-7143052091511 -51 44956937;18146005765669 -51 44956936;-3698\
    025315553 -51 44956879;-4019799688981 -50 44956873;-3831032041763 -50 44956872;-5314746521\
    717 -51 44956847;3315496299899 -49 44956841;4061642862237 -51 44956840;2272566961055 -49 4\
    4956838;817458227935 -50 44956815;13488703842249 -51 44956809;-1950564178965 -51 44956808;\
    -4681862776245 -51 44956806;2245518776183 -49 44956805;6401714117449 -51 44956804;51655035\
    07117 -50 44956751;-10069060196333 -50 44956749;-11537114566109 -51 44956747;1962162490154\
    5 -51 44956745;35970265063465 -51 44956744;14563137340349 -51 44956742;3945033851141 -51 4\
    4956741;11858814124877 -51 44956740;137802923371 -50 44956739;-18310290753417 -51 44956738\
    \x3b-15355562308401 -51 44956687;-4816494393289 -50 44956685;-3197253699129 -51 44956683;4\
    184130470931 -50 44956681;-1079393840701 -46 44956680;13150978772081 -50 44956678;16009687\
    99589 -48 44956677;-7244357144777 -50 44956676;3190986765105 -49 44956675;58129143308025 -\
    51 44956674;4955262333585 -51 44956673;-244997819549 -46 44956672;7594362061835 -50 449551\
    19;-9684272294261 -50 44955055;2828452104093 -49 44955053;-1093960160609 -50 44954991;-387\
    0047112793 -50 44954989;431003455411 -50 44954927;11602978966781 -51 44954925;-23395154425\
    5 -51 44954923;-5385317510025 -50 44954921;-955358553913 -50 44954895;-13230364591175 -50 \
    44954893;-23016124222473 -51 44954891;13420923608105 -51 44954889;40432050212283 -51 44954\
    888;1339732985937 -51 44954831;17152850143479 -50 44954829;-902179193435 -49 44954827;8317\
    397895153 -50 44954825;2082672993207 -47 44954824;1885829238271 -48 44954822;-285833592438\
    1 -50 44954799;-150291915577 -46 44954797;1151199808277 -49 44954795;4728087130939 -50 449\
    54793;-8728963410527 -51 44954792;-33914710950183 -51 44954790;7295083940199 -51 44954767;\
    1993225548005 -50 44954765;-10811521908113 -50 44954763;-883490557401 -47 44954761;5128624\
    7941 -44 44954760;-38810246420515 -51 44954758;-3045449528393 -50 44954757;17355660728553 \
    -51 44954756;349227089463 -50 44954735;6894895366477 -51 44954733;22197308142151 -51 44954\
    731;-35960289868891 -51 44954729;-15167065615529 -50 44954728;797666472051 -51 44954726;25\
    400658872881 -51 44954725;2889378395467 -50 44954724;5020652599003 -49 44954723;3890816247\
    677 -51 44954703;-1646315526161 -51 44954701;11227108946633 -51 44954699;-1994714224653 -5\
    1 44954697;4543023038657 -49 44954696;9109145605471 -50 44954694;-10628093913599 -49 44954\
    693;-1296619522897 -48 44954692;-507096020341 -47 44954691;-1838122414387 -49 44954690;238\
    40304432755 -51 44954639;937718388587 -48 44954637;2449047464775 -50 44954635;-17023322290\
    57 -51 44954633;6251823849035 -50 44954632;-8214189444613 -51 44954630;-881692543095 -47 4\
    4954629;-894912100545 -50 44954628;-562471318545 -50 44954627;-794452711179 -51 44954626;1\
    966522598021 -51 44954624;-1232562542751 -49 44947887;27971814038497 -51 44947885;-2942415\
    380035 -50 44947823;-2225664344685 -48 44947821;-13441110323131 -51 44947819;474884512336\
    5 -49 44947759;6996636299415 -49 44947757;-11089490957591 -50 44947755;24056713116845 -51 \
    44947753;-3832356756431 -51 44947725;1063464278905 -47 44947723;19851448295957 -51 4494772\
    1;2395349654851 -48 44947663;-11935034077823 -50 44947661;-3905822316615 -51 44947659;-171\
    2678381951 -47 44947657;-1554638047373 -51 44947656;19023365221677 -51 44947654;-240942408\
    8431 -49 44947631;-3971912320053 -51 44947629;-2202984927827 -51 44947627;17902849666637 -\
    51 44947625;15232273350021 -50 44947624;902621337391 -50 44947622;-2932197225669 -51 44947\
    599;16818230936979 -50 44947597;2285879265723 -50 44947595;3245061313447 -49 44947593;-112\
    23066221907 -51 44947592;-19593182777437 -51 44947590;-4345705755643 -51 44947589;21307613\
    315561 -51 44947588;7485874854025 -51 44947535;-3244966683017 -50 44947533;5172940703017 -\
    51 44947531;5743487856783 -51 44947529;-853005968419 -51 44947528;-8548047571205 -50 44947\
    526;-5720630048835 -51 44947525;-1499995019377 -49 44947524;-2164827094067 -51 44947522;-5\
    395726030725 -50 44947503;727305550933 -47 44947501;3585467012099 -51 44947499;88290293433\
    87 -51 44947497;-10143646455153 -51 44947496;41713002849 -48 44947494;2647885386993 -50 44\
    947493;-2726377651627 -51 44947492;-10010610941 -43 44947490;-6535543753943 -50 44947489;5\
    303863970113 -50 44940591;-21971286072791 -51 44940589;616058463093 -51 44940585;149008075\
    0523 -51 44940559;-17824339911721 -51 44940557;-7204679547229 -51 44940555;-1024513024536\
    3 -51 44940553;-1398946779447 -49 44940552;-4218522251009 -50 44940495;7072097268057 -50 4\
    4940489;-6287537546555 -50 44940488;-6748718104121 -50 44940486;554016890349 -49 44940463;\
    30146301306809 -51 44940457;-432914090061 -46 44940456;-14857634826413 -51 44940454;-45141\
    2985609 -49 44940367;-11253249100415 -51 44940365;2001102694073 -47 44940363;-208415626551\
    05 -51 44940361;-3332680713555 -49 44940360;-6243305843401 -50 44940358;-18669252694367 -5\
    1 44940357;-27164521148991 -51 44940355;7955768518951 -51 44940354;-5029486598951 -51 4494\
    0303;22989329565137 -51 44940301;418513013183 -47 44940299;-1661203416755 -49 44940297;224\
    7436588035 -48 44940296;-9516913861913 -51 44940294;-20755723733 -44 44940293;-15521176195\
    049 -50 44940291;-8231270453729 -50 44940290;-13230951054943 -51 44940289;-8745459278623 -\
    51 44940288;6830203255867 -50 44932527;5672579142945 -51 44932525;8010782496823 -51 449324\
    63;1361550306789 -47 44932461;18675558549035 -51 44932459;-14164078265485 -51 44932399;-20\
    621019704875 -51 44932397;-615046062891 -48 44932395;-5629036248927 -51 44932393;-37734962\
    34049 -51 44932365;1101908710831 -48 44932363;4601528686005 -49 44932361;6658081946533 -5\
    1 44932303;-537754072731 -50 44932301;-5682333268515 -51 44932299;-1268668142161 -51 44932\
    297;10841164754279 -51 44932296;53729780013 -43 44932294;8917421913083 -51 44932271;133772\
    45664379 -51 44932269;3433903051247 -51 44932267;-13009095364317 -51 44932265;-19198689161\
    85 -51 44932264;2529511509513 -51 44932262;-6233009187059 -50 44932175;7567639560647 -50 4\
    4932173;788697625861 -48 44932171;-330019609855 -48 44932169;-2113737129415 -48 44932168;-\
    4557661407583 -51 44932166;6353038093799 -49 44932165;25382710055 -44 44932162;95022782328\
    83 -50 44932143;18411127587643 -51 44932141;3394129711981 -49 44932139;-451357381689 -51 4\
    4932137;1428738603157 -51 44932136;-11962725620929 -51 44932134;6071637694373 -51 44932133\
    \x3b9594511776463 -51 44932130;1070087604049 -51 44932129;11144891633455 -51 44932111;6992\
    663206809 -50 44932109;-36245355136333 -51 44932107;-783003745829 -47 44932105;-1480726438\
    7897 -51 44932104;2370682449775 -48 44932102;-7380333672441 -50 44932101;7993635427533 -5\
    0 44932098;308073657763 -46 44932097;2417159832271 -51 44932096;-12850136486519 -51 448914\
    03;-15461571272405 -51 44891401;918523067827 -49 44891400;1855310389553 -49 44891304;50098\
    716519653 -51 44891149;-6082475363497 -50 44891147;10098902739139 -49 44891144;-5215221686\
    171 -51 44891141;2022691039629 -49 44891139;15685544333687 -51 44891137;-35322345716031 -5\
    1 44891136;2101923384009 -51 44875247;-21109110037049 -51 44875055;247590566857 -50 448750\
    23;-2371464008953 -50 44875021;-3618299232349 -51 44875019;-13266867470141 -51 44875017;-3\
    427781320351 -51 44875016;-5344019866561 -50 44874927;-1243595390311 -50 44874921;-1446014\
    162611 -49 44874920;-326223243067 -46 44874831;7007597959235 -50 44874829;4578119279241 -4\
    9 44874827;198289547027 -45 44874825;1919896293863 -51 44874824;-9784268277447 -51 4487482\
    1;-5926562418741 -51 44874819;-17149180640627 -51 44874818;-22881778099009 -51 44874767;28\
    59476854513 -51 44874765;-2178124761373 -49 44874763;3331992875351 -51 44874761;-601400596\
    8799 -50 44874760;4867587095115 -51 44874757;709361370177 -50 44874755"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 3779).take 341) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows).drop
        195).take 341 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 195 341 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 8424).take 171) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows).drop
        232).take 171 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 232 171
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 512
    (certificateNumeral% "992377138238268607896676772369755524237505004458248505306300078107443\
    804230125183135116057388674989777527533471359326224811877738814461269")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 3779).take 341)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 8424).take 171)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3111199768111 -51 44874754;291522137\
    4509 -50 44874753;10988306710139 -51 44874752;5592580891985 -51 43515311;72918770177693 -5\
    2 43515309;-3375916933095 -51 43515215;-60880681987633 -51 43515213;93981712062071 -52 435\
    15210;8327007165471 -50 43515119;-746886142143 -49 43515117;167027391151 -47 43515114;6106\
    0614053861 -52 43515112;-14106470527427 -51 43515111;3846366622483 -49 43515087;2631253283\
    4977 -51 43515085;4804120951967 -51 43515082;-30507132824543 -51 43515079;22025419178547 -\
    50 43515078;524876567179 -48 43515055;4979018914239 -51 43515053;3279675000985 -50 4351505\
    0;10078382562741 -51 43515047;-3925175403035 -48 43515046;90659298212565 -52 43515045;-336\
    0399011957 -51 43515023;7226329498765 -48 43515021;-11575522945983 -49 43515018;-175426043\
    91965 -51 43515015;1751391266463 -48 43515014;-4247803329695 -51 43515013;84060272529209 -\
    52 43515012;2457216263625 -49 43514959;-2740740215641 -48 43514957;1879306213789 -49 43514\
    954;-20004991230955 -51 43514952;719676979193 -48 43514951;-32906225323113 -51 43514950;-1\
    4637299635651 -51 43514949;-3399286934093 -49 43514948;230650198501 -44 43514947;-45481272\
    81849 -50 43514946;-1210278122001 -48 43514927;2130846504199 -50 43514925;-16862139529699 \
    -51 43514922;-11301192067099 -50 43514919;15436960582707 -51 43514918;1709888150011 -51 43\
    514917;-299990594733 -45 43514916;3892961432735 -50 43514914;66768849603091 -52 43514913;1\
    565050226001 -49 43514895;18544310268667 -51 43514893;4312693839501 -50 43514890;260645905\
    941 -47 43514887;9086991547767 -50 43514886;1423440655043 -50 43514885;3027425082635 -48 4\
    3514884;-14711754810587 -51 43514882;-13513277530249 -50 43514881;43771251392321 -52 43514\
    880;-547640727187 -48 43507119;399952090571 -44 43507117;-2672085216599 -49 43506863;-6636\
    79186659 -47 43506861;10890928316253 -51 43506858;1165512432533 -48 43506853;569608281646\
    7 -51 43506831;16620734369433 -51 43506829;-41060853102975 -51 43506826;11969651514335 -5\
    1 43506824;1389796695487 -49 43506821;15183714276015 -50 43506820;-44969130000827 -51 4350\
    6767;-3321764204469 -48 43506765;3820609027361 -48 43506762;-6743145465555 -49 43506760;-4\
    00666643615 -51 43506758;-3282582225437 -51 43506757;39505582363557 -51 43506756;129256952\
    70289 -50 43506754;-6028158550889 -49 43506735;-14461186089125 -51 43506733;-636796957160\
    5 -50 43506730;-41467071206755 -51 43506728;3491006640541 -50 43506727;3758410471745 -48 4\
    3506726;19209889310463 -51 43506725;-4267378764847 -50 43506724;18242247449629 -50 4350672\
    2;-1276213667155 -51 43506721;-3614270027393 -49 43506701;1555533603095 -48 43506693;11236\
    829703403 -50 43506692;8664324905121 -50 43506690;8249443333185 -51 43506689;369254754438\
    3 -49 43506688;48980087214029 -51 43441647;-2627712318025 -49 43441487;54217069384895 -52 \
    43441482;1263772351607 -50 43441423;2256327089169 -50 43441418;34803935752801 -51 43441416\
    \x3b21862895338859 -51 43441391;-1340443911579 -49 43441386;-10997838672695 -50 43441384;5\
    8055028826119 -52 43441383;-5033324282483 -51 43441327;-16831730845645 -51 43441322;-51139\
    2404615 -48 43441320;3679109275717 -49 43441319;72372952799365 -52 43441317;-206954089002\
    3 -50 43441231;-280352911869 -48 43441226;-593840819027 -48 43441224;5907117667493 -51 434\
    41223;-2924115732377 -50 43441221;13265928865977 -50 43441218;-4830945593229 -51 43441199;\
    -627767420251 -50 43441194;52751186681 -49 43441192;-8452458550507 -51 43441191;-110260759\
    72731 -51 43441189;22287630131701 -50 43441188;1518588432173 -51 43441186;-23776314427705 \
    -50 43441167;5656960228021 -50 43441162;3901245945667 -50 43441160;-9666834719951 -50 4344\
    1159;-8209263431005 -51 43441157;-2169128417309 -49 43441154;12462789516985 -51 43441153;8\
    4308491627503 -52 43441152;-707955793941 -47 43253167;7923029171693 -50 43253165;-15576391\
    14725 -50 43253069;7136126405763 -50 43253066;12160578866121 -50 43252943;-5792045780183 -\
    51 43252941;5642828037097 -48 43252938;22782474233995 -51 43252935;-1373898048455 -51 4325\
    2934;4543923039601 -51 43252909;374046599157 -50 43252906;-3000578509035 -48 43252902;-469\
    9025602743 -49 43252901;15556339125391 -51 43252847;-5507927602261 -49 43252845;-525507072\
    453 -47 43252842;3565348277517 -50 43252839;-1015162190763 -49 43252838;-1755120018019 -4\
    8 43252837;8511294460029 -51 43252836;10090211802119 -50 43252835;4213404190237 -51 432527\
    83;-8739075723725 -50 43252781;-1265682220339 -51 43252778;26892519859761 -51 43252775;-88\
    82590630193 -50 43252774;-2219565522889 -49 43252773;-14016389357869 -51 43252772;15069129\
    160093 -51 43252771;1188228264889 -47 43252770;1142161791109 -51 43252769;-34450397505983 \
    -51 43252749;4144839738383 -51 43252746;-7141291356321 -49 43252742;-9454736350349 -50 432\
    52741;13910322205353 -50 43252739;-13276189542765 -51 43252737;-4837073049357 -49 43252736\
    \x3b15196049167247 -51 43249069;9086019479697 -50 43248973;1994583388939 -51 43248970;-385\
    9833958695 -49 43248877;-89427371041 -48 43248874;-7799381720235 -51 43248845;397960663481\
    15 -51 43248842;-5476655736595 -50 43248839;-2435198691927 -51 43248838;-622076428969 -48 \
    43248813;1272001501121 -49 43248810;6111578903447 -51 43248807;-3185687159677 -50 43248806\
    \x3b6624879041583 -51 43248805;-17411148576879 -51 43248781;-11673009849045 -50 43248778;-\
    331991382037 -49 43248775;-1794509209291 -48 43248774;4878309675479 -50 43248773;-51620529\
    1535 -48 43248772;-658133134461 -51 43248749;-8134538650791 -51 43248746;-520509709021 -5\
    0 43248743;-185617447619 -45 43248742;-12516268292901 -51 43248741;10185451608341 -51 4324\
    8740;4169548874555 -49 43248685;-9935124713467 -51 43248682;-476986955847 -49 43248679;129\
    4555193749 -50 43248678;15617725305257 -51 43248677;-3829278755351 -50 43248676;-442430853\
    4333 -50 43248675;2852336267999 -51 43248673;-7617381711091 -49 43248653;7282459528107 -5\
    0 43248650;2540608047751 -50 43248647;12074268388079 -50 43248646;-1021204097975 -51 43248\
    645;9050818297851 -51 43248644;-11206813916507 -51 43248643;1591278209521 -51 43248641;103\
    79348333045 -51 43248640;2645674014045 -49 43236847;-3848401564533 -49 43236783;-186355622\
    1497 -49 43236687;-1697427742401 -49 43236685;-6976364922031 -50 43236591;-456098723621 -4\
    9 43236589;2602781959559 -50 43236586;4192388578441 -48 43236583;-2139574557869 -47 432365\
    59;-204296787675 -51 43236557;7762373137779 -51 43236554;3123787193819 -49 43236551;862604\
    9579105 -51 43236550;842396263403 -49 43236527;7872408400959 -50 43236525;-30008419569797 \
    -51 43236519;86913599753 -47 43236518;-10932205422203 -51 43236463;388390254195 -48 432364\
    61;-3955210522439 -49 43236458;-91645126512561 -51 43236455;-28593141450349 -51 43236454;7\
    160017892087 -50 43236453;5581210680125 -50 43236451;15476876810667 -51 43236431;-36159518\
    633 -45 43236429;83503048057 -46 43236426;-1268153179689 -47 43236423;-9865864003651 -50 4\
    3236422;1293993109885 -48 43236421;5965605152321 -49 43236419;7318129184121 -50 43236418;-\
    14849412488733 -51 43236399;4971004326571 -49 43236397;-5104767992583 -51 43236394;-825900\
    0828417 -48 43236391;-2931576283483 -48 43236390;-1997166609599 -49 43236389;464641311905\
    7 -50 43236387;-329007048207 -51 43236386;494101226861 -50 43236385;-24809613512939 -51 43\
    236367;3036205276391 -51 43236365;6672938126173 -50 43236362;15625157433917 -50 43236359;3\
    856026396491 -50 43236358;-13382030008407 -51 43236357;-4914530543259 -50 43236355;4614082\
    708119 -50 43236354;-18344734615 -45 43236353;9875103359951 -50 43236352;584522062635 -48 \
    43121997;71381792420391 -52 43121994;17115352265687 -51 43121866;20095349130331 -51 431218\
    62;-5927808779573 -50 43121805;-1423432461503 -50 43121802;-8057897140093 -51 43121798;-81\
    34553794327 -51 43121797;46249274056425 -52 43121796;-18710523166783 -51 43121738;-1060624\
    5181695 -51 43121734;-187742147639 -48 43121732;4150158827167 -49 43121731;-1673678980783\
    7 -51 43121677;124176812937 -51 43121674;-1601616237701 -48 43121670;4530987587853 -51 431\
    21669;-7521073500175 -51 43121668;-5719344213123 -51 43121666;-3002980151231 -50 43121665;\
    58760088345743 -51 43121664;10786470435963 -51 42974639;-13626886485301 -51 42974637;-8454\
    723101373 -50 42974511;1835406697599 -47 42974509;-4833867561909 -50 42974505;236307590410\
    9 -50 42974447;4746871183093 -51 42974445;2358412824073 -50 42974441;7920158362899 -51 429\
    74440;3246353199459 -50 42974439;19321916592421 -51 42974415;-9262071058145 -50 42974413;-\
    391197622913 -50 42974409;1116052331847 -48 42974407;-9815559573889 -51 42974406;209444353\
    13569 -51 42974383;9154701136011 -51 42974381;15765256339525 -51 42974377;-32060852951541 \
    -51 42974375;2392612757459 -51 42974374;-798983852409 -50 42974287;4709636140521 -49 42974\
    285;-642162519769 -47 42974281;767609884983 -49 42974280;263891834083 -48 42974279;1877948\
    2705239 -51 42974278;-4076262707981 -50 42974277;-3236155646861 -50 42974275;89686384131 -\
    46 42974274;19507489134111 -51 42974255;13059851215893 -51 42974253;538833311071 -47 42974\
    249;-3244445673927 -49 42974247;-3810252884973 -48 42974246;5257975758043 -50 42974245;-45\
    25546271315 -50 42974242;281592689051 -51 42974241;-6808066109125 -49 42974223;11064600368\
    399 -50 42974221;13697782949295 -51 42974217;-4878436552061 -50 42974215;25169022275575 -5\
    0 42974214;-13958030532055 -51 42974213;-67887953127 -43 42974210;-4293530798343 -51 42974\
    209;-770369541677 -51 42974208;-15725664409505 -51 42966447;438657777189 -47 42966445;4323\
    945702283 -48 42966287;-18328758186915 -51 42966285;882830710413 -50 42966281;86035524215\
    1 -48 42966280;-2853914338653 -48 42966223;-15258068258725 -51 42966221;1089879642425 -48 \
    42966217;-47300027472353 -51 42966216;3335035523831 -51 42966215;1731090117963 -49 4296621\
    4;12938218704693 -50 42966189;-3628614952589 -48 42966184;-14148917772661 -51 42966182;166\
    00134153887 -51 42966063;8829698133729 -51 42966061;-1521047874009 -49 42966057;-217985445\
    81659 -51 42966056;2603416326625 -50 42966055;12351029967867 -51 42966054;16597627810269 -\
    51 42966053;-9296240458595 -51 42966050;-9753302356187 -51 42966049;15826741158219 -51 429\
    66029;17524444708763 -51 42966024;-7971992754159 -49 42966022;38776911265 -48 42966021;-54\
    49818148965 -51 42966017;-4456545798921 -51 42966016;3458933937629 -51 41680271;-896479357\
    4207 -51 41680268;889313151265 -51 41680236;24041520308075 -51 41680172;-285954067661 -48 \
    41680171;-317084240751 -51 41680170;-389854660643 -49 41680169;-4886435876755 -51 41680079\
    \x3b14827534251139 -50 41680076;-598289724873 -51 41680075;5152248477899 -49 41680073;-235\
    30212915881 -51 41680071;652724669223 -47 41680070;-1467344951533 -47 41680012;-5995093828\
    897 -50 41680011;5366838627941 -50 41680010;-4510846648609 -51 41680009;-252477584337 -48 \
    41680006;-2128321656145 -51 41680005;1352868382947 -48 41680004;-2432837026457 -49 4167998\
    0;13972523369205 -51 41679979;21239562702493 -51 41679977;-939588804253 -48 41679974;-2132\
    30370275 -49 41679972;-16472762379875 -51 41679971;23286785960579 -51 41679919;38960204781\
    9 -48 41679916;-8205300957323 -51 41679915;-27799059334591 -50 41679913;-24592727905321 -5\
    1 41679911;18491838365573 -51 41679910;-42732990462827 -51 41679908;8943576204529 -50 4167\
    9907;-3856490232989 -50 41679906;2236045336329 -49 41679905;24502256224849 -51 41679884;-1\
    246264037425 -50 41679883;-2314680666147 -47 41679881;-10461467699123 -51 41679878;1792852\
    992181 -47 41679876;-1940746637915 -51 41679875;-4116650907947 -49 41679873;-364241810237\
    9 -50 41679872;-12150491719531 -51 41676143;-21219304709433 -51 41676140;-391166483143 -4\
    7 41676139;36885346721043 -51 41675919;37758479252737 -51 41675916;-17032481076485 -51 416\
    75915;41443413085215 -51 41675914;17472348095367 -51 41675913;-1084265386217 -51 41675909;\
    -1454488501717 -51 41675908;8708602960865 -51 41675887;13080868098955 -51 41675884;1544393\
    9770143 -51 41675883;-1927236849553 -50 41675881;1160044484917 -51 41675879;-2083566375765\
    1 -51 41675876;-10997721916715 -51 41675875;-7800146274541 -50 41675823;24481742676679 -5\
    1 41675820;-1544184304189 -46 41675819;-18227617127789 -50 41675817;-1907272737611 -47 416\
    75815;-21074839533195 -51 41675814;88275654532567 -51 41675812;629762763947 -46 41675811;2\
    216749668965 -47 41675809;10091849359689 -51 41675791;-4870737139233 -49 41675787;86582689\
    4415 -48 41675780;1608137758199 -50 41675779;-23172312816311 -51 41675777;7776633714649 -5\
    1 41675776;3288488228653 -50 41549167;-6395224090023 -51 41549164;-1558258478265 -49 41549\
    163;-2775875591301 -49 41549103;9626766250557 -49 41549099;3769293964335 -49 41549098;-149\
    5859340583 -48 41549097;20139072217987 -51 41549007;32177455830399 -51 41549003;-184308588\
    1817 -49 41549001;-1144602824219 -48 41548998;-3427474777413 -50 41548943;-18018574263125 \
    -50 41548939;-11637529374731 -51 41548938;-32677279136879 -51 41548937;10855114656853 -51 \
    41548934;4087456722755 -50 41548933;12819550985199 -51 41548932;3869951790343 -51 41548879\
    \x3b8253623995033 -51 41548876;2058819943253 -50 41548875;-23912917064043 -51 41548873;602\
    5260081881 -50 41548870;1779775218531 -51 41548868;255505831947 -50 41548867;-47985831816\
    5 -48 41548866;-14656945689037 -51 41548847;34065086929799 -51 41548843;-457549354079 -48 \
    41548841;43518935701017 -51 41548838;-2227531520687 -47 41548836;3240677208315 -51 4154883\
    4;-12681922310999 -51 41548833;-388520437865 -49 41548815;19371018898125 -51 41548811;-139\
    79950691215 -51 41548809;-36419347266993 -51 41548806;-8239016619297 -51 41548804;-1465643\
    138171 -50 41548802;-10257435731161 -51 41548801;-25826493012455 -51 41548800;12193587059 \
    -49 41540975;3385673828537 -48 41540972;-4989578248303 -51 41540971;16376220614889 -51 415\
    40911;-2009041080873 -51 41540908;668279808107 -49 41540907;8906496378979 -51 41540906;-99\
    12344620511 -51 41540905;-154558609155 -45 41540815;12669368498507 -50 41540812;1232362780\
    9939 -50 41540811;2917168542939 -49 41540809;-4043183254075 -51 41540806;-6073643882385 -5\
    1 41540751;3053012466471 -51 41540748;14829348145433 -50 41540747;13517336084629 -50 41540\
    746;-6676288785393 -50 41540745;27848841693461 -51 41540742;1156914792743 -49 41540741;-17\
    794998834479 -51 41540740;4168146584447 -49 41540687;7196352485487 -51 41540684;-128999516\
    13859 -51 41540683;-770043746107 -48 41540681;-24618218163831 -51 41540678;-1862832219775 \
    -50 41540676;-25403325662689 -51 41540674;13888166291231 -51 41540655;-1009646923087 -51 4\
    1540652;-27532373528305 -51 41540651;-22506695443685 -51 41540649;201142703965 -47 4154064\
    6;279593249901 -46 41540644"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 4120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows).drop
        24).take 512 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 24 512
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 8595).take 285) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows).drop
        403).take 285 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.two 403 285 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 797
    (certificateNumeral% "119407317725931806437411687069298011883756456651717905421381348589811\
    2198047552701520929686239762811867742280674956193721653724075533352147213164429394965229\
    6103642698606159086513289309165236354716870544961467666143498642352325480950539832014832\
    1082543153857012900603427774333756862625379793839661116925061760")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 4120).take 512)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 8595).take 285)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1383871092203 -47 41540642;-290661643\
    1235 -51 41540641;-1454555602573 -50 41540623;-2628771199193 -51 41540620;-4394750626747 -\
    51 41540619;9004040532971 -49 41540617;-15126162066291 -50 41540614;14101563224451 -50 415\
    40612;-9492709146733 -51 41540610;13228099395527 -51 41540609;2587620924179 -51 41540608;2\
    1621853085623 -51 40885647;-8219999409359 -51 40885644;-9055093803757 -50 40885612;-137867\
    95653545 -51 40885548;-677646205281 -47 40885547;-2502280655103 -50 40885545;2009998031391\
    1 -51 40885516;582192122561 -48 40885515;-4002871518915 -51 40885513;-8072850312377 -51 40\
    885512;328170994149 -46 40885455;571368077721 -46 40885452;-2380383548011 -51 40885451;-48\
    9003813191 -48 40885449;4762575835643 -49 40885448;12902163435703 -51 40885447;62707187426\
    3 -48 40885446;2745591845957 -51 40885420;122675323813 -49 40885419;-21264094197751 -51 40\
    885417;100104572253 -50 40885416;-22121792419743 -51 40885414;13460329083517 -50 40885388;\
    -2390079377097 -51 40885387;8279111749159 -50 40885385;11579404083403 -51 40885384;-154442\
    8528707 -51 40885382;-6447804275889 -50 40885381;-9349564479795 -50 40885380;102272313260\
    3 -48 40885295;20499435268869 -51 40885292;3199011277587 -51 40885291;6220323065819 -51 40\
    885289;4143920007393 -51 40885288;7869701742071 -51 40885287;2735673362663 -50 40885286;34\
    20387578849 -49 40885285;-4690626117841 -50 40885284;-5760658144777 -50 40885282;587589905\
    1453 -50 40885281;-3810454901707 -49 40885260;3322684251 -42 40885259;-7224642503891 -51 4\
    0885257;-3336341231231 -50 40885256;-32466784182169 -50 40885254;-7027531261187 -50 408852\
    53;-3096784085595 -50 40885252;-7778738185019 -50 40885249;-157972732087 -44 40885248;8097\
    148700803 -50 40881519;-2158500349197 -50 40881516;-3954602497145 -49 40881515;12161485372\
    523 -51 40881455;3355351406395 -49 40881451;-6050349242089 -50 40881449;-2866210217477 -5\
    0 40881391;-7913735447283 -51 40881388;-779408659061 -49 40881387;-12934861574765 -50 4088\
    1385;-3852613291653 -50 40881384;-2337603345781 -51 40881383;13138186435887 -51 40881359;1\
    1709903596681 -51 40881355;15123367241555 -50 40881353;2248342052275 -50 40881351;40006889\
    50931 -50 40881350;1771950923179 -50 40881327;-3890213855459 -51 40881323;-14078873096609 \
    -51 40881321;-11151261713353 -51 40881319;-17803673207349 -51 40881318;13980017238677 -51 \
    40881295;-21770908914045 -51 40881291;13685258079533 -51 40881289;7744955115795 -50 408812\
    87;-6650790618469 -51 40881286;-8266201895891 -51 40881285;-6134007376411 -51 40881284;985\
    752955009 -49 40881199;13053787237085 -50 40881195;-766667684297 -50 40881193;64431948556\
    3 -49 40881191;-12820409079335 -50 40881190;3309183275647 -50 40881189;-13541430123043 -5\
    1 40881188;4795599453917 -51 40881185;-6501301931935 -49 40881167;14650651485847 -50 40881\
    163;-1662979202383 -50 40881161;-7841419181185 -51 40881159;19191966241733 -51 40881158;-1\
    0175341848267 -51 40881157;-23758591941157 -51 40881156;-11739695681625 -50 40881153;-3449\
    57505003 -51 40881152;194014671143 -49 40631695;2815959658019 -50 40631692;1027773419689 -\
    51 40631660;-4712284599969 -48 40631596;-11841192055689 -51 40631595;-1819994153201 -50 40\
    631593;-21889278366461 -51 40631503;-11996345222479 -51 40631500;-1864365130877 -49 406314\
    99;-6073198101499 -49 40631497;-3131682474571 -50 40631495;-2501612695495 -50 40631494;693\
    7814251421 -51 40631468;-1061106522883 -48 40631467;8438183596937 -51 40631465;47537142922\
    97 -50 40631462;13243673299891 -51 40631436;94256266627 -44 40631435;2679454254517 -50 406\
    31433;19288366619991 -51 40631430;-6807047275713 -50 40631429;8674201416263 -50 40631428;4\
    115102816723 -51 40631404;-7784553010983 -51 40631403;1907867120103 -49 40631401;-27882217\
    65117 -50 40631398;-6520429444641 -51 40631397;-4376082693763 -48 40631396;-410643136943 -\
    46 40631395;-1148062884843 -47 40631343;-4802461752131 -51 40631340;583218912577 -51 40631\
    339;12533323926755 -51 40631337;6862510504059 -49 40631335;73103378277 -47 40631334;639686\
    4948315 -51 40631333;-3513718601777 -49 40631332;-127739063829 -50 40631331;-1109604973123\
    7 -51 40631330;6287472039955 -51 40631329;-2852894987749 -51 40631308;24436938306093 -51 4\
    0631307;-11568304919391 -51 40631305;-7564085177423 -51 40631302;5085891415295 -50 4063130\
    1;-3689640681081 -51 40631300;22407101533767 -51 40631299;-2963598037507 -49 40631297;-188\
    5283467579 -48 40631296;-1283053811041 -49 40627599;-51524099525 -43 40627596;-13309837200\
    759 -51 40627567;-4779616863419 -50 40627564;-637904740703 -48 40627563;-16934840834829 -5\
    0 40627503;-2897936801727 -49 40627500;-43576608254257 -51 40627499;-185335171039 -51 4062\
    7497;1715061205619 -50 40627439;13886153776483 -51 40627436;-13743826640791 -51 40627435;-\
    7041529263905 -50 40627433;1078654185721 -49 40627431;-2136326870051 -51 40627407;-1637000\
    8049347 -50 40627404;-8655120298695 -50 40627403;-2161292439995 -48 40627401;-165309550276\
    45 -50 40627399;33836188498235 -51 40627398;8578219631167 -50 40627375;2040617581919 -47 4\
    0627372;16067308472345 -50 40627371;-3052206199939 -50 40627369;-4707313583465 -50 4062736\
    7;28491229843953 -51 40627366;757391540839 -48 40627343;-24789155488671 -51 40627340;-5918\
    350129093 -51 40627339;1624751231581 -49 40627337;-21133312941407 -51 40627335;-2246053528\
    293 -49 40627334;-1902217476553 -49 40627333;-112129426313 -48 40627332;984372416797 -50 4\
    0627311;2926254845011 -50 40627308;6220377541337 -50 40627307;-492165691039 -46 40627305;-\
    9992607910407 -51 40627303;28128262378653 -51 40627302;-12397210660829 -51 40627301;-29617\
    07142251 -49 40627300;1467205053033 -51 40627299;-4117950957377 -49 40627247;411025080024\
    1 -51 40627244;-6826928898697 -51 40627243;4682000486311 -48 40627241;-27412898589707 -51 \
    40627239;9452170362829 -51 40627238;-2389643299777 -51 40627237;10573244494425 -51 4062723\
    6;18167550989337 -51 40627235;-1374864385597 -51 40627233;24433962240817 -51 40627215;-143\
    81802666097 -51 40627212;7737062272087 -51 40627211;-12895209274593 -51 40627209;355526644\
    761 -51 40627207;-34784019759755 -51 40627206;8970133237385 -50 40627205;48842122132785 -5\
    1 40627204;-200711522791 -45 40627203;232697205423 -44 40627201;21823161901351 -51 4062720\
    0;970200444177 -50 40626671;20497844292945 -51 40626575;23803050803133 -51 40626572;-12139\
    49483157 -51 40626543;10706946420795 -51 40626540;2500049085475 -50 40626539;182969942759 \
    -47 40626479;2341509753433 -48 40626476;-2066362585001 -51 40626475;1627551748239 -51 4062\
    6415;1280543591791 -48 40626412;3850599582455 -50 40626411;-3495893941 -49 40626409;-19407\
    04070623 -50 40626407;-8093790321397 -50 40626383;-4762538560721 -48 40626380;-18811172790\
    09 -49 40626379;-6473877459121 -51 40626377;1600855890145 -51 40626375;6176690054103 -51 4\
    0626374;-1380091348071 -51 40626351;1979385779331 -50 40626348;-2032423824583 -51 40626347\
    \x3b493088361831 -51 40626345;510689378715 -51 40626343;386033643989 -47 40626342;-1241405\
    9913175 -51 40626319;-134781395981 -47 40626316;134154970453 -46 40626315;533790175761 -4\
    9 40626311;2013511170199 -51 40626310;2402684469881 -51 40626309;134107130999 -51 40626287\
    \x3b-4923136461323 -51 40626284;860125049895 -49 40626283;3673876205777 -50 40626281;80319\
    1119121 -49 40626279;-11272796528283 -51 40626278;8256149644383 -51 40626277;653263903 -4\
    0 40626276;-5887336198175 -51 40626275;-464955243429 -48 40626223;-20053421284935 -51 4062\
    6220;-3708612215219 -50 40626219;-7227480158537 -51 40626217;15315050842923 -51 40626215;1\
    11948520477 -48 40626214;-2698673010785 -51 40626213;6723422667299 -51 40626212;-185021321\
    77819 -51 40626211;6191745505839 -50 40626209;2788160787401 -51 40619503;-23655627020287 -\
    51 40619407;-21530721711 -48 40619404;-33532530106297 -51 40619375;4749796051815 -50 40619\
    372;4610503964981 -51 40619371;14423933990361 -51 40619311;-3615968455511 -51 40619308;350\
    5002020779 -51 40619307;5163771073103 -51 40619305;-15096259048315 -51 40619247;-110174039\
    121 -49 40619244;-13677389827525 -51 40619243;11708311606347 -50 40619241;-1425146962321 -\
    50 40619239;-13227000171531 -51 40619215;-715663261097 -51 40619212;-33751547876131 -51 40\
    619211;5495785268449 -50 40619209;3065462855555 -50 40619207;-4118978960977 -50 40619206;3\
    051683293205 -51 40619183;7375281282105 -50 40619180;8191753549091 -50 40619179;-181745420\
    73867 -51 40619177;325629325451 -47 40619175;12192275480547 -50 40619174;-5573212549053 -4\
    9 40619151;-1182818628965 -47 40619148;61644850443 -47 40619147;-10411111087093 -50 406191\
    45;-5021421022183 -50 40619143;-5114729497167 -49 40619142;1776266948347 -50 40619141;9316\
    48829489 -50 40619140;4830025421 -40 40619055;4026036607899 -49 40619052;10033365487877 -5\
    1 40619051;-3668587321733 -50 40619049;4945723040975 -51 40619047;21437913609121 -51 40619\
    046;-2758223771291 -49 40619045;4273273314059 -51 40619044;-6170292041489 -51 40619041;-94\
    4344262871 -51 40619023;1410787089191 -47 40619020;939098737775 -47 40619019;405696723027\
    1 -49 40619017;-558054030375 -51 40619015;-8970507994707 -49 40619014;-1424644152853 -49 4\
    0619013;6349009802895 -51 40619012;13164058736881 -51 40619009;10581865197811 -50 40619008\
    \x3b5130944876425 -51 40610287;5600702205023 -51 40610159;-6042704840197 -50 40610156;1199\
    5625773131 -50 40610155;281081865441 -50 40609967;-1179538024359 -50 40609964;-48999770789\
    5 -50 40609963;6351146825285 -51 40609961;-2895639975441 -51 40609903;4507296982085 -50 40\
    609900;-14770098802875 -50 40609899;-52473875011 -47 40609897;2337620683549 -51 40609895;-\
    922845182017 -47 40609893;-567210903773 -47 40609891;-9925937132585 -51 40609839;403038210\
    7877 -51 40609836;-7259488298063 -51 40609835;2314997343533 -50 40609833;3031711430585 -4\
    8 40609831;2125236792573 -48 40609830;-1681535240617 -51 40609829;32080288097989 -51 40609\
    827;34113685215 -47 40609825;2553671994589 -50 40500591;-61152472497 -44 40500588;-1106777\
    390377 -49 40500587;-3873091083561 -51 40500527;3607814745215 -49 40500523;-659388491621 -\
    51 40500521;8530763505305 -51 40500431;-14737110316475 -51 40500427;-390538496679 -45 4050\
    0425;-1819082066767 -47 40500422;28064783769 -48 40500399;342101186063 -49 40500395;101202\
    04975229 -51 40500393;-3317867071549 -51 40500390;4242449852817 -51 40500367;-127464410354\
    91 -51 40500363;-4630650000717 -50 40500361;17262927814291 -51 40500358;-288114433219 -50 \
    40500357;-514578582605 -51 40500356;-10784657136717 -51 40500303;725399716537 -50 40500300\
    \x3b86588627529 -46 40500299;-202781450145 -49 40500297;16257217105787 -51 40500294;374753\
    4576359 -50 40500293;-4843794858367 -49 40500292;1030285168135 -51 40500291;-573445397926\
    3 -51 40500290;-2655836223975 -50 40500271;-7847055611849 -51 40500267;7464338853621 -51 4\
    0500265;29946951424339 -51 40500262;-2913005254607 -48 40500261;-10084740238555 -50 405002\
    60;1799384786369 -47 40500258;15029423305931 -51 40500257;1777673391181 -49 40500239;-1310\
    5194106673 -51 40500235;-23346553086051 -51 40500233;14647231794453 -51 40500230;-67219251\
    17585 -51 40500229;-2615983802475 -49 40500228;-3475044463865 -51 40500226;-4239411309381 \
    -50 40500225;-581710901263 -51 40500224;-4568089923771 -49 40492527;-5250703017083 -51 404\
    92431;1846596420869 -51 40492428;-11352981574083 -50 40492399;-5362358941853 -51 40492396;\
    10888248061 -48 40492395;-15741037033503 -51 40492335;113527941691 -49 40492332;-793600280\
    837 -48 40492331;-585979455279 -49 40492329;-10708191533711 -50 40492239;18266295392053 -5\
    1 40492236;-12102040215161 -51 40492235;20435999997439 -51 40492233;2903425098519 -50 4049\
    2230;-13481847918941 -51 40492207;-2887686763007 -49 40492204;19109591234771 -51 40492203;\
    -2788124676057 -50 40492201;5159599398077 -49 40492198;34330712992779 -51 40492175;-443803\
    235003 -51 40492172;13742464050493 -51 40492171;-27237880914555 -51 40492169;-889713975735\
    3 -50 40492166;297475985379 -50 40492165;6335700381811 -51 40492164;-7075190909767 -50 404\
    92111;7893332462443 -50 40492108;15530405011259 -50 40492107;2513235948825 -49 40492105;11\
    26573998959 -51 40492102;6820736754439 -50 40492101;-121759120807 -49 40492100;-3980281474\
    359 -50 40492098;12468432490101 -51 40492079;-7459539329783 -50 40492076;1372826668677 -4\
    7 40492075;-14191150969679 -50 40492073;20922749946105 -51 40492070;4515262363927 -51 4049\
    2069;2579798050393 -51 40492068;9725325744393 -50 40492066;14513272205375 -51 40492065;179\
    50275909867 -51 40492047;-1831077275087 -48 40492044;-3556547459545 -51 40492043;-92859078\
    1069 -50 40492041;-16116797665857 -51 40492038;-3237099969103 -48 40492037;4137696220295 -\
    51 40492036;19083026486261 -51 40492034;34820800530307 -51 40492033;4828581008945 -50 4049\
    2032;18528655013919 -51 40476143;-23051674856365 -51 40476047;4468930442113 -49 40476044;1\
    987871002689 -50 40476015;-20167487730541 -51 40476012;-10694945793875 -51 40476011;-57379\
    4500621 -47 40475951;6569316982737 -50 40475948;-522265165643 -51 40475947;25191373907871 \
    -51 40475855;-159918444525 -50 40475852;-11798614226633 -50 40475851;-171337057379 -45 404\
    75849;1432101843441 -51 40475846;-12333813232181 -51 40475823;-1921716958883 -49 40475820;\
    949191994679 -50 40475819;223248391959 -48 40475817;-15746719660221 -50 40475814;-47500256\
    34013 -51 40475727;-5253197737697 -48 40475724;1140010148735 -51 40475723;-121858439909 -4\
    8 40475721;3921374332837 -51 40475718;1398935233261 -48 40475717;14635943334695 -51 404757\
    14;-1364856900445 -49 40475695;-4915275364679 -51 40475692;-6998612870277 -51 40475691;453\
    7278278725 -50 40475689;2679540968191 -51 40475686;39339411711207 -51 40475685;36002876448\
    63 -48 40475682;-2300162400895 -51 40475681;-16139690586813 -50 40475663;-6810048165109 -5\
    1 40475660;-339583208679 -48 40475659;550269726325 -51 40475657;16897401379247 -51 4047565\
    4;9174197606453 -51 40475653;-22714277659039 -51 40475650;-2855093307661 -49 40475649;4652\
    993136691 -50 40475648;-703315796449 -51 16710892;118663804187 -46 16710891;-136514783522\
    5 -50 16710890;1139648944581 -51 16710888;22977061688049 -52 16710887;252114471611 -51 167\
    10827;2562290070465 -50 16710826;2811205055985 -49 16710823;28450298936491 -52 16710821;18\
    75094303843 -50 16710732;-14407018124563 -51 16710731;5401185068599 -50 16710730;601452731\
    027 -49 16710728;-1669597712883 -50 16710727;656500009827 -47 16710725;31250332494189 -52 \
    16710723;24917148196415 -52 16710722;373496851211 -48 16710699;1817378307491 -49 16710698;\
    -3087089568689 -51 16710695;-1394146414493 -49 16710693"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 4632).take 413) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows).drop
        24).take 413 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 24 413
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 8880).take 153) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows).drop
        176).take 153 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.one 176 153 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 566
    (certificateNumeral% "109586164615591504062453324187810335507443497916970998160243300026724\
    9479340516924812808498364896135061405255562811534605037700679792416212283062481104173790\
    51808027979209405577211232422878601527123758993811970")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 4632).take 413)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 8880).take 153)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1472326134409 -49 16710690;171153750\
    77609 -51 16710689;-3619640016771 -51 16710667;2277499919977 -49 16710666;-14449996344555 \
    -51 16710663;305843218741 -51 16710661;3007094741629 -51 16710658;7659906490907 -50 167106\
    57;30550603402723 -52 16710656;3562127028939 -49 16252237;25314621005781 -50 16252234;3338\
    717178397 -50 16252141;-256358236437 -49 16252140;-12359053840465 -51 16252138;55373331968\
    71 -48 16252136;-2270659746027 -50 16252106;1390573244719 -49 16252103;47519411098925 -52 \
    16252102;685822581633 -50 16252045;-4185342040461 -49 16252043;165802233083 -50 16252042;5\
    890201382751 -51 16252039;5627024812785 -51 16252038;-6703731697597 -51 16252037;567636094\
    09651 -52 16252036;-3059519477743 -48 16251978;-5634000538811 -50 16251976;-6608728192051 \
    -51 16251974;2704469394669 -49 16251972;9238168664299 -50 16251971;-39445193549 -46 162519\
    17;5559720095349 -51 16251915;-574797822477 -48 16251914;-3385816830641 -51 16251911;-2313\
    66316651 -50 16251910;3090446714187 -49 16251909;-177586504203 -50 16251908;705288769463 -\
    49 16251906;1236935307465 -48 16251905;59819778639319 -52 16251904;4057078782403 -50 16250\
    221;-5172170789715 -51 16250220;-1668175546589 -51 16250219;1505290002265 -51 16250189;254\
    0815790223 -49 16250187;498774544447 -47 16250186;-4171862683369 -50 16250093;-37417242121\
    3 -50 16250092;-2091411812353 -49 16250091;-9421038027031 -51 16250090;-9118201349611 -51 \
    16250088;305950315439 -48 16250087;-396087816597 -50 16250061;-1563452077457 -51 16250059;\
    4757544551877 -49 16250058;1142306987601 -51 16250055;566148014467 -48 16250054;-350031084\
    4465 -51 16250029;-5667134485871 -50 16250027;204364904497 -46 16250026;17255570315331 -5\
    1 16250023;-9961327810569 -51 16250022;3971691210599 -51 16250021;2321001938583 -50 162499\
    95;914909598591 -50 16249994;11127595628167 -51 16249991;1155018007789 -50 16249990;178036\
    911695 -47 16249989;1331332400953 -48 16249933;7158118074977 -51 16249932;-1918982064933 -\
    51 16249931;2403222290563 -51 16249930;-8480627589165 -51 16249928;-14046907282715 -51 162\
    49927;165361408671 -45 16249926;554550903979 -49 16249925;351732640837 -47 16249924;977232\
    635635 -49 16249923;740924516925 -49 16249922;-4893735517827 -50 16249869;2896491920381 -4\
    9 16249867;14761766802053 -51 16249866;-16567672101323 -51 16249863;12923167091081 -51 162\
    49862;-3797122943393 -50 16249861;1727313551261 -51 16249860;-22507359711375 -51 16249858;\
    565646340037 -49 16249856;-10049291671759 -51 16243853;-6546181966715 -49 16243850;-817194\
    2236283 -51 16243848;-4432364393063 -49 16243845;21903903157063 -50 16243844;-164274663077\
    93 -50 16243786;-12612507833621 -51 16243784;-428923560515 -49 16243780;10643553814311 -5\
    0 16243724;-479578301135 -51 16243723;-6001975791131 -50 16243717;771930912671 -49 1624371\
    6;-37106981243685 -51 16243714;-1145284339785 -50 16243713;5765691666593 -50 16243712;-485\
    099817713 -49 16186701;6569209107929 -51 16186698;-15600081261621 -51 16186605;44701109369\
    39 -51 16186604;3374690666773 -50 16186603;13877763599905 -51 16186602;475911913651 -49 16\
    186600;4477350518323 -51 16186599;-10275505684401 -51 16186509;662496187195 -51 16186507;3\
    020974876981 -51 16186506;-6818673643243 -51 16186503;-991917486875 -47 16186501;218528867\
    0421 -51 16186500;13155207704527 -51 16186442;1228505553455 -47 16186440;-18058837255875 -\
    51 16186439;-9362894711913 -50 16186436;-13373552708605 -51 16186435;1561572893361 -48 161\
    86434;-1683581997271 -51 16186381;-2219368980097 -49 16186379;595316934361 -49 16186378;-3\
    457570703203 -50 16186375;10681205078017 -51 16186373;106221504079 -51 16186372;3556171992\
    91 -48 16186370;1131335549535 -50 16186369;128688520927 -49 16186368;-5547151214461 -51 16\
    178509;4271911836887 -50 16178506;2675254204705 -50 16178445;4740467274925 -51 16178442;67\
    8246959783 -51 16178413;-2510986392235 -51 16178412;8733188907609 -51 16178411;-3309261029\
    831 -50 16178410;23042330580299 -51 16178408;-561419967947 -47 16178407;2432861463153 -51 \
    16178317;-13675956231561 -51 16178316;4051297926707 -51 16178315;-4325420578911 -51 161783\
    14;-312320349927 -51 16178312;-10879312641145 -51 16178311;-4901685769595 -50 16178309;967\
    7902886795 -51 16178308;6287895512891 -50 16178250;4167059806701 -51 16178248;-11151277062\
    153 -51 16178247;-11369380421375 -51 16178244;9869830949943 -51 16178242;-19104306946387 -\
    51 16178189;-18958588491201 -51 16178188;1430648054391 -50 16178187;6694806116245 -50 1617\
    8186;-11764492349975 -51 16178184;11930784472091 -50 16178183;3848094633861 -49 16178181;-\
    5972959167723 -50 16178180;-17925449150371 -51 16178178;-1378841254993 -49 16178177;-62270\
    31265701 -50 16178176;-4516561218203 -50 15709613;1890023753029 -49 15709549;649275901242\
    5 -51 15709548;3739688767543 -51 15709547;28940327775477 -51 15709485;8859402350503 -51 15\
    709483;-3750810359583 -50 15709481;8993483650511 -51 15709421;-4571527332965 -51 15709420;\
    -2614010768661 -51 15709419;-2152625348547 -50 15709417;-14767668957699 -51 15709416;28315\
    73440143 -51 15709415;1318135670599 -51 15709389;1958940498703 -50 15709387;-184607719699 \
    -47 15709385;-10608503213447 -50 15709383;-3499519906819 -51 15709382;1330265090449 -50 15\
    709357;-3478429288359 -50 15709355;-3028298917305 -49 15709353;625815288299 -50 15709351;6\
    5884918127 -49 15709350;4284317385533 -50 15709261;2983075404053 -51 15709260;31730871387\
    3 -47 15709259;4662729481387 -51 15709257;-13161439354623 -51 15709256;759145701653 -47 15\
    709255;2147455376625 -51 15709254;-4403345758781 -51 15709253;-1641468433745 -50 15709251;\
    801468894343 -50 15709250;7619218820715 -51 15709197;-1442538393929 -48 15709195;175535122\
    6417 -50 15709193;34391577833851 -51 15709191;8108989918797 -51 15709190;-975050746081 -5\
    1 15709189;1891171929485 -48 15709186;-400196188815 -47 15709184;-3627705598727 -51 832241\
    2;-587714453583 -46 8322411;3944586041785 -49 8322347;3665622092049 -51 8322346;1617182650\
    583 -48 8322345;2592734471745 -49 8322284;-2564777182411 -51 8322283;13074367059277 -50 83\
    22281;-20346610141995 -51 8322280;2806174480979 -49 8322279;16487286768297 -49 8322187;415\
    3515931037 -51 8322186;-4659774334431 -49 8322185;67844590809041 -51 8322183;431961348895\
    3 -50 8322181;-3113504810951 -49 8322180;-7534571349677 -50 8322124;-8827030214881 -51 832\
    2123;3128977725891 -48 8322121;13954456400311 -50 8322120;197465889925 -45 8322119;8274493\
    02015 -46 8322116;5754815645291 -50 8322115;-5919970221003 -51 8322114;-10988682717659 -5\
    1 8322091;31712611451971 -51 8322089;-16862224552913 -50 8322087;-618544982665 -47 8322084\
    \x3b7379346901555 -51 8322082;2979651247613 -50 8322081;11514095515609 -50 8322059;-115553\
    27900765 -50 8322057;-6872229863667 -51 8322055;-8274181000129 -50 8322052;-2147437596666\
    5 -51 8322050;6334900734019 -51 8322049;-16823063831773 -51 8322048;-5156027067437 -51 812\
    5836;367753916693 -48 8125804;21362314527659 -51 8125740;-3389183772433 -51 8125739;-19575\
    29127313 -48 8125738;5085147345953 -51 8125737;3001443802075 -50 8125676;1252646564435 -5\
    0 8125673;12496378423299 -51 8125644;20295197191861 -51 8125643;-17185000890493 -51 812564\
    1;6402470470823 -51 8125639;10432829931553 -50 8125638;51214910927843 -51 8125580;-1594914\
    6072011 -51 8125579;-32457049680389 -51 8125578;24919512120955 -51 8125577;2697145677327 -\
    49 8125575;-17951742759067 -50 8125574;5582041662467 -51 8125573;-6689144626047 -50 812557\
    2;-37684854875303 -51 8125548;11666105490623 -51 8125547;3213130975475 -49 8125545;-253491\
    5553535 -50 8125543;4587733081249 -49 8125542;-6327999776791 -50 8125540;-1072029437235 -4\
    8 8125539;-9092082510543 -50 8125516;3921051271005 -50 8125513;-24450458794563 -51 8125510\
    \x3b98032149665 -47 8125508;2426244342429 -50 8125507;-4339213220701 -48 8125484;-27515406\
    936501 -51 8125483;15718118580229 -51 8125481;3567783770049 -51 8125479;-10471099484043 -5\
    0 8125478;4238334581005 -50 8125476;-1561638882499 -48 8125475;1766019601719 -51 8125474;3\
    314576898461 -50 8125473;-19044098615807 -51 8125452;3714556244847 -49 8125451;37477584689\
    29 -50 8125449;-2711177851603 -51 8125447;-265371638867 -48 8125446;-2250712751539 -51 812\
    5444;-236258802159 -46 8125443;32952628057 -49 8125442;-12537381253887 -51 8125441;9237916\
    42939 -49 8125440;32708504840573 -52 8124812;-448381910309 -46 8124780;41832867289111 -52 \
    8124779;897974489837 -51 8124716;5296085961939 -50 8124715;28381704493331 -52 8124714;7943\
    74583581 -49 8124652;-2424706525397 -51 8124651;-315475895355 -49 8124649;1804995606989 -4\
    8 8124647;2753205097119 -51 8124620;-4036252572553 -50 8124619;-388546770207 -51 8124617;2\
    922840298419 -50 8124615;2981975059819 -49 8124614;-3965480410251 -50 8124556;-1390795619\
    1 -43 8124555;2374445126735 -51 8124554;-9687609086067 -51 8124551;1267196981189 -51 81245\
    50;8272944047209 -50 8124549;-1556183180243 -50 8124524;-1041771203421 -50 8124523;-407750\
    7387333 -50 8124521;-3387614351735 -51 8124519;-10489464778895 -51 8124518;8595663850529 -\
    51 8124516;14780000517207 -51 8124515;-6727945654859 -51 8124492;16385769325509 -51 812449\
    1;305650535041 -46 8124489;-1726178137523 -48 8124487;-2244133532071 -51 8124486;-12850995\
    102625 -51 8124484;-4826990332451 -50 8124483;43558475396313 -52 8124482;4657427437297 -5\
    0 8124460;-14736284183587 -51 8124459;419312265697 -50 8124457;3561618903711 -51 8124455;2\
    01566462959 -51 8124454;278730235911 -48 8124452;-538167842751 -50 8124451;-9360237308233 \
    -51 8124450;31962530180151 -52 8124449;-165411050953 -48 8123756;8735143633103 -51 8123755\
    \x3b-4176677679899 -50 8123692;21983791110287 -51 8123691;22194043863155 -51 8123690;25441\
    46688439 -48 8123689;-14115568943699 -51 8123628;15772864103721 -51 8123627;3690084517060\
    5 -51 8123625;-2739922494625 -50 8123623;484859068569 -51 8123596;-2111948550549 -49 81235\
    95;8670359047283 -50 8123593;-36500322485341 -51 8123591;1351535334569 -49 8123590;1070865\
    2165131 -51 8123532;-494154060229 -46 8123531;-12127153584035 -51 8123530;-15883294440913 \
    -50 8123529;6064074683629 -51 8123527;4385392531541 -50 8123526;2920314386053 -50 8123525;\
    -1875008996133 -50 8123524;-3584497437539 -50 8123499;5748205361065 -51 8123497;2598139063\
    61 -48 8123495;14936450850071 -51 8123494;322681827673 -51 8123492;2381157607787 -50 81234\
    68;3720719474373 -51 8123467;-12752434883067 -50 8123465;-1477985623249 -49 8123463;-38461\
    530546769 -51 8123462;27150076085169 -51 8123460;1902648655269 -47 8123459;3387657248011 -\
    51 8123458;19079629059639 -51 8123404;7106923142709 -51 8123403;-24339171650539 -51 812340\
    1;14116484740633 -51 8123399;119789957393 -51 8123398;-12508532601541 -49 8123396;47443441\
    5423 -50 8123395;16177621710441 -51 8123394;5268692261041 -51 8123392;-19145666877 -45 812\
    1708;28850939131269 -51 8121707;40507658077569 -51 8121484;-3178735406435 -48 8121483;-133\
    0185878095 -48 8121482;2382260508417 -49 8121481;38452271054117 -51 8121477;-1701029525004\
    7 -50 8121476;712880991703 -49 8121452;440845707677 -47 8121451;-18071910968693 -51 812144\
    9;-19790361434607 -51 8121447;28493678168281 -51 8121444;72478967883109 -52 8121443;-27804\
    071671431 -51 8121388;-7654062810011 -51 8121387;17204049532409 -51 8121385;-598670735291 \
    -49 8121383;1941599896671 -51 8121382;13636975014173 -49 8121380;-878886164955 -51 8121379\
    \x3b70137880422017 -51 8121377;3255603413499 -51 8121355;-5945748934951 -50 8121348;-73872\
    6794675 -51 8121347;39562826418815 -51 8121345;11121550064461 -51 8121344;11403507320891 -\
    51 8060300;-153572728021 -46 8060268;13964624845769 -51 8060267;-1172615783989 -51 8060204\
    \x3b-16813555667959 -50 8060203;33510966029885 -51 8060202;688276955291 -50 8060201;-13330\
    884103385 -51 8060140;-1538108386019 -48 8060139;-14844333841263 -50 8060137;1113869819311\
    9 -50 8060135;36098017170051 -51 8060044;2824441921243 -49 8060043;7967190641651 -51 80600\
    42;-6540183658475 -50 8060041;-4842758359629 -51 8060039;42884436699853 -52 8060037;543623\
    3402719 -51 8060036;-3170655979619 -51 8060012;-4572149702285 -49 8060011;28570597967515 -\
    51 8060009;-7206099596483 -50 8060007;-24029536751267 -51 8060004;32509100392889 -52 80600\
    03;210249074551 -50 8059980;183253684207 -47 8059979;48044341204049 -51 8059977;-671315785\
    741 -49 8059975;47330093425557 -51 8059972;-1340220502625 -51 8059971;41057540118767 -52 8\
    059970;-7811516645839 -51 8059948;-2058449197627 -50 8059947;-13679177839429 -50 8059945;-\
    26000797065675 -51 8059943;9613954103299 -51 8059940;16190945974005 -51 8059939;-633384826\
    095 -50 8059938;-15088748312323 -52 8059937;16520864500999 -51 8059916;8175037898721 -51 8\
    059915;435268508383 -48 8059913;20684654088045 -51 8059911;-2688415167875 -51 8059908;-111\
    7100023319 -51 8059907;-2805767343099 -51 8059906;-28027703751075 -51 8059905;248198363552\
    3 -49 8059904;-22608165463637 -51 8052076;8879699933723 -51 8052075;3230050512381 -51 8052\
    012;-2621489127675 -49 8052011;1541839198997 -50 8052010;-17051543220537 -51 8052009;-1183\
    9899640615 -51 8051948;-118966760583 -44 8051947;502376387131 -46 8051945;1911951430099 -5\
    1 8051943;-6539724189781 -51 8051852;-3609492567837 -49 8051851;-4947626072569 -49 8051850\
    \x3b-984444834827 -49 8051849;-17029780436923 -51 8051847;-37587201949 -49 8051845;1576730\
    8839959 -51 8051844;5364482001617 -51 8051788;5838407839023 -49 8051787;-43972563489693 -5\
    1 8051785;9282416301503 -51 8051783;-7418271800947 -50 8051780;5833375506299 -51 8051778;-\
    5057486397595 -51 8051756;-5463170487881 -51 8051755;7984003514431 -51 8051753;-5731814981\
    911 -50 8051751;1584833829 -43 8051748;-205122406215 -48 8051746;-76667261645 -46 8051745;\
    2887761283473 -51 8051724;-23816146903201 -51 8051723;332513921655 -51 8051721;75680527851\
    19 -51 8051719;-8397898884601 -51 8051716;-3971772700141 -50 8051714;-3637401431837 -49 80\
    51713;4696115880317 -50 8051712;12869194587745 -51 7994667;7838322756223 -50 7994666;14711\
    91975365 -50 7994665;-1463106031771 -50 7994569;-2778130247919 -49 7994566;11118522957 -4\
    8 7994444;-33074970815011 -51 7994443;1008875179435 -47 7994441;-23016262226889 -51 799443\
    8;-984955596295 -50 7994436;5594910774695 -50 7994435;-7602565589979 -51 7994434;-59152142\
    035 -49 7994379"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 5045).take 257) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows).drop
        437).take 257 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.two 437 257 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9033).take 469) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows).drop
        329).take 469 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 329 469 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 726
    (certificateNumeral% "362668558856516141715781486315990629031811595144932479172670586124928\
    7355962023870874795556109171218753148544302470710744501801867035900369057101033868806334\
    0814170265364858390834656345593355296700478816778460157276570500387142361252815036437973\
    4113904251800038492686860332964623264219528756997739861")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 5045).take 257)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9033).take 469)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-14397711723573 -51 7994377;143552512\
    2227 -48 7994374;919953563741 -48 7994372;-19038671624649 -51 7994370;2666044866871 -50 79\
    94369;9510047717039 -51 7994368;-7623111017545 -51 7337324;2390512703575 -51 7337323;25578\
    21456907 -49 7337259;-14338380533 -50 7337257;-5295168839631 -49 7337196;-344551219333 -5\
    1 7337195;-359818158777 -47 7337193;-247303716363 -47 7337192;-1058057749355 -49 7337191;-\
    5637050346861 -50 7337163;-2189469672941 -51 7337161;-2150320759609 -51 7337159;-873232634\
    223 -51 7337158;-254778807063 -51 7337131;-13107712665637 -51 7337129;15690776408253 -51 7\
    337127;7079623259391 -50 7337126;-14627657627609 -51 7337099;-403383963483 -48 7337097;-98\
    89584184545 -51 7337095;9584772233283 -51 7337094;2133297618025 -51 7337093;1545190249359\
    5 -51 7337092;27934842780473 -51 7337036;-604697382605 -48 7337035;-10045613102057 -50 733\
    7033;7983300139121 -49 7337032;-2658838852625 -51 7337031;-29010099607199 -51 7337030;-205\
    1340196553 -51 7337029;5104473927035 -50 7337028;9102477299069 -51 7337027;12869427750695 \
    -51 7337026;3906417054497 -51 7336971;6874082577475 -51 7336969;22201588916033 -51 7336967\
    \x3b16281171449873 -50 7336966;-2034194059213 -51 7336965;16124325272141 -51 7336964;-6704\
    201041171 -49 7336962;474620733403 -50 7336960;3217262120897 -50 7331212;26654618620785 -5\
    1 7331180;1299060452937 -51 7331116;-2164919870705 -51 7331115;-2843765765305 -51 7331113;\
    -41631901781323 -51 7331084;-21347895777461 -51 7331083;10728579524699 -51 7331081;-256590\
    6816049 -50 7331080;-15175347515273 -51 7331052;3791311206735 -51 7331049;8952730262725 -5\
    1 7331048;-5848252927119 -51 7331020;9620186557387 -50 7331019;-8231101499121 -51 7331017;\
    -19308990403157 -51 7331016;-778511922191 -47 7331015;1221821194907 -51 7331014;1842463500\
    1703 -51 7330988;11374301042301 -51 7330987;-1701541792479 -51 7330985;4156508055457 -50 7\
    330984;-3375708876613 -49 7330983;-1470263632689 -48 7330982;38505805012115 -51 7330956;44\
    55741229515 -50 7330955;-1675974832633 -51 7330953;2899081912945 -51 7330952;-329261082012\
    1 -49 7330951;-5072109603659 -51 7330950;6505551109697 -50 7330949;2520151770611 -50 73309\
    48;451245324495 -48 7330892;11621635243563 -51 7330889;-6438914531667 -49 7330888;19261361\
    007031 -50 7330886;-8489117160495 -49 7330885;9120763051731 -50 7330884;-357823830197 -51 \
    7330860;41612988073 -48 7330859;-4687756609621 -51 7330857;-1190995101791 -51 7330856;-160\
    9580347211 -49 7330855;13896400822969 -51 7330854;-1651898849375 -50 7330853;336609102753\
    5 -51 7330852;15846485525185 -51 7330850;-17795577448263 -51 7330849;-7006126427991 -49 73\
    30828;-7065213814925 -50 7330827;3407457844357 -51 7330825;-80525444829 -48 7330824;201081\
    21753771 -51 7330823;9935638826217 -50 7330822;-158026011365 -49 7330821;1421696917137 -5\
    1 7330820;-510440099581 -46 7330818;5159450750389 -50 7330817;3596813927753 -49 7330816;-1\
    637182431147 -51 7330188;-8125549644681 -51 7330156;3045770145189 -49 7330155;405950714706\
    5 -49 7330092;-11919806731151 -51 7330091;1138655750837 -47 7330060;-3587071834169 -49 733\
    0059;-983166199189 -51 7330057;12510026964093 -51 7330056;-1827639547613 -50 7330028;-3100\
    190349049 -50 7330027;-9369222886227 -50 7330025;-1446450214455 -48 7330024;2703096330371 \
    -51 7330023;-2744594259167 -50 7329996;7687528045357 -49 7329995;-1283811418319 -49 732999\
    3;-6664117321407 -51 7329992;-2924613289469 -50 7329991;-9815215838415 -51 7329990;-345669\
    0648921 -50 7329964;62129347351 -44 7329963;3508078640271 -50 7329961;-2061900132853 -50 7\
    329960;-3962552311841 -51 7329959;-3260047907929 -50 7329958;-17424238939789 -51 7329932;1\
    3959197008951 -51 7329931;-7079572652123 -51 7329928;2596092542219 -50 7329927;4046585568\
    7 -47 7329926;5533282501077 -51 7329925;-2659023486957 -50 7329868;-1545474707389 -50 7329\
    867;96880759601 -50 7329865;-12541847896487 -51 7329864;258670130551 -47 7329863;103162972\
    427 -49 7329862;690074600195 -50 7329861;-1590135128775 -50 7329860;4115832875161 -50 7329\
    858;-668571899711 -46 7329836;-10800904749843 -50 7329835;5001669107899 -50 7329833;234545\
    6391663 -50 7329832;1338870166401 -50 7329831;-765002993477 -50 7329830;-2360976796801 -5\
    1 7329829;-17277805656731 -51 7329828;3445272006901 -51 7329826;2267255965521 -51 7329825;\
    4984013388673 -51 7329164;-15294083529875 -51 7329132;-8293418855693 -50 7329131;368705197\
    9383 -51 7329068;6871488414125 -50 7329067;-11001546666537 -51 7329065;25031097943097 -51 \
    7329036;-1840065117411 -49 7329035;1086839036983 -50 7329033;-226682749249 -49 7329032;114\
    21009259137 -50 7329004;686045845983 -49 7329003;38317297647 -51 7329001;61799476953 -43 7\
    329000;-12648976649841 -50 7328999;-250286336473 -47 7328972;-2830437321063 -51 7328971;-3\
    845328150339 -49 7328969;16530383956313 -50 7328968;-17133726381435 -51 7328967;-460009002\
    7941 -50 7328966;-1423837214415 -49 7328940;-7514428789047 -50 7328939;1182114201037 -48 7\
    328937;-2213884508059 -49 7328936;12228697589473 -51 7328935;-40642803106503 -51 7328934;-\
    10897083508863 -50 7328908;1144483957009 -51 7328907;-11742553813885 -51 7328905;-85675105\
    78537 -51 7328904;1809577740937 -50 7328903;-11642012279181 -51 7328902;6032364536653 -50 \
    7328901;1571370690155 -50 7328900;-148508222677 -50 7328844;381812184673 -46 7328843;-1380\
    1327820925 -51 7328841;-30122363633127 -51 7328840;-7103206198409 -50 7328839;221363445656\
    15 -51 7328838;-535152436107 -48 7328837;2319043768001 -49 7328836;3391889733617 -51 73288\
    34;1415781417999 -49 7328780;-11715370137137 -51 7328779;-6427055532795 -50 7328777;-38317\
    6263213 -47 7328776;-4909114892239 -50 7328775;-15833907283155 -50 7328774;8623309445413 -\
    51 7328773;-1523574716625 -49 7328772;-8111320164195 -51 7328770;1057577216771 -50 7328768\
    \x3b6038831987721 -51 7327084;8371856567499 -51 7327083;-13133995547637 -51 7327019;650478\
    8760695 -51 7327017;5019780135571 -51 7326956;-373539240573 -46 7326955;870022396653 -50 7\
    326953;-7236626994745 -51 7326952;12428951544675 -51 7326951;-13108578500715 -51 7326923;5\
    189927539729 -51 7326921;-895302620043 -51 7326919;3789005082579 -49 7326918;-188104980849\
    3 -48 7326891;-4091149415099 -50 7326889;12648199602501 -50 7326887;-11237669741879 -51 73\
    26886;-3637902719725 -49 7326859;8637034283417 -51 7326857;679399679699 -47 7326855;391771\
    4234479 -50 7326854;23550037375211 -51 7326853;3989116649889 -51 7326852;8831574993487 -4\
    9 7326763;-9499364549529 -51 7326761;8357625734115 -51 7326759;40180259460285 -51 7326758;\
    -22232686465239 -51 7326757;-16211199809709 -51 7326756;4560993091455 -50 7326753;-1369628\
    3565801 -51 7326731;2440095528627 -49 7326729;9097643270051 -49 7326727;-21176177285111 -5\
    1 7326726;9280578475103 -50 7326725;-415883361655 -48 7326724;-4827868688221 -48 7326721;3\
    427197231991 -51 7326720;-1501248644485 -51 7273836;-6925739769115 -51 7273835;-5829001476\
    949 -51 7273771;-4754725356181 -51 7273769;36333647791 -48 7273708;23385099859563 -51 7273\
    707;15178158778813 -51 7273705;8812393231927 -51 7273704;2824186116397 -48 7273703;1028996\
    8403565 -51 7273643;-1568137160789 -49 7273641;269618782231 -51 7273639;7359130805951 -51 \
    7273611;20521050635081 -51 7273609;-5629704556285 -50 7273607;-7008901401741 -51 7273605;4\
    974177631743 -51 7273604;796950384767 -49 7273548;-12156494375329 -51 7273547;11413640447\
    1 -46 7273545;34231612647603 -51 7273544;-1827282198205 -51 7273543;-3032521978503 -51 727\
    3541;-10120799965815 -51 7273540;-18179958254141 -51 7273539;4246629275005 -51 7273538;-70\
    8302528223 -48 7273515;3153697417771 -49 7273513;-1360998067379 -48 7273511;2411641902273 \
    -49 7273509;16836605762425 -51 7273508;-11562403307477 -50 7273506;-6172614830347 -50 7273\
    505;-1542532507951 -49 7273483;2117970321895 -50 7273481;-10713211648425 -51 7273479;-4035\
    578363065 -49 7273477;-9615105722219 -51 7273476;9821049250281 -51 7273474;3470076660971 -\
    49 7273473;-1789774952355 -50 7273472;-963481217513 -51 7265644;-1345565500247 -49 7265643\
    \x3b-6208450218507 -51 7265580;-442914564815 -50 7265579;-1301034362781 -49 7265577;204105\
    01731279 -51 7265547;-776401032317 -49 7265545;3503541276939 -49 7265516;-3897310115589 -4\
    9 7265515;28633285432805 -51 7265513;9525245065859 -51 7265512;2938852962871 -50 7265511;-\
    179534145389 -49 7265452;10701562488073 -51 7265451;-865407576583 -50 7265449;167225137403\
    5 -49 7265448;12360533239423 -51 7265447;1906711153873 -51 7265420;3909071103531 -49 72654\
    19;35150529446263 -51 7265417;-10484052743017 -51 7265416;3926409808729 -50 7265415;-10749\
    95322407 -46 7265413;-8491258206705 -50 7265412;-6125672991111 -50 7265356;128161042809 -4\
    5 7265355;-12066757424909 -50 7265353;-10403346519447 -51 7265352;-12498227051789 -51 7265\
    351;-453652334347 -49 7265349;1719094708121 -47 7265348;-388323862879 -49 7265346;-3422234\
    245867 -49 7265324;-1544355272841 -50 7265323;-24524540691049 -51 7265321;-9737928774141 -\
    51 7265320;-3878707234673 -51 7265319;287225729621 -47 7265317;23173513881275 -51 7265316;\
    -4235718525313 -51 7265314;4193339069877 -51 7265313;1337409622099 -48 7265292;21791948540\
    89 -48 7265291;765136150391 -51 7265289;4972336883515 -51 7265288;-10232186143391 -50 7265\
    287;-1781639830293 -50 7265285;-10521536153321 -51 7265284;-12813721688245 -51 7265282;-16\
    646589003007 -51 7265281;2798510138881 -50 7265280;-27133149774251 -51 7077164;-1724458651\
    03 -50 7077161;3072179078039 -48 7077100;8197346939291 -51 7077097;-3193438462539 -51 7077\
    065;7820623194929 -50 7077063;3917534720845 -49 7077062;-6451007848287 -50 7077033;-264161\
    3911819 -49 7077031;832783121627 -51 7077030;2564298863725 -50 7076972;-3044136154315 -50 \
    7076971;-6557443336095 -49 7076969;-10299913247037 -51 7076967;193097260201 -49 7076966;19\
    85598213321 -49 7076965;-471945138351 -48 7076964;104686600593 -46 7076963;-105323289869 -\
    51 7076937;5611671416035 -51 7076934;8391555413825 -51 7076933;697627303755 -50 7076931;98\
    74109590341 -50 7076876;-10389235204985 -51 7076875;24289165635777 -51 7076873;22580119478\
    09 -49 7076871;-1559943764905 -47 7076870;-12954612616657 -51 7076869;-576035182321 -47 70\
    76868;15414685477489 -51 7076867;-370021484273 -50 7076866;11092927217409 -51 7076865;1138\
    7900971729 -51 7076864;13150440066933 -51 7075180;21104128162699 -51 7075179;-619453476943\
    9 -51 7075116;24390134438279 -51 7075115;-7686942936731 -51 7075113;188834377921 -45 70750\
    52;6875806760441 -50 7075051;656826955477 -50 7075049;67942666163 -45 7075047;-11957564669\
    1 -49 7075020;8475871351239 -50 7075019;945497958011 -47 7075017;-7976894493321 -51 707501\
    5;17542481494623 -51 7075014;3962187125429 -50 7074988;-19951538044415 -51 7074987;2019838\
    189065 -49 7074985;2229238980027 -48 7074983;31770316245 -45 7074982;2051015428643 -50 707\
    4956;-8568726984555 -51 7074955;2712960258269 -49 7074953;17679399184875 -51 7074951;-4960\
    0929945 -42 7074950;1890376277783 -49 7074949;8334744852741 -51 7074948;462281742689 -50 7\
    074923;-8727177175327 -50 7074921;3929890703375 -51 7074919;4070051545013 -50 7074918;-408\
    2452913733 -50 7074917;8598066366285 -50 7074916;2812614971793 -50 7074892;-1760752893298\
    1 -51 7074891;16091081096197 -51 7074889;5691259184415 -50 7074887;-26876151861989 -50 707\
    4886;-9038182606079 -51 7074885;-15429324973743 -51 7074884;2511380297461 -48 7074883;-184\
    03069183955 -51 7074882;1251239161087 -51 7074828;737599752545 -51 7074827;-4430824185 -4\
    8 7074825;-377184411745 -45 7074823;24233850143741 -51 7074822;-1335111014667 -49 7074821;\
    -4596736621743 -50 7074820;587364391389 -48 7074819;810977981605 -48 7074818;108083717069\
    5 -51 7074816;-22658606350495 -51 7073068;618740070689 -50 7073065;-1055017031031 -48 7073\
    004;-4338475716965 -49 7073003;429582277493 -49 7073001;8312031459691 -51 7072999;-1399398\
    9235891 -50 7072969;-7512111106503 -51 7072967;-139691403303 -48 7072966;-9883852666753 -5\
    1 7072937;33116860341187 -51 7072935;-12253005927781 -51 7072934;10395090535389 -49 707287\
    6;899066359135 -48 7072875;-18019028496043 -50 7072873;3879810389455 -50 7072871;576596558\
    5503 -48 7072870;-8402382353621 -51 7072869;-21015692550741 -51 7072868;-4979884836341 -5\
    0 7072867;1955105462937 -49 7072780;16670966188389 -51 7072779;461447885565 -48 7072777;-4\
    684884312481 -49 7072775;-13030706942775 -51 7072774;-1204754232813 -51 7072773;-596221513\
    9597 -49 7072772;-7044636849525 -51 7072771;-6406438904605 -51 7072769;-6978441350595 -50 \
    7072768;9089043389875 -50 7059852;-9057750481757 -50 7059820;9375668157835 -51 7059819;335\
    4239400019 -50 7059756;-2983373962123 -50 7059755;-461759507661 -46 7059692;724587027505 -\
    50 7059691;-10512078387697 -51 7059689;-506926609615 -48 7059687;5989492450847 -49 7059660\
    \x3b8229812918697 -51 7059659;3272738661457 -50 7059657;-14944127000165 -50 7059655;678413\
    881529 -48 7059654;5690415013339 -50 7059628;-2968991978437 -49 7059627;-1618732254705 -5\
    1 7059625;-12029564584573 -50 7059623;-7057030463815 -50 7059622;878801414917 -50 7059564;\
    -977778994895 -51 7059563;2244480939753 -50 7059561;414941595349 -46 7059559;637763508886\
    3 -50 7059558;6479983030055 -51 7059557;120295794047 -47 7059555;-7002184276355 -49 705953\
    2;13557689387509 -51 7059531;-1547956390625 -50 7059529;-19430084953575 -51 7059527;-92035\
    44147931 -51 7059526;-25232920914827 -51 7059525;-6920634603967 -51 7059523;1223853024342\
    3 -50 7059522;833892412757 -51 7059500;-6860690146091 -51 7059499;7034728202885 -50 705949\
    7;456599499259 -49 7059495;8137236094615 -51 7059494;15557210763589 -50 7059493;-633138661\
    3119 -50 7059491;-4086439841825 -50 7059490;-119192106833 -44 7059489;4396312794769 -51 70\
    56748;5345002135079 -50 7056747;9840639757543 -50 7056556;1778926441407 -50 7056555;-53676\
    1259275 -48 7056553;2161759961175 -50 7056492;12305847997403 -51 7056491;-15325454615203 -\
    51 7056489;-823855975967 -50 7056487;635674335611 -46 7056485;-1389282506961 -50 7056483;1\
    7470227064069 -51 7056428;-20779336557847 -51 7056427;-2393683187293 -49 7056425"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 5302).take 458) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows).drop
        182).take 458 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 182 458 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9502).take 102) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows).drop
        286).take 102 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.one 286 102 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 560
    (certificateNumeral% "722049399508656845445975160607056926604689742761307331139814286194929\
    0351089142842500519778284078770185272282813880885418393600")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 5302).take 458)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9502).take 102)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2812832500545 -50 7056423;16287690873\
    597 -51 7056422;-5944620809635 -51 7056421;-466701628465 -51 7056419;4079410314829 -50 705\
    6417;6761020737133 -51 7056395;2560701102185 -51 7056389;-4624957066043 -50 7056387;834260\
    727 -42 7056385;7242398904809 -51 7056384;-2409228882143 -49 7011628;7338393747871 -50 701\
    1625;8982680443849 -51 7011564;7810218926383 -51 7011563;16303633883995 -51 7011561;-17997\
    69510353 -51 7011559;1321401145465 -51 7011497;2588105340241 -50 7011495;-8316830048533 -5\
    1 7011436;-12281106922983 -50 7011435;-14929470072771 -51 7011433;-11584041003855 -51 7011\
    431;16820825833835 -50 7011429;4288335269845 -50 7011428;-15612191115757 -51 7011427;-2316\
    1600016851 -51 7011401;-29995013135111 -51 7011399;11815586073181 -50 7011397;-36788849291\
    905 -51 7011395;3386713877699 -51 7011394;-31167448485679 -51 7011340;29068128934003 -50 7\
    011339;39581183234037 -51 7011337;10560934454693 -51 7011335;-2473461276519 -50 7011333;23\
    43721829783 -50 7011332;4922742170039 -49 7011331;-11431172877231 -51 7011330;-54364263736\
    83 -49 7011329;-12427136820807 -51 7011328;19010431843299 -51 6995340;7322264591569 -51 69\
    95308;-1894032021147 -49 6995307;-8955216579063 -51 6995244;-2653068305537 -49 6995243;-16\
    11844635749 -50 6995180;689897364011 -50 6995179;-3758843296947 -49 6995177;-302039457727\
    5 -48 6995175;-5184526549549 -50 6995116;-15055638731041 -51 6995115;15990716720497 -51 69\
    95113;9230724675797 -51 6995111;-14164594523957 -51 6995052;-21465280281863 -51 6995051;99\
    55358273275 -51 6995049;-843982069439 -50 6995047;8489977106245 -51 6995045;-282941470903 \
    -49 6995043;-33074365209237 -51 6995020;774866322521 -48 6995019;4207410298153 -51 6995017\
    \x3b26787341256333 -51 6995015;595060658419 -50 6995013;32297537612983 -51 6995011;1766218\
    225515 -51 6995010;5136544027691 -50 6994988;-28165300956563 -51 6994987;7942859518781 -5\
    1 6994985;447262707891 -46 6994983;1488857725413 -51 6994981;-1601918005009 -50 6994979;-2\
    782037725785 -51 6994978;10363341630023 -50 6994977;-5843477458013 -51 6994956;11488355903\
    371 -50 6994955;-4747344050301 -51 6994953;1333317238533 -47 6994951;-6728327111417 -50 69\
    94949;-361680318897 -48 6994947;11080034488785 -51 6994946;3315792046901 -50 6994945;-7419\
    63396011 -48 6994944;10396619096553 -50 6804876;742659230625 -51 6804844;56614628738941 -5\
    2 6804843;-3971502797735 -51 6804748;-32865466418951 -51 6804747;74222146667609 -52 680474\
    4;1064646285255 -49 6804716;11284103807063 -51 6804715;-11865084461735 -50 6804712;5393362\
    7413669 -52 6804711;-2013680781451 -51 6804684;-1426829302317 -49 6804683;9879178351933 -5\
    1 6804680;369411052339 -49 6804679;27218195230967 -52 6804678;-18308801053269 -51 6804620;\
    -445390295969 -51 6804619;-1615912382537 -51 6804616;-3791264263805 -50 6804615;1573120458\
    099 -50 6804614;17438225334221 -52 6804613;-1467466119441 -48 6804556;-954767733617 -49 68\
    04555;7068983643557 -51 6804552;-4558212026949 -51 6804551;-3931100007459 -50 6804550;1109\
    717236489 -50 6804548;26192452735729 -52 6804546;512456917735 -51 6804492;-6706713705691 -\
    51 6804491;23180029641363 -51 6804488;-17450415783421 -51 6804487;-5893235619313 -50 68044\
    86;277250422223 -51 6804484;8841885154379 -51 6804482;12437457824515 -50 6804480;996280123\
    06905 -52 4062571;-71935875134385 -51 4062475;80928861188783 -52 4062473;93981712062071 -5\
    2 4062472;-1260045279777 -48 4062411;3934152319875 -50 4062408;13220360084351 -49 4062406;\
    2013768211163 -50 4062315;4209344690389 -51 4062313;3279675000985 -50 4062312;-36880293504\
    129 -51 4062310;64827874354873 -51 4062308;90659298212565 -52 4062307;10126396512333 -50 4\
    062283;-31941019722119 -51 4062280;4624565525199 -50 4062278;-10366026982669 -51 4062275;5\
    6096322202815 -52 4062274;9385997269667 -51 4062251;-4623361625099 -49 4062248;-7166491597\
    223 -51 4062246;-4097851087365 -51 4062243;-3022057423797 -51 4062242;71172390224915 -52 4\
    062241;-17264422282091 -51 4062219;7070576638429 -50 4062216;4495559561897 -49 4062214;126\
    89374955775 -51 4062211;3416472355805 -51 4062210;-11131783535465 -51 4062209;557851722318\
    89 -52 4062208;46797767540877 -51 3140971;-26353050147679 -51 3140875;-6430445360683 -50 3\
    140873;-1406701678719 -51 3140872;274147641563 -49 3140843;-22918101743281 -51 3140840;168\
    55659082367 -51 3140839;1953226278161 -48 3140811;-3217542206151 -50 3140808;338012739794\
    1 -50 3140807;-4609995713563 -49 3140806;-6214497757507 -50 3140779;-809803667181 -51 3140\
    776;-111943092425 -50 3140775;-23158116912565 -51 3140774;-76573420148865 -51 3140715;7438\
    82102969 -51 3140713;10890928316253 -51 3140712;-6003732261963 -49 3140711;-1108159304248\
    3 -50 3140710;3569781758761 -48 3140709;472265562409 -47 3140708;10730801138983 -51 314070\
    7;-20463276922373 -51 3140651;7069733256609 -51 3140648;-11818440870871 -51 3140647;566922\
    2914833 -49 3140646;5005828001421 -49 3140645;6452110966053 -49 3140643;25028575104367 -5\
    1 3140641;-6592404566955 -49 3140619;5779585261839 -49 3140616;4532529313525 -50 3140615;4\
    40016474961 -50 3140614;15169524788093 -51 3140613;11374177112783 -51 3140611;144462103758\
    93 -51 3140609;15997690447881 -51 3140608;17455990746365 -51 3013995;-6164838367101 -50 30\
    13899;-2126084240667 -51 3013897;7136126405763 -50 3013896;6252930586797 -50 3013835;93677\
    35957031 -49 3013832;523019729187 -51 3013830;-30281874225187 -51 3013803;9687728178461 -5\
    1 3013800;-2827652641477 -51 3013798;10038293433087 -51 3013739;-32829055457 -43 3013737;3\
    74046599157 -50 3013736;13247374082389 -51 3013734;-16130153303269 -51 3013733;-1329899448\
    1009 -51 3013732;-4699025602743 -49 3013731;1430403375727 -49 3013707;-1648798605731 -51 3\
    013704;3590613190251 -51 3013702;4899011449971 -51 3013701;19315402606931 -50 3013699;4029\
    28914097 -48 3013698;-1121906334979 -49 3013675;1216263826201 -47 3013672;-17982095653759 \
    -50 3013670;-398973842839 -49 3013669;23328213064331 -51 3013667;-608047605483 -49 3013666\
    \x3b-2892620798337 -49 3013665;-19050622302049 -50 3013643;6442192824725 -50 3013640;-2140\
    8963291851 -51 3013638;4640910217661 -50 3013637;-14642539114709 -50 3013635;-178154417264\
    7 -51 3013634;21713439694025 -51 3013633;-4672150455613 -50 3013632;15196049167247 -51 299\
    7611;-3859833958695 -49 2997547;9086019479697 -50 2997515;-89427371041 -48 2997513;1994583\
    388939 -51 2997512;-7799381720235 -51 2997451;-5476655736595 -50 2997449;39796066348115 -5\
    1 2997448;-2435198691927 -51 2997446;-658133134461 -51 2997419;-520509709021 -50 2997417;-\
    8134538650791 -51 2997416;-185617447619 -45 2997414;-622076428969 -48 2997355;611157890344\
    7 -51 2997353;1272001501121 -49 2997352;-3185687159677 -50 2997350;-12516268292901 -51 299\
    7349;6624879041583 -51 2997347;-17411148576879 -51 2997323;-331991382037 -49 2997321;-1167\
    3009849045 -50 2997320;-1794509209291 -48 2997318;10185451608341 -51 2997317;487830967547\
    9 -50 2997315;-516205291535 -48 2997314;4169548874555 -49 2997291;-476986955847 -49 299728\
    9;-9935124713467 -51 2997288;1294555193749 -50 2997286;-4424308534333 -50 2997285;15617725\
    305257 -51 2997283;-3829278755351 -50 2997282;2852336267999 -51 2997281;-7617381711091 -4\
    9 2997259;2540608047751 -50 2997257;7282459528107 -50 2997256;12074268388079 -50 2997254;-\
    11206813916507 -51 2997253;-1021204097975 -51 2997251;9050818297851 -51 2997250;1591278209\
    521 -51 2997249;10379348333045 -51 2997248;48980087214029 -51 2616683;-2627712318025 -49 2\
    616587;54217069384895 -52 2616584;1263772351607 -50 2616555;2256327089169 -50 2616552;3480\
    3935752801 -51 2616551;21862895338859 -51 2616523;-1340443911579 -49 2616520;-109978386726\
    95 -50 2616519;58055028826119 -52 2616518;-4830945593229 -51 2616459;-627767420251 -50 261\
    6456;52751186681 -49 2616455;-8452458550507 -51 2616454;22287630131701 -50 2616453;-503332\
    4282483 -51 2616427;-16831730845645 -51 2616424;-511392404615 -48 2616423;3679109275717 -4\
    9 2616422;-11026075972731 -51 2616420;72372952799365 -52 2616419;-2069540890023 -50 261636\
    3;-280352911869 -48 2616360;-593840819027 -48 2616359;5907117667493 -51 2616358;1518588432\
    173 -51 2616356;-2924115732377 -50 2616355;13265928865977 -50 2616353;-23776314427705 -50 \
    2616331;5656960228021 -50 2616328;3901245945667 -50 2616327;-9666834719951 -50 2616326;124\
    62789516985 -51 2616324;-8209263431005 -51 2616323;-2169128417309 -49 2616321;843084916275\
    03 -52 2616320;584522062635 -48 2489611;71381792420391 -52 2489608;17115352265687 -51 2489\
    544;20095349130331 -51 2489542;-18710523166783 -51 2489480;-10606245181695 -51 2489478;415\
    0158827167 -49 2489477;-5927808779573 -50 2489419;-1423432461503 -50 2489416;-805789714009\
    3 -51 2489414;-187742147639 -48 2489412;-8134553794327 -51 2489411;46249274056425 -52 2489\
    410;-16736789807837 -51 2489355;124176812937 -51 2489352;-1601616237701 -48 2489350;-57193\
    44213123 -51 2489348;4530987587853 -51 2489347;-7521073500175 -51 2489346;-3002980151231 -\
    50 2489345;58760088345743 -51 2489344;-10692116735749 -51 27036989542895616;-883000700601\
    1 -50 27036989542891584;-697636630265 -51 27036989542891521;-9191518734715 -51 27036989542\
    891520;4103052744903 -50 27036989540798464;314004601211 -47 27036989540794880;261622467067\
    9 -49 27036989540794432;15477959525311 -51 27036989540794376;6804411675443 -51 27036989540\
    794369;8691867278131 -51 27036989540794368;10380681119985 -50 27036989406580736;1656290058\
    5723 -51 27036989406577152;-30868407623343 -51 27036989406576704;796309795989 -50 27036989\
    406576648;404577228781 -51 27036989406576641;-488750441127 -49 27036989406576640;-38850274\
    62833 -51 27036989402386432;-621711106549 -51 27036989402382400;-437588064793 -50 27036989\
    402382337;-4288196777123 -51 27036989402382336;-705942783673 -47 27036989006053376;-938139\
    64009 -50 27036989006024704;-189395666885 -51 27036989006021120;18797684702823 -51 2703698\
    9006020672;3827249294363 -50 27036989006020616;27952873595853 -51 27036989006020609;118245\
    86513741 -51 27036989006020608;-13611542413833 -50 27036989003956224;-2058360788725 -51 27\
    036989003927552;-996413858899 -47 27036989003923968;-1855984064459 -51 27036989003923520;-\
    35559189543441 -51 27036989003923464;-2040874824867 -48 27036989003923457;-46509463850933 \
    -51 27036989003923456;6804709152201 -51 27036988999761920;1339375356519 -50 27036988999733\
    248;-1765205895291 -49 27036988999729664;4839907852263 -51 27036988999729216;-94821741524\
    5 -47 27036988999729160;-91166721783 -49 27036988999729153;-2953352726043 -51 270369889997\
    29152;-13420856330767 -51 27036988997636096;6016127228561 -51 27036988997632064;-420890426\
    873 -49 27036988997632001;2892891190829 -51 27036988997632000;7268841543765 -50 2703698899\
    5538944;2048225712441 -51 27036988995535360;3394371330875 -50 27036988995534912;3459735771\
    331 -50 27036988995534856;5970373699385 -50 27036988995534849;6459384824241 -51 2703698899\
    5534848;2873499813487 -50 27036988989276160;-19391416994285 -51 27036988989243456;-1621218\
    83471 -46 27036988989243393;859058746219 -48 27036988989243392;4898266586061 -50 270369889\
    87179008;2351834690603 -49 27036988987146752;-2287812406745 -51 27036988987146304;-4556657\
    826161 -51 27036988987146248;-5190165941793 -50 27036988987146241;6867265929105 -50 270369\
    88987146240;-4593171156081 -51 27036988871835648;-10334727140007 -50 27036988871806976;-78\
    11475258905 -51 27036988871803392;19276580768215 -50 27036988871802944;2270188670125 -49 2\
    7036988871802888;-283748263225 -48 27036988871802881;-570345085141 -48 27036988871802880;-\
    8354234238573 -51 27036988869738496;6423383131763 -51 27036988869709824;-62120516909 -46 2\
    7036988869706240;-7462151564755 -50 27036988869705792;3473651513497 -50 27036988869705736;\
    143265223215 -46 27036988869705729;12256067537523 -50 27036988869705728;6448479986473 -51 \
    27036988865544192;12898077615209 -51 27036988865515520;-5884363869055 -50 2703698886551193\
    6;-12177177308715 -51 27036988865511488;-4249253785741 -50 27036988865511432;125174249447\
    3 -49 27036988865511425;-7477578032911 -51 27036988865511424;-1436809974343 -51 2703698886\
    3447040;2325459937205 -50 27036988863418368;4458615178075 -50 27036988863414784;-111971815\
    18847 -51 27036988863414336;-11644151470765 -51 27036988863414280;12811575282069 -51 27036\
    988863414273;7469525831277 -50 27036988863414272;-1438300069001 -51 27036988861349888;-351\
    5907356413 -51 27036988861321216;17101823475151 -51 27036988861317632;17790788030797 -51 2\
    7036988861317184;12005743517051 -51 27036988861317128;-3305365056719 -51 27036988861317121\
    \x3b-12562803389177 -51 27036988861317120;-2023403554671 -51 27036988859224064;18849595232\
    71 -51 27036988859220032;-2885074077525 -51 27036988859219969;-4864169385887 -50 270369888\
    59219968;-60040429551 -45 27036988857126912;-2988484669813 -50 27036988857123328;-87838946\
    53763 -51 27036988857122880;-8218944007129 -51 27036988857122824;234928225823 -48 27036988\
    857122817;1087909240117 -50 27036988857122816;-1395414752501 -48 27036988855058432;1749726\
    7272929 -51 27036988855026176;24707760009715 -51 27036988855025728;6946769924591 -50 27036\
    988855025672;-134455925759 -45 27036988855025665;1075459878313 -47 27036988855025664;-4368\
    084489919 -50 27036988852961280;-6667377762077 -49 27036988852929024;17086838905965 -51 27\
    036988852928576;4297633859537 -50 27036988852928520;5949750900325 -51 27036988852928513;25\
    71504201919 -48 27036988852928512;7149922948447 -51 27036988850864128;-14724601386849 -50 \
    27036988850831424;-419984306977 -51 27036988850831361;-16294807712877 -51 2703698885083136\
    0;-12392283490287 -51 27036988848766976;3885562290173 -50 27036988848734720;-1124685548369\
    1 -51 27036988848734272;-5766105388993 -51 27036988848734216;-783333704569 -49 27036988848\
    734209;-25812368849933 -51 27036988848734208;-9684499709721 -50 27036988802600960;-7541253\
    356713 -51 27036988802597376;4307503206997 -49 27036988802596928;3000866298285 -51 2703698\
    8802596872;9338191569311 -51 27036988802596865;6191669358237 -50 27036988802596864;-734005\
    5143563 -51 27036988798406656;12331320834903 -51 27036988798402624;-795806240871 -48 27036\
    988798402561;-7080762150709 -50 27036988798402560;-5910086799351 -50 27036988785852416;-95\
    03813752385 -51 27036988785820160;1874591885369 -51 27036988785819712;19631045979681 -51 2\
    7036988785819656;13160846616141 -51 27036988785819649;-6492758207681 -51 27036988785819648\
    \x3b2445757558163 -50 27036988781658112;-1152450472817 -48 27036988781625856;-264931217822\
    09 -51 27036988781625408;1499796663121 -49 27036988781625352;618294373121 -49 270369887816\
    25345;-200435363081 -48 27036988781625344;2710188046047 -49 27036987395411968;-83422872181\
    95 -49 27036987395407936;923717756531 -49 27036987395407873;7480661832075 -50 270369873954\
    07872;6670464796065 -51 27036987393314816;2485148171703 -49 27036987393311232;-16247819223\
    219 -51 27036987393310784;-16855772280165 -51 27036987393310728;-9593242811309 -51 2703698\
    7393310721;6726449437367 -51 27036987393310720;-4089155810985 -50 27036987259097088;346466\
    82271703 -51 27036987259093504;-11840097824463 -51 27036987259093056;-14702194613527 -51 2\
    7036987259093000;-3547105491877 -51 27036987259092993;-38243172697815 -51 2703698725909299\
    2;-926091999149 -48 27036987254902784;1411541042185 -50 27036987254898752;-5646019469073 -\
    51 27036987254898689;-805056495259 -50 27036987254898688;4843667592705 -48 270369868585697\
    28;-5623261472223 -49 27036986858541056;-21839568844241 -51 27036986858537472;-31918807641\
    59 -49 27036986858537024;-2985301166141 -51 27036986858536968;1799230908483 -48 2703698685\
    8536961;10234752163707 -51 27036986858536960;16405693990207 -50 27036986856472576;-1042030\
    2513199 -51 27036986856443904;-4746657274541 -50 27036986856440320;8370084228535 -51 27036\
    986856439872;81529302673 -48 27036986856439816;2419046882495 -50 27036986856439809;7423773\
    98439 -50 27036986856439808;4381426965573 -51 27036986852278272;-4668318352049 -51 2703698\
    6852249600"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 5760).take 421) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows).drop
        128).take 421 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 128 421
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9604).take 107) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows).drop
        388).take 107 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.one 388 107 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 528
    (certificateNumeral% "877833429066113810293907913525389774158057751389122822101408242258802\
    1989741495329131638063626280147990721232694023658621047999423777257977394458452411016924\
    4939857321751713893521598954125815270230039359938961016859806060009700792922655023970368\
    2632793394600408026866970346571325229236397032983664693084160")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 5760).take 421)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9604).take 107)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice025



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-24625000692795 -51 27036986852246016\
    \x3b2814866401107 -49 27036986852245568;-17922712259739 -51 27036986852245512;289546417388\
    3 -50 27036986852245505;24956354617595 -51 27036986852245504;339182567279 -49 270369868501\
    52448;-2183061514297 -51 27036986850148416;-258627368457 -48 27036986850148353;45461851217\
    7 -47 27036986850148352;-6430382958269 -51 27036986848055296;-729190992881 -50 27036986848\
    051712;12385610581833 -51 27036986848051264;312987835525 -46 27036986848051208;17511897871\
    65 -51 27036986848051201;-8003776378119 -50 27036986848051200;-7627604067987 -50 270369868\
    41792512;25142046491187 -51 27036986841759808;-16062613229207 -51 27036986841759745;-33165\
    97605143 -49 27036986841759744;21902049194093 -51 27036986839695360;4582150456207 -50 2703\
    6986839663104;19306782799277 -51 27036986839662656;3180436182441 -51 27036986839662600;-41\
    84397222647 -51 27036986839662593;1759910927437 -48 27036986839662592;-10848751099219 -51 \
    27036986724352000;1310603376807 -49 27036986724323328;536729928597 -49 27036986724319744;5\
    65257966215 -47 27036986724319296;-2030700234591 -51 27036986724319240;2660783178531 -51 2\
    7036986724319233;-10810866171143 -51 27036986724319232;26493993841083 -51 2703698672225484\
    8;166796991299 -48 27036986722226176;10162152725021 -51 27036986722222592;1100577985491 -5\
    1 27036986722222144;-22336321469223 -51 27036986722222088;8539000527611 -51 27036986722222\
    081;8589223418079 -49 27036986722222080;-6345364122309 -51 27036986718060544;167478839740\
    3 -50 27036986718031872;1808930516335 -50 27036986718028288;120670141433 -48 2703698671802\
    7840;-15690583661655 -51 27036986718027784;647292982725 -49 27036986718027777;-33658470880\
    7 -48 27036986718027776;-646896043379 -48 27036986715963392;8375340443337 -50 270369867159\
    34720;-13170563424239 -51 27036986715931136;-2990814601191 -51 27036986715930688;513590157\
    6569 -51 27036986715930632;-5095666270789 -50 27036986715930625;-5635556513211 -51 2703698\
    6715930624;-104318733839 -46 27036986713866240;-3096193707489 -50 27036986713837568;-95446\
    67051985 -49 27036986713833984;-24671336645459 -51 27036986713833536;4634944610031 -51 270\
    36986713833480;4542441162247 -50 27036986713833473;-6194323890005 -51 27036986713833472;37\
    81421770435 -50 27036986711740416;6172865744343 -51 27036986711736384;-8447339026729 -51 2\
    7036986711736321;8800114754223 -51 27036986711736320;2216545204919 -51 27036986709643264;-\
    4466321634211 -51 27036986709639680;-9529922009531 -51 27036986709639232;-613422260307 -4\
    8 27036986709639176;961169698005 -48 27036986709639169;-787235799791 -49 27036986709639168\
    \x3b162542429785 -45 27036986707574784;-15873919205007 -51 27036986707542528;1384514865050\
    9 -51 27036986707542080;70153602725 -50 27036986707542024;-11216384445391 -51 270369867075\
    42017;-4492633791097 -48 27036986707542016;5782729563553 -51 27036986705477632;14324796853\
    385 -50 27036986705445376;20805675378207 -50 27036986705444928;6540283540351 -50 270369867\
    05444872;2055817717535 -50 27036986705444865;81581379955 -43 27036986705444864;-5726624483\
    49 -50 27036986703380480;-3810545228923 -51 27036986703347776;1515520063601 -50 2703698670\
    3347713;-16319700675567 -51 27036986703347712;5771129200141 -51 27036986701283328;26304263\
    15717 -50 27036986701251072;4310001296017 -49 27036986701250624;1031989633331 -50 27036986\
    701250568;-4571724856573 -51 27036986701250561;8775938645697 -51 27036986701250560;-885497\
    2510993 -51 27036852171079680;-15364436511035 -51 27036852171047424;-1986588755859 -49 270\
    36852171046920;1293342658673 -51 27036852171046913;-562526325017 -51 27036852171046912;-68\
    01040694147 -51 27036851902644224;6398477114727 -51 27036851902615552;-9014445053123 -51 2\
    7036851902611968;35453921771301 -51 27036851902611520;-9504529039389 -51 27036851902611464\
    \x3b6786868530121 -51 27036851902611457;2893069088157 -51 27036851902611456;1548712302304\
    1 -51 27036851900547072;-3346556348385 -51 27036851900514816;-2537489365747 -49 2703685190\
    0514312;2217464603691 -49 27036851900514305;13592608599079 -51 27036851900514304;210971646\
    82399 -51 27036851894255616;2539936955471 -48 27036851894226944;843844486655 -50 270368518\
    94222912;-19104123941621 -51 27036851894222856;-291014343813 -48 27036851894222849;6106163\
    260643 -50 27036851894222848;-26221159593879 -51 27036851835535360;-10407019191073 -50 270\
    36851835506688;-2926504566723 -51 27036851835503104;674930303897 -50 27036851835502656;-32\
    520228157659 -51 27036851835502600;12752220093319 -51 27036851835502593;-11332696100151 -5\
    1 27036851835502592;-3952490158499 -50 27036851833438208;-5561655674913 -51 27036851833409\
    536;-1079247304659 -49 27036851833405952;-7889673988275 -51 27036851833405504;356520561988\
    9 -51 27036851833405448;5320626129075 -50 27036851833405441;34146847431199 -51 27036851833\
    405440;5034431810261 -51 27036851829243904;4527920119199 -51 27036851829211648;43925290162\
    49 -50 27036851829211144;-949109911283 -51 27036851829211137;-7344321975125 -51 2703685182\
    9211136;-55582847409 -49 27036851827146752;-1853721202055 -50 27036851827118080;6222653519\
    761 -50 27036851827114048;14856284636207 -51 27036851827113992;32362351744657 -51 27036851\
    827113985;19608637730097 -50 27036851827113984;-5395679650201 -51 27036851825049600;-42607\
    098907 -48 27036851825020928;5909735789253 -51 27036851825016896;-4370796535249 -51 270368\
    51825016840;-1701976153501 -50 27036851825016833;2044165612393 -51 27036851825016832;-1035\
    4856874531 -51 27036851701317632;935833241987 -50 27036851701285376;-17742194395357 -51 27\
    036851701284872;-5036173077727 -51 27036851701284865;-352191164599 -49 27036851701284864;-\
    4540543169361 -51 27036851692929024;-1617534455233 -51 27036851692900352;5837757852359 -5\
    0 27036851692896320;-14494303063279 -51 27036851692896264;-5473977304421 -51 2703685169289\
    6257;-6172259916225 -51 27036851692896256;-6714013160507 -51 27036851690831872;39200165428\
    93 -50 27036851690803200;4179708818171 -50 27036851690799168;-4596966799061 -51 2703685169\
    0799112;5804411474387 -51 27036851690799105;1040806243847 -50 27036851690799104;-740612486\
    6093 -50 27036851634208768;8220497476041 -50 27036851634176512;38435856078059 -51 27036851\
    634176008;3108653894851 -51 27036851634176001;-9101845673807 -50 27036851634176000;1197043\
    6749335 -51 27036851625820160;-4963509590191 -48 27036851625791488;-2773575028303 -50 2703\
    6851625787904;780859919217 -48 27036851625787456;22441719788555 -51 27036851625787400;-626\
    446674311 -49 27036851625787393;8042810015027 -50 27036851625787392;-2660406420393 -48 270\
    36851623723008;1970135059579 -51 27036851623694336;-2397056533657 -51 27036851623690752;-5\
    834192835245 -50 27036851623690304;176151430881 -51 27036851623690248;1993384343563 -51 27\
    036851623690241;4338689921437 -50 27036851623690240;-2719569241557 -51 27036851619528704;1\
    4002074960811 -51 27036851619496448;-6256393379019 -51 27036851619495944;6375170996525 -5\
    1 27036851619495937;-11831662943071 -51 27036851619495936;11348599879515 -50 2703685161743\
    1552;7324850990589 -51 27036851617399296;973034664295 -51 27036851617398792;1011517497774\
    3 -51 27036851617398785;9952646083919 -51 27036851617398784;4084123509783 -51 270368514999\
    91040;169431291627 -48 27036851499962368;29661704424759 -51 27036851499958784;-55142613092\
    53 -50 27036851499958336;-966331485479 -51 27036851499958280;4120754513849 -51 27036851499\
    958273;5835480894405 -48 27036851499958272;-9393160611401 -49 27036851497893888;7296589283\
    559 -51 27036851497865216;-583976622815 -46 27036851497861632;-11947608719695 -51 27036851\
    497861184;-1015913966797 -48 27036851497861128;-2107744033709 -48 27036851497861121;-26727\
    090885 -47 27036851497861120;39087378257321 -51 27036851493699584;-11261848121813 -51 2703\
    6851493670912;-4798331896617 -51 27036851493667328;682028538877 -49 27036851493666880;1693\
    008603829 -51 27036851493666824;101601056275 -49 27036851493666817;-23137424749847 -51 270\
    36851493666816;2405729227601 -50 27036851491602432;7705420766049 -50 27036851491573760;-17\
    43381183297 -51 27036851491570176;22233599006001 -51 27036851491569728;97178112573 -45 270\
    36851491569672;5461496755267 -50 27036851491569665;-12951064823553 -51 27036851491569664;3\
    887208658357 -51 27036851489505280;-5871390982447 -51 27036851489476608;-2899165814203 -5\
    1 27036851489473024;-4853646710705 -51 27036851489472576;-1399320157917 -48 27036851489472\
    520;188576724371 -45 27036851489472513;5259502957681 -50 27036851489472512;12087858356199 \
    -50 27036851485310976;8844361644579 -51 27036851485282304;6381571362919 -50 27036851485278\
    720;-9957993314973 -50 27036851485278272;1282903115073 -48 27036851485278216;-173487623134\
    75 -51 27036851485278209;-16907569669 -45 27036851485278208;-786605651739 -50 270368514832\
    13824;3192123252837 -50 27036851483185152;10513173175517 -50 27036851483181568;57334408612\
    21 -50 27036851483181120;-27597014226611 -51 27036851483181064;12305293380761 -50 27036851\
    483181057;-37182774179783 -51 27036851483181056;-13195823188445 -50 27036851481116672;-655\
    8613232861 -50 27036851481084416;-259232271511 -47 27036851481083912;50198406845 -48 27036\
    851481083905;14231396688077 -51 27036851481083904;-1267696206071 -51 27036851479019520;-43\
    1759040933 -51 27036851478990848;-3647414727565 -48 27036851478987264;-26987004598811 -51 \
    27036851478986816;3036541654393 -51 27036851478986760;-6616768516333 -50 27036851478986753\
    \x3b1259693477217 -48 27036851478986752;-6510470750453 -50 27036851365773312;-912542986742\
    9 -50 27036851365744640;-6060460547047 -50 27036851365741056;-5273040470861 -51 2703685136\
    5740608;-32803154944983 -51 27036851365740552;-17460791729049 -51 27036851365740545;-19906\
    837110003 -50 27036851365740544;554925524675 -51 27036851363676160;10067300862459 -51 2703\
    6851363647488;1771451637951 -51 27036851363643904;1416605430035 -50 27036851363643456;-268\
    5903583 -39 27036851363643400;-8976531427501 -50 27036851363643393;-51422983269 -48 270368\
    51363643392;-4511991693405 -51 27036851359481856;1864161871747 -49 27036851359453184;13025\
    373959 -51 27036851359449600;-14745489690185 -51 27036851359449152;-704679508579 -49 27036\
    851359449096;9604536371187 -51 27036851359449089;5684780745 -50 27036851359449088;71737182\
    68957 -51 27036851357384704;2218285521811 -48 27036851357356032;-21440283359 -43 270368513\
    57352000;-31925278088605 -51 27036851357351944;-3861110824075 -50 27036851357351937;-10049\
    368417779 -51 27036851357351936;-12207988782625 -51 27036851355287552;10309778687919 -51 2\
    7036851355258880;-438108787755 -47 27036851355254848;25166422457925 -51 27036851355254792;\
    7017155804541 -51 27036851355254785;4023011369113 -51 27036851355254784;-249754201379 -51 \
    27036851351093248;-3792610892893 -50 27036851351064576;2387388148603 -51 27036851351060544\
    \x3b-1910333432797 -49 27036851351060488;-1100721730703 -51 27036851351060481;138597395438\
    41 -51 27036851351060480;656689837543 -50 27036851348996096;-27083337320707 -51 2703685134\
    8967424;10139045383967 -51 27036851348963840;1209085769057 -51 27036851348963392;-30263473\
    73765 -48 27036851348963336;-5004518904493 -51 27036851348963329;6151531356511 -51 2703685\
    1348963328;19569031953281 -51 27036851346898944;6211235901421 -51 27036851346870272;-89629\
    1920645 -48 27036851346866688;-5596540363803 -51 27036851346866240;-407752465989 -49 27036\
    851346866184;-53829203447 -51 27036851346866177;-342799106859 -51 27036851346866176;180173\
    42361889 -51 27036851344801792;-10031128179443 -50 27036851344773120;12850293649815 -51 27\
    036851344769536;-8773312433675 -50 27036851344769088;-5159324573963 -49 27036851344769032;\
    -355841206133 -47 27036851344769025;-12646661514887 -51 27036851344769024;-7825296198463 -\
    50 27036851342704640;-1137420543125 -49 27036851342672384;564778458611 -49 270368513426718\
    80;2301847699887 -50 27036851342671873;-1731580502415 -51 27036851342671872;-1007142363994\
    5 -50 27036851340607488;1836089409805 -47 27036851340578816;-1649865749381 -51 27036851340\
    574784;11037934785169 -51 27036851340574728;1637996002453 -49 27036851340574721;-470411990\
    413 -49 27036851340574720;-44310723599503 -51 27036847808974848;-4409827619523 -51 2703684\
    7808970816;-11865546432721 -50 27036847808970753;-251553582153 -48 27036847808970752;64403\
    81172311 -50 27036847806906368;895539094129 -50 27036847806877696;7112588063637 -51 270368\
    47806874112;8346425720853 -51 27036847806873608;2095317329253 -50 27036847806873601;-40212\
    54312947 -49 27036847806873600;2969730483113 -49 27036847672688640;-3566211774815 -50 2703\
    6847672659968;-1075049600077 -50 27036847672656384;9757189062669 -51 27036847672655880;-31\
    07460018713 -49 27036847672655873;-6624893071109 -51 27036847672655872;-3786678994595 -50 \
    27036847339241472;22995213164431 -51 27036847339212800;452533381201 -51 27036847339209216;\
    26720633843 -48 27036847339208768;14004332442363 -51 27036847339208712;-1502156696363 -49 \
    27036847339208705;7310869030781 -50 27036847339208704;29125549308057 -51 27036847337144320\
    \x3b5042524192581 -49 27036847337115648;4266779357167 -50 27036847337112064;-181227046338\
    3 -51 27036847337111616;-6690701404219 -50 27036847337111560;11145220363213 -50 2703684733\
    7111553;26375527567891 -51 27036847337111552;6032348394259 -51 27036847332950016;236976121\
    5133 -50 27036847332921344;-149431094587 -48 27036847332917760;6715289277059 -51 270368473\
    32917312;3335895647477 -49 27036847332917256;-3363855741955 -50 27036847332917249;13787919\
    41975 -51 27036847332917248;-14109156358323 -50 27036847328727040;-10209257302787 -50 2703\
    6847328723008;1953816982303 -51 27036847328722945;-10380860577115 -49 27036847328722944;-2\
    270933214539 -49 27036847322464256;-12439229490355 -51 27036847322435584;155760999741 -47 \
    27036847322432000;-1935857387725 -48 27036847322431552;1656323304971 -51 27036847322431496\
    \x3b4561618876847 -51 27036847322431489;369420231893 -44 27036847322431488;21979814334815 \
    -51 27036847272132608;-22463220163697 -51 27036847272103936;-623807390327 -50 270368472721\
    00352;-11894655737403 -51 27036847272099904;22417762134989 -51 27036847272099848;-26717986\
    38237 -49 27036847272099841;32802804339111 -51 27036847272099840;7267824689595 -50 2703684\
    7270035456;10641991860651 -51 27036847270006784;7908335205737 -51 27036847270003200;985271\
    369289 -51 27036847270002752;20409991368089 -51 27036847270002696;4033257761479 -48 270368\
    47270002689;-2137684105775 -51 27036847270002688;-928137656357 -51 27036847265841152;20646\
    23848973 -49 27036847265812480;144336907529 -49 27036847265808896;181509101201 -47 2703684\
    7265808448;-5581277796713 -50 27036847265808392;1272330068743 -51 27036847265808385;299847\
    171753 -49 27036847265808384;-3508382664377 -51 27036847263715328;-3386175986043 -51 27036\
    847263711296;-15079295213 -50 27036847263711233;-40245983096237 -51 27036847263711232;9099\
    160615173 -51 27036847261646848;1394082157813 -48 27036847261618176;1136016714451 -49 2703\
    6847261614592;-112838815571 -50 27036847261614144;-1980003775257 -47 27036847261614088;-13\
    6314467991 -49 27036847261614081;8674976033111 -51 27036847261614080;3377479185727 -51 270\
    36847255355392;10863363039247 -51 27036847255326720;-10733018297749 -51 27036847255323136;\
    -3291713607149 -49 27036847255322688;-964886213791 -51 27036847255322632;-34853406665 -49 \
    27036847255322625;-1714005352237 -48 27036847255322624;545418175823 -46 27036847253258240;\
    10772785633719 -50 27036847253229568;-7230746250169 -51 27036847253225984;-1206594988391 -\
    51 27036847253225536;789284688401 -51 27036847253225480;-386330911445 -51 2703684725322547\
    3;3412079210121 -50 27036847253225472;22710972626435 -51 27036847205023744;8392303888807 -\
    50 27036847204995072;-4693369368163 -50 27036847204991040;-2299086816819 -49 2703684720499\
    0984;6919191413131 -51 27036847204990977;9574365001617 -50 27036847204990976;345206288046\
    5 -50 27036847202926592;-504230054273 -48 27036847202897920;-571272364139 -48 270368472028\
    94336;219111496003 -50 27036847202893888;-12121198729465 -50 27036847202893832;-1376858836\
    071 -49 27036847202893825;-10400386962827 -50 27036847202893824;1509334841809 -48 27036847\
    198732288;4802512116593 -51 27036847198703616;1960632295215 -50 27036847198699584;19395545\
    16997 -48 27036847198699528;9724829927989 -51 27036847198699521;8677878549371 -51 27036847\
    198699520;44193466418529 -51 27036847196635136;1876326730213 -50 27036847196606464;5021449\
    80853 -50 27036847196602880;3405082041021 -50 27036847196602432;20398870876835 -51 2703684\
    7196602376;-15058986275391 -51 27036847196602369;-14069047394419 -50 27036847196602368;181\
    63157335747 -50 27036847194537984;-15063166926271 -51 27036847194509312;-1263800610913 -4\
    9 27036847194505728;3339248210457 -51 27036847194505280;-2213844819547 -50 270368471945052\
    24;5128427899715 -50 27036847194505217;-42689653673 -48 27036847194505216;3504130775299 -5\
    0 27036847190315008;-13194501406541 -51 27036847190310976;-17745552220699 -51 270368471903\
    10913;15386895903813 -51 27036847190310912;-16139543075007 -51 27036847188246528;139251474\
    84647 -51 27036847188217856;8847614667337 -51 27036847188214272;-3794924750509 -51 2703684\
    7188213824;-14913711454445 -51 27036847188213768;-36446396528311 -51 27036847188213761;-64\
    20241908837 -51 27036847188213760;19236846137031 -51 27036847186149376;3627591065981 -51 2\
    7036847186120704;19193056881 -47 27036847186117120;824463263679 -51 27036847186116672;3415\
    241252777 -50 27036847186116616;2031173981411 -50 27036847186116609"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-1981950294945 -49 270\
    36847186116608;-10764496253753 -51 27036847184052224;3577055336879 -51 27036847184023552;-\
    15128972852355 -51 27036847184019520;-179264073637 -48 27036847184019464;10086319809697 -5\
    1 27036847184019457;13049379484373 -51 27036847184019456;799720115675 -47 2703684706870886\
    4;-227639140911 -51 27036847068680192;8425042331505 -51 27036847068676608;-22369331601 -4\
    3 27036847068676160;-602655095949 -49 27036847068676104;-2315111543813 -48 270368470686760\
    97;-30319780562303 -51 27036847068676096;-2069937270009 -51 27036847064485888;-15786541430\
    45 -49 27036847064481856;610682968175 -50 27036847064481793;3760706126961 -49 270368470644\
    81792;-4835207816753 -49 27036847054028800;-35312805966445 -51 27036847054000128;162406083\
    83913 -51 27036847053996544;-7089877816735 -51 27036847053996096;-5451768634035 -51 270368\
    47053996040;27848271290363 -51 27036847053996033;-1347754008325 -47 27036847053996032;-258\
    9797886273 -51 27036847051931648;-9425213025811 -49 27036847051902976;695540959615 -48 270\
    36847051899392;-727062797057 -50 27036847051898944;-3934344816687 -48 27036847051898888;-6\
    322385768801 -51 27036847051898881;-3540171173715 -47 27036847051898880;2097207684019 -49 \
    27036847049834496;2733218159727 -51 27036847049805824;4322206459855 -50 27036847049802240;\
    -423626612369 -48 27036847049801792;9497237903121 -50 27036847049801736;17759068860453 -5\
    1 27036847049801729;6726613662567 -51 27036847049801728;16536511601601 -51 270368470456115\
    20;-1744104820215 -50 27036847045607488;-883183950269 -50 27036847045607425;3768149667591 \
    -49 27036847045607424;15406315621285 -50 27036783109767168"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 6181).take 384) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows).drop
        37).take 384 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 37 384
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9711).take 219) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows).drop
        495).take 219 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 495 219
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 603
    (certificateNumeral% "634830448113738776596309880995258561969306458830015354207919781194566\
    2899758691597316589942853567692899408002510242245669396239080413957701566318812803070384\
    5814555933705372062990781703757013769840517223204441413372856283127368362857269531927233\
    29005476315823358498653734745136989638432623221800599977738320")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 6181).take 384)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9711).take 219)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice026



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "331125953151 -50 27036783109734912;82\
    96099236951 -51 27036783109734408;11252070551587 -51 27036783109734401;37278458076857 -51 \
    27036783109734400;-14351364581911 -51 27036783107670016;-9933821669243 -51 270367831076413\
    44;24112580335767 -51 27036783107637312;9837871827401 -51 27036783107637249;1057265634701\
    5 -51 27036783107637248;10094793817991 -50 27036783105572864;2620525343569 -51 27036783105\
    540608;-1261053437179 -48 27036783105540104;-2682884459181 -50 27036783105540097;-92686983\
    10753 -51 27036783105540096;-5262786559707 -48 27036782644199424;-99775431469 -46 27036782\
    644170752;18828922931679 -51 27036782644167168;134922564571 -50 27036782644166720;-1676102\
    9025493 -51 27036782644166664;1847302804545 -48 27036782644166657;3065732978337 -50 270367\
    82644166656;305518017419 -51 27036782640005120;-2062391031471 -51 27036782639976448;361707\
    06411179 -51 27036782639972416;-5482491303569 -50 27036782639972353;-8149456394725 -50 270\
    36782639972352;-1369247688621 -48 27036782635810816;-775864944271 -47 27036782635782144;-2\
    6941214786801 -51 27036782635778560;-6246332916987 -51 27036782635778112;-2940029971855 -5\
    0 27036782635778056;-2658987834859 -51 27036782635778049;-4966495754083 -49 27036782635778\
    048;-50259381635943 -51 27036782627422208;-852169058339 -47 27036782627389952;55781569781\
    9 -45 27036782627389448;2842772185797 -49 27036782627389441;-50709868826229 -51 2703678262\
    7389440;14096113551845 -51 27036782623227904;2841924399523 -49 27036782623195648;-30506566\
    903083 -51 27036782623195144;-10510377844265 -51 27036782623195137;21728212261785 -51 2703\
    6782623195136;-246065612219 -47 27036782621130752;-9754394580335 -51 27036782621102080;620\
    9541978053 -51 27036782621098048;-8913591815115 -50 27036782621097985;-10015220428881 -51 \
    27036782621097984;5007801863549 -51 27034515574652928;8497050680835 -50 27034515574624256;\
    -525230362541 -48 27034515574620224;-1099929611683 -49 27034515574620168;-921448767273 -5\
    0 27034515574620161;1349728445257 -47 27034515574620160;-6047974880415 -51 270345155704586\
    24;427969108907 -49 27034515570429952;-1411408416749 -51 27034515570426368;-1441698196759 \
    -51 27034515570425864;5612728914285 -51 27034515570425857;2070181059253 -50 27034515570425\
    856;-1711410764835 -50 27034515503349760;6663199994067 -51 27034515503321088;-350444824131\
    7 -50 27034515503317504;-125558709711 -46 27034515503317000;4671708176557 -51 270345155033\
    16993;-4873861283471 -51 27034515503316992;29335955520091 -51 27034515436240896;1654879157\
    721 -48 27034515436212224;4836138924677 -51 27034515436208640;-3072904851149 -50 270345154\
    36208192;24413977321307 -51 27034515436208136;1484397733737 -51 27034515436208129;99476246\
    56201 -50 27034515436208128;-7995642916369 -51 27034515434143744;3169085087657 -51 2703451\
    5434115072;-1725504536009 -48 27034515434111040;2693566798031 -50 27034515434110984;-40685\
    7633239 -51 27034515434110977;6796262409015 -50 27034515434110976;-9219473020093 -51 27034\
    515432046592;-1518787514169 -50 27034515432017920;2085302946763 -51 27034515432013888;3397\
    79003807 -51 27034515432013832;2313112780819 -50 27034515432013825;-6472663427475 -51 2703\
    4515432013824;22460007650803 -51 27034515239108608;3326000392975 -49 27034515239079936;-67\
    85413062487 -51 27034515239076352;340816753095 -48 27034515239075904;-473013231357 -50 270\
    34515239075848;9524572991993 -51 27034515239075841;-3225098672203 -50 27034515239075840;-1\
    2461669483599 -51 27034515234914304;-38524995690553 -51 27034515234885632;-22149978474119 \
    -51 27034515234882048;-3899962475387 -50 27034515234881544;-3935004000083 -51 270345152348\
    81537;34112631177287 -51 27034515234881536;16722711483981 -51 27034515232817152;2767728851\
    995 -51 27034515232788480;10505354072759 -51 27034515232784896;1968444091775 -51 270345152\
    32784392;3045963209279 -49 27034515232784385;2408751279829 -49 27034515232784384;583243496\
    9229 -51 27034515230720000;-1362926547475 -51 27034515230691328;941630582667 -47 270345152\
    30687744;439437582537 -51 27034515230687296;29606076863 -48 27034515230687240;-76318257880\
    11 -51 27034515230687233;-10316381867159 -51 27034515230687232;-5880769417891 -51 27034515\
    226525696;132244210677 -50 27034515226497024;4366113038281 -49 27034515226492992;307059429\
    8421 -51 27034515226492936;-383920210073 -49 27034515226492929;-5503859774357 -51 27034515\
    226492928;-22766522449 -50 27034515224428544;644949429873 -49 27034515224399872;-638536127\
    613 -49 27034515224396288;-4488691718637 -51 27034515224395784;1743905321709 -51 270345152\
    24395777;-2784630319535 -51 27034515224395776;20435576163499 -51 27034515167805440;1547883\
    825267 -50 27034515167776768;4152126982245 -51 27034515167773184;284965136783 -47 27034515\
    167772736;24069778505655 -51 27034515167772680;622636847303 -50 27034515167772673;-7277570\
    254623 -51 27034515167772672;4888143739675 -50 27034515165708288;-7612824648591 -51 270345\
    15165679616;-8754260993035 -51 27034515165675584;-1762306506989 -50 27034515165675528;-496\
    4479322855 -51 27034515165675521;15163467423881 -51 27034515165675520;-33464722347457 -51 \
    27034515163611136;-6567222762369 -50 27034515163582464;5764137813309 -51 27034515163578432\
    \x3b-22060411178951 -51 27034515163578376;9584261614079 -51 27034515163578369;-28546656891\
    41 -49 27034515163578368;6624321038191 -51 27034515157319680;-7832758253535 -51 2703451515\
    7291008;-21498273286407 -51 27034515157287424;2839123397755 -51 27034515157286976;-1448528\
    9074485 -51 27034515157286920;6371945248073 -50 27034515157286913;10968849200947 -50 27034\
    515157286912;-6489586598363 -50 27034515155222528;490078232231 -50 27034515155193856;-1229\
    3502257269 -51 27034515155189824;701909509845 -48 27034515155189768;-1643374726725 -50 270\
    34515155189761;-12898192913111 -51 27034515155189760;-11802282243839 -51 27034515100696576\
    \x3b33533586262087 -51 27034515100667904;-4324781726883 -49 27034515100664320;109621178869\
    9 -50 27034515100663872;-672333114691 -49 27034515100663816;-2935589012767 -51 27034515100\
    663809;-19853596681557 -51 27034515100663808;-19094841057967 -51 27034515098599424;-261017\
    082741 -51 27034515098570752;-1698734817127 -49 27034515098566720;-680328597311 -48 270345\
    15098566664;-18477890934015 -51 27034515098566657;-1369945310705 -50 27034515098566656;590\
    6853274615 -50 27034515096502272;-4607189288777 -50 27034515096473600;30312432062965 -51 2\
    7034515096469568;1008466667151 -50 27034515096469512;-6999643440141 -51 27034515096469505;\
    -3759635899357 -49 27034515096469504;12713286016255 -50 27034515090210816;-3087073790539 -\
    49 27034515090182144;-2835272671251 -50 27034515090178560;8853480724905 -51 27034515090178\
    112;8654076479273 -51 27034515090178056;-4380358213537 -51 27034515090178049;1611235483199\
    9 -51 27034515090178048;316055069611 -49 27034515088113664;2657830197885 -48 2703451508808\
    4992;-1727520049511 -48 27034515088080960;6020199246353 -50 27034515088080904;-34646985004\
    65 -49 27034515088080897;16940798391209 -51 27034515088080896;-1612746360217 -51 270345150\
    86016512;-2148181816299 -49 27034515085987840;2963175645903 -50 27034515085983808;32198984\
    28553 -51 27034515085983752;-1601904349003 -49 27034515085983745;-22426964038049 -51 27034\
    515085983744;-3339003437303 -51 27034514970673152;-3394779955839 -48 27034514970644480;-23\
    226005077605 -51 27034514970640896;20010679474777 -51 27034514970640448;-470246754411 -50 \
    27034514970640392;-3784276692167 -49 27034514970640385;15540404120567 -50 2703451497064038\
    4;-4214538032257 -49 27034514966478848;2282066416591 -51 27034514966450176;26396546257071 \
    -51 27034514966446592;-5877583063747 -50 27034514966446088;-7323769182657 -51 270345149664\
    46081;12777039973921 -51 27034514966446080;1534167858879 -51 27034514964381696;95269457046\
    67 -51 27034514964353024;2692165868505 -50 27034514964349440;-594659908493 -51 27034514964\
    348936;-8754713174513 -51 27034514964348929;1289551414709 -49 27034514964348928;-941174331\
    6769 -50 27034514962284544;-9879556967993 -51 27034514962255872;4234135323629 -51 27034514\
    962252288;-7005959904497 -50 27034514962251840;-8281602701601 -51 27034514962251784;447951\
    9334773 -51 27034514962251777;-1961118336593 -49 27034514962251776;-1891607548581 -49 2703\
    4514958090240;-471423985801 -49 27034514958061568;7725299623453 -50 27034514958057984;-108\
    43081918349 -51 27034514958057536;-3675513273129 -51 27034514958057480;-497387352105 -50 2\
    7034514958057473;-14350323105247 -50 27034514958057472;25299244542351 -51 2703451495599308\
    8;7342871640087 -51 27034514955964416;-14021130786745 -50 27034514955960832;3088713842205 \
    -49 27034514955960328;2144977274093 -50 27034514955960321;-2837789144499 -51 2703451495596\
    0320;-5092012156403 -51 27034514953895936;1881451331295 -47 27034514953867264;543300581040\
    3 -49 27034514953863680;5528579275975 -50 27034514953863232;-10504754010589 -50 2703451495\
    3863176;17109161751665 -50 27034514953863169;-14013907063899 -49 27034514953863168;4694294\
    012109 -50 27034514951798784;22503011286721 -51 27034514951770112;-22790473106857 -51 2703\
    4514951766528;4004715112175 -49 27034514951766080;-5523679513373 -50 27034514951766024;658\
    3688446859 -50 27034514951766017;54242883845761 -51 27034514951766016;14340366649889 -51 2\
    7034514949701632;10188299008745 -51 27034514949672960;-5166577456221 -50 27034514949668928\
    \x3b-713062624737 -50 27034514949668872;-658728405759 -50 27034514949668865;7726017363203 \
    -51 27034514949668864;-8407877606541 -51 27034514947604480;-23158252210085 -51 27034514947\
    575808;-1967020134559 -50 27034514947572224;-5633829133331 -50 27034514947571720;-22255840\
    75281 -51 27034514947571713;9507186344077 -51 27034514947571712;-462613211955 -49 27034514\
    899369984;-6765354791511 -49 27034514899341312;-9238912753017 -51 27034514899337728;-89119\
    53126263 -50 27034514899337280;-18284630083369 -51 27034514899337224;-188886663929 -48 270\
    34514899337217;1410615580677 -49 27034514899337216;5772970547619 -51 27034514897272832;114\
    9274380791 -50 27034514897244160;-3466784127223 -51 27034514897240128;-12252931146213 -51 \
    27034514897240072;7129940601817 -51 27034514897240065;2701578267223 -51 27034514897240064;\
    9245623760023 -51 27034514895175680;-17292209545343 -51 27034514895147008;1714573808209 -5\
    1 27034514895142976;5551349163431 -51 27034514895142920;1558244798665 -48 2703451489514291\
    3;-1473285537479 -50 27034514895142912;-3533447842853 -49 27034514888884224;3823476352937 \
    -49 27034514888855552;-2560744640879 -50 27034514888851968;17517129551353 -51 270345148888\
    51520;-5457282895991 -51 27034514888851464;1622358491835 -50 27034514888851457;14478190444\
    863 -51 27034514888851456;-4672184998511 -50 27034514886787072;9781908925821 -50 270345148\
    86758400;-15068510600651 -51 27034514886754368;18854308091861 -51 27034514886754312;486228\
    7568535 -51 27034514886754305;9745610861791 -50 27034514886754304;6240962923257 -49 270345\
    14884689920;4338756592925 -51 27034514884661248;-2893201140413 -51 27034514884657216;-2126\
    884060127 -49 27034514884657160;4672209246701 -50 27034514884657153;1937076886933 -47 2703\
    4514884657152;-2841097712801 -50 27034514880495616;-22078894475421 -51 27034514880466944;-\
    412025625045 -46 27034514880463360;24417622248923 -51 27034514880462912;793925067617 -49 2\
    7034514880462856;4401443442489 -51 27034514880462849;2070607414297 -48 27034514880462848;-\
    220347254059 -51 27034514878398464;-1735598618949 -51 27034514878369792;5792058692751 -51 \
    27034514878365760;12500956741431 -51 27034514878365704;-1637699283187 -51 2703451487836569\
    7;3024459815205 -51 27034514878365696;10063981286203 -51 27034506917609472;-3168844913019 \
    -49 27034506917580800;-12005381581839 -51 27034506917577216;-351537726269 -50 270345069175\
    76768;1421520859781 -50 27034506917576705;5826196358121 -51 27034506917576704;-11837346544\
    441 -50 27034506913386496;-369179024293 -49 27034506913382912;1219914794155 -50 2703450691\
    3382408;19750901627505 -51 27034506913382401;2320654970337 -51 27034506913382400;-25354709\
    58867 -49 27034506911318016;-2969754823701 -51 27034506911289344;-5465050015531 -49 270345\
    06911285760;-1180766905911 -50 27034506911285312;-348684287805 -47 27034506911285249;-5524\
    12942375 -48 27034506911285248;3795230753801 -50 27034506582065152;-1939245335297 -49 2703\
    4506582036480;-1269674852791 -48 27034506582032896;-2276454915759 -50 27034506582032448;-3\
    143377296321 -51 27034506582032392;-2250002683147 -49 27034506582032385;23212383816247 -5\
    1 27034506582032384;-23308420233185 -51 27034506577870848;-908931227291 -48 27034506577842\
    176;796095281357 -49 27034506577838592;-7233346827083 -51 27034506577838144;62145918733 -4\
    5 27034506577838088;-831118385127 -49 27034506577838081;21497574533729 -50 270345065778380\
    80;19328103381173 -51 27034506575773696;8522729346163 -51 27034506575745024;-3857420456954\
    7 -51 27034506575741440;-4812080498533 -51 27034506575740992;2209748732943 -49 27034506575\
    740936;-20516712792609 -51 27034506575740929;1163388998533 -46 27034506575740928;-50488117\
    29229 -50 27034506573647872;-7453394452619 -49 27034506573644288;8226127083757 -51 2703450\
    6573643784;4294756278271 -51 27034506573643777;-870918477611 -49 27034506573643776;5435368\
    662429 -51 27034506565287936;-512512218575 -45 27034506565259264;-1933122983261 -48 270345\
    06565255680;-2047015885181 -51 27034506565255232;10833952295045 -51 27034506565255176;2477\
    26764655 -48 27034506565255169;-6238983498661 -50 27034506565255168;-1324658142151 -50 270\
    34506514956288;9924489292743 -51 27034506514927616;6361077599145 -51 27034506514924032;698\
    3780517761 -51 27034506514923528;810415973631 -50 27034506514923521;-52577713145 -46 27034\
    506514923520;526030914691 -51 27034506510761984;-120688648123 -48 27034506510733312;260229\
    9775893 -51 27034506510729728;17434502410517 -51 27034506510729224;-1553102744569 -49 2703\
    4506510729217;17035479973339 -51 27034506510729216;-9332974394019 -51 27034506508664832;67\
    33109979421 -51 27034506508636160;8795163804973 -51 27034506508632576;1788174709757 -49 27\
    034506508632128;13346857147869 -51 27034506508632072;17831596165729 -51 27034506508632065;\
    -5571958226907 -51 27034506508632064;-6992575986407 -50 27034506506567680;-12239588275981 \
    -51 27034506506539008;-34765319530703 -51 27034506506535424;2846228721961 -51 270345065065\
    34976;516409939607 -49 27034506506534920;-20998057933341 -51 27034506506534913;78846340703\
    11 -51 27034506506534912;4338892717295 -51 27034506502344704;3197675862993 -50 27034506502\
    341120;-938513154237 -51 27034506502340616;-806268450079 -47 27034506502340609;86562281784\
    63 -51 27034506502340608;8799100963731 -50 27034506498179072;48716934915 -47 2703450649815\
    0400;-6874501212817 -50 27034506498146816;-17732826557723 -51 27034506498146368;5290929925\
    383 -49 27034506498146312;9213278756659 -51 27034506498146305;-1976678812095 -48 270345064\
    98146304;2948304957877 -50 27034506496081920;5936730114157 -51 27034506496053248;-90594697\
    74453 -51 27034506496049664;2689283799367 -51 27034506496049160;14395877399989 -51 2703450\
    6496049153;3314862214367 -50 27034506496049152;-9662172486443 -50 27034506380738560;588722\
    2713675 -51 27034506380709888;633997957599 -48 27034506380706304;-783797427259 -51 2703450\
    6380705856;7586246538041 -51 27034506380705800;-343658740757 -46 27034506380705793;-652865\
    5447383 -49 27034506380705792;3081162408705 -51 27034506376544256;3587096107363 -51 270345\
    06376515584;2420936332203 -49 27034506376512000;-292161768695 -46 27034506376511552;183594\
    3178241 -51 27034506376511496;13408853872791 -51 27034506376511489;-3654606317883 -49 2703\
    4506376511488;4567344451643 -51 27034506374447104;-38593926480737 -51 27034506374418432;-3\
    011614186609 -50 27034506374414848;-6095805678633 -50 27034506374414400;394240956743 -50 2\
    7034506374414344;23042999620893 -51 27034506374414337;-40059793973585 -51 2703450637441433\
    6;2299144204891 -47 27034506372349952;2579463221225 -49 27034506372321280;-254154174837 -5\
    0 27034506372317696;-2159112209869 -50 27034506372317248;-6892959904815 -51 27034506372317\
    192;470306242633 -51 27034506372317185;8794898991249 -51 27034506372317184;-1633607563201 \
    -49 27034506368155648;80788905967 -48 27034506368126976;8523364597519 -51 2703450636812339\
    2;6352508357141 -51 27034506368122944;248311808847 -48 27034506368122888;-19488091674411 -\
    51 27034506368122881;-13078598180069 -50 27034506368122880;11805759311829 -51 270345063660\
    29824;-7714102311889 -51 27034506366026240;2610003055107 -50 27034506366025736;31416079678\
    1 -49 27034506366025729;-18382597247343 -50 27034506366025728;13983890590449 -51 270345063\
    63961344;2102515067161 -50 27034506363932672;6788728445091 -48 27034506363929088;-26870321\
    0113 -51 27034506363928640;757586264363 -50 27034506363928584;922815351823 -47 27034506363\
    928577;-9039489146903 -50 27034506363928576;-8113879109397 -51 27034506361864192;397482323\
    7077 -51 27034506361835520;9279000090703 -50 27034506361831936;1436500112573 -51 270345063\
    61831488;-318675646745 -45 27034506361831432;9650189780077 -50 27034506361831425;454708006\
    20913 -51 27034506361831424;-9894628161631 -51 27034506357669888;-11838928610375 -51 27034\
    506357641216;15865333669279 -51 27034506357637632;134661776045 -47 27034506357637184;47762\
    7510503 -49 27034506357637128;-5819231678347 -51 27034506357637121;12058330869631 -50 2703\
    4506357637120;-9957775945783 -51 27034506313601024;475121174999 -47 27034506313597440;1775\
    7951363097 -51 27034506313596936;-252031760689 -50 27034506313596929"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-2470200903973 -51 27\
    034506313596928;24028965856887 -51 27034506307338240;-44142224274591 -51 27034506307309568\
    \x3b-121867776651 -49 27034506307305984;1259769603155 -51 27034506307305536;-139759704969\
    7 -50 27034506307305480;2704568440785 -47 27034506307305473;5284787330497 -51 270345063073\
    05472;19942708729801 -50 27034506296852480;15146884093037 -51 27034506296823808;4448228513\
    83 -46 27034506296820224;187971501699 -50 27034506296819776;51379662977 -48 27034506296819\
    720;-24323280978497 -51 27034506296819713;32146853072797 -51 27034506296819712;11811685450\
    865 -51 27034506294755328;5017354042257 -51 27034506294726656;-6184615594653 -51 270345062\
    94723072;-513277545607 -49 27034506294722624;1203044541249 -50 27034506294722568;199580110\
    14377 -51 27034506294722561;12856173045525 -50 27034506294722560;-9723133904667 -50 270345\
    06290561024;-26485989460045 -50 27034506290532352;-796578363773 -51 27034506290528768;1656\
    331753173 -49 27034506290528320;9492457146313 -51 27034506290528264;-152469372407 -46 2703\
    4506290528257;-3121184289527 -50 27034506290528256;-17832934470867 -51 27034506288435200;7\
    007344463065 -51 27034506288431616;989623081527 -49 27034506288431112;-7726874718537 -51 2\
    7034506288431105;-5629392882577 -51 27034506288431104;8864235482069 -51 27034504971423744;\
    -2665928993519 -50 27034504971420160;-17648152269967 -51 27034504971419656;19015995329835 \
    -51 27034504971419648;14777002483491 -51 27034504770125824;718926809531 -49 27034504770097\
    152;-4791364464549 -50 27034504770093568;-7509511111025 -51 27034504770093120;467817075141\
    1 -51 27034504770093064;30881200715647 -51 27034504770093056"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 6565).take 347) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows).drop
        421).take 347 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.more (PrefixCheck338345.two 421 347 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9930).take 195) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows).drop
        202).take 195 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.one 202 195
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 542
    (certificateNumeral% "219629811721261487734203858308669449184062622874502099897042882822420\
    4278945173097546661486114983736493364264180246747206376546470749504663326060884820464529\
    5874613303689287111142777763522492509099681742617771887753071987979600471398019157178228\
    3694253263335842886856323108167873556956880720122027453753386")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 6565).take 347)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 9930).take 195)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice027



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "13941494291 -43 27034504765902848;329\
    9304284825 -50 27034504765899264;849165579681 -49 27034504765898760;1677510695123 -49 2703\
    4504765898752;994197269269 -49 27034504763834368;496906743471 -51 27034504763805696;108962\
    2380739 -50 27034504763802112;-2836992490005 -50 27034504763801664;-3466787695355 -51 2703\
    4504763801608;2419916283797 -50 27034504763801600;-2002039652263 -51 27034504434581504;-21\
    24979264009 -51 27034504434552832;-180858619003 -49 27034504434549248;10005924726027 -50 2\
    7034504434548800;114465037049 -46 27034504434548744;911220123549 -50 27034504434548736;515\
    8828921679 -51 27034504430387200;-1035132258255 -50 27034504430358528;-1950885444313 -49 2\
    7034504430354944;-1448096784121 -51 27034504430354496;-31607384717 -47 27034504430354440;1\
    6620006538115 -51 27034504430354432;129585915935 -51 27034504428290048;-5593452728295 -51 \
    27034504428261376;-3097288291865 -49 27034504428257792;-5855438767027 -51 2703450442825734\
    4;-15494630555761 -51 27034504428257288;-11401252761131 -51 27034504428257280;154996514535\
    5 -51 27034504367472640;709746060621 -49 27034504367443968;-812499759297 -51 2703450436744\
    0384;2122023629353 -50 27034504367439936;-985100183727 -49 27034504367439880;-496180092010\
    5 -50 27034504367439872;8993451357909 -50 27034504363278336;887803125661 -50 2703450436324\
    9664;2896522900613 -48 27034504363246080;6054281186081 -50 27034504363245632;285840818988\
    3 -50 27034504363245576;20498038336935 -51 27034504363245568;2237644220967 -51 27034504361\
    181184;5843557384799 -50 27034504361152512;1016330769733 -50 27034504361148928;-9810487948\
    51 -51 27034504361148480;10054279350665 -51 27034504361148424;-12883270207789 -51 27034504\
    361148416;-5118747411371 -51 27034504359084032;738108809 -51 27034504359055360;13605094797\
    499 -51 27034504359051776;11251827986955 -51 27034504359051328;-1610034431947 -50 27034504\
    359051272;3402851862757 -50 27034504359051264;690589452551 -51 27034504354861056;-21173591\
    74523 -50 27034504354857472;13135708475431 -51 27034504354856968;-108459532543 -47 2703450\
    4354856960;-883917583161 -48 27034504350695424;8918746693605 -51 27034504350666752;5368165\
    720463 -51 27034504350663168;-1802019550005 -49 27034504350662720;-2547628059125 -50 27034\
    504350662664;-656498544177 -48 27034504350662656;-8667007841637 -51 27034504348598272;5393\
    161762541 -50 27034504348569600;6454592811793 -51 27034504348566016;1827273277025 -51 2703\
    4504348565568;-15369931809863 -51 27034504348565512;4231243695013 -49 27034504348565504;41\
    59653834939 -50 27034504233254912;-3844729399973 -51 27034504233226240;670799358699 -47 27\
    034504233222656;5206628724693 -50 27034504233222208;-511651144577 -47 27034504233222152;-2\
    137521373547 -50 27034504233222144;-2759163823185 -51 27034504229060608;513407930851 -51 2\
    7034504229031936;-70828110299 -50 27034504229028352;4685304903407 -49 27034504229027904;66\
    85470570071 -50 27034504229027848;-5793394368237 -50 27034504229027840;-2340259078965 -51 \
    27034504226963456;798498009189 -48 27034504226934784;-5869695442043 -51 27034504226931200;\
    -10654137669033 -51 27034504226930752;4052452736059 -49 27034504226930696;-25698596813781 \
    -51 27034504226930688;-3030707201639 -50 27034504224866304;10208841895017 -50 270345042248\
    37632;1933358210791 -49 27034504224834048;-2521639069105 -50 27034504224833600;-3007436101\
    333 -51 27034504224833544;9028318546191 -51 27034504224833536;1594989132855 -50 2703450422\
    0672000;3919202595399 -51 27034504220643328;1685136881129 -49 27034504220639744;-146266082\
    43311 -51 27034504220639296;-21304225568535 -51 27034504220639240;540530662731 -48 2703450\
    4220639232;-10396907443 -50 27034504218546176;-1737654217569 -50 27034504218542592;2278319\
    964337 -51 27034504218542088;-932394322211 -49 27034504218542080;-4949771858961 -51 270345\
    04216477696;-1698121876887 -51 27034504216449024;-1020070526777 -51 27034504216445440;-155\
    04976618321 -51 27034504216444992;-450811570315 -47 27034504216444936;-21563478788605 -51 \
    27034504216444928;-9428685728947 -51 27034504214380544;-69218161541 -49 27034504214351872;\
    6063444169737 -51 27034504214348288;-2575448374805 -51 27034504214347840;-11290545176519 -\
    51 27034504214347784;-507033823253 -48 27034504214347776;-4904268952075 -49 27034504210186\
    240;-1686963127003 -51 27034504210157568;1671178823151 -51 27034504210153984;-30865678167 \
    -47 27034504210153536;-7609752882053 -51 27034504210153480;16630971367089 -51 270345042101\
    53472;-4904141618909 -51 27034378068590592;6502747759711 -51 27034378068561920;14704420741\
    91 -48 27034378068558336;4455057798367 -50 27034378068557888;-4442804730885 -50 2703437806\
    8557825;-363504788823 -49 27034378068557824;-16819337360703 -51 27034378064396288;-6784084\
    896665 -51 27034378064367616;1507730503957 -50 27034378064364032;-816426564437 -51 2703437\
    8064363528;52648988223 -48 27034378064363521;-446039846627 -50 27034378064363520;-12732466\
    935803 -51 27034378062299136;11385558170909 -50 27034378062270464;444784895995 -51 2703437\
    8062266880;2093568461065 -49 27034378062266432;-16942381054803 -51 27034378062266369;-1741\
    8400810345 -51 27034378062266368;-4497992010025 -49 27034378001481728;2211316062115 -48 27\
    034378001453056;-10759020637987 -50 27034378001449472;616924909947 -51 27034378001448968;4\
    756429079157 -51 27034378001448961;3301377368871 -51 27034378001448960;562120096131 -47 27\
    034377995190272;-3913147642783 -50 27034377995161600;29790107829637 -51 27034377995158016;\
    9617275833627 -51 27034377995157568;4209447493115 -51 27034377995157512;5619990778067 -50 \
    27034377995157505;17098939288567 -51 27034377995157504;-116923956711 -51 27034377993093120\
    \x3b-7509048720329 -50 27034377993064448;11856010880275 -50 27034377993060864;460207613144\
    1 -50 27034377993060360;-7790059382317 -51 27034377993060353;-3084544056811 -49 2703437799\
    3060352;-17169529409169 -51 27034377800155136;161638666125 -45 27034377800126464;548667783\
    1513 -51 27034377800122880;-3032078463011 -50 27034377800122376;-4052656973591 -51 2703437\
    7800122369;-1186794084881 -48 27034377800122368;10644513799167 -51 27034377793863680;-1418\
    5849574517 -50 27034377793835008;-19313402296777 -50 27034377793831424;-1147082063797 -51 \
    27034377793830976;11430945530757 -51 27034377793830920;6226664504157 -49 27034377793830913\
    \x3b27139298414595 -51 27034377793830912;24046681330427 -51 27034377791766528;53068110187 \
    -50 27034377791737856;-12115277211887 -50 27034377791734272;11626116557081 -51 27034377791\
    733768;-9165515163983 -50 27034377791733761;-5469441371633 -49 27034377791733760;-10709758\
    975133 -51 27034377785475072;-732779444691 -48 27034377785446400;-1266402489441 -50 270343\
    77785442816;410684710281 -50 27034377785442312;7353568079073 -51 27034377785442305;1384671\
    5683345 -50 27034377785442304;853286601989 -50 27034377733046272;-5325821887207 -51 270343\
    77733017600;-2440018528785 -50 27034377733014016;-382116225757 -48 27034377733013512;15271\
    524570181 -51 27034377733013505;-19202113594963 -51 27034377733013504;33558823180981 -51 2\
    7034377726754816;4297708161681 -51 27034377726726144;-12504644176373 -51 27034377726722560\
    \x3b25274035962907 -51 27034377726722112;-17871422912141 -51 27034377726722056;10938692629\
    13 -48 27034377726722049;2814687500969 -50 27034377726722048;287806269605 -50 270343777246\
    57664;10564186026077 -51 27034377724628992;3497131875051 -50 27034377724625408;-2572138844\
    8641 -51 27034377724624904;3319067983759 -51 27034377724624897;484136914849 -50 2703437772\
    4624896;-1025208476185 -50 27034377718366208;-6015228580275 -50 27034377718337536;-7969138\
    91425 -51 27034377718333952;-1244141041303 -50 27034377718333448;-840311648593 -46 2703437\
    7718333441;-12753349931641 -51 27034377718333440;-6894649663349 -50 27034377716269056;-226\
    2426380353 -51 27034377716240384;-13950489959519 -51 27034377716236800;1485929377223 -51 2\
    7034377716236296;3631795897077 -51 27034377716236289;-1236927421339 -47 27034377716236288;\
    3333988684397 -51 27034377598828544;5592877293127 -50 27034377598799872;-7143342982499 -5\
    0 27034377598796288;6287965907225 -50 27034377598795840;-856218473781 -49 2703437759879577\
    7;-8303269388673 -51 27034377598795776;-13056044468981 -50 27034377594634240;-137034791013\
    93 -51 27034377594605568;18711625454225 -51 27034377594601984;4178398828311 -51 2703437759\
    4601536;-43932872471 -44 27034377594601480;-4221097095209 -50 27034377594601473;-457072563\
    9751 -49 27034377594601472;613968476281 -48 27034377592537088;6401970333811 -50 2703437759\
    2508416;1309231986105 -49 27034377592504832;-1844629261107 -50 27034377592504384;-38498029\
    72613 -51 27034377592504321;-13181677437955 -51 27034377592504320;-126662530401 -48 270343\
    77590439936;2508745604707 -50 27034377590411264;56872574226615 -51 27034377590407680;-1383\
    8294348755 -51 27034377590407232;-3070116018701 -50 27034377590407176;15960094545923 -51 2\
    7034377590407169;4685912293681 -51 27034377590407168;40738124606693 -51 27034377584148480;\
    4512184224933 -51 27034377584119808;-12356330101301 -51 27034377584116224;303900719005 -4\
    9 27034377584115776;-3420940455615 -51 27034377584115720;7525042837973 -50 270343775841157\
    13;751473254233 -46 27034377584115712;-2887860395077 -49 27034377582051328;24856426306211 \
    -51 27034377582022656;11763448334009 -50 27034377582019072;-235358063073 -48 2703437758201\
    8624;-379750316875 -50 27034377582018568;461343423121 -46 27034377582018561;1143892511770\
    5 -51 27034377582018560;13176701886391 -51 27034377579954176;442849740875 -48 270343775799\
    25504;11157578136303 -51 27034377579921920;7361506578999 -51 27034377579921416;-6488812509\
    3 -49 27034377579921409;594044833033 -51 27034377579921408;-6252714066545 -50 270343775778\
    57024;-244744792127 -51 27034377577828352;3843057221213 -50 27034377577824768;-70376651984\
    97 -51 27034377577824320;-24211466518183 -51 27034377577824257;-361008086189 -50 270343775\
    77824256;-3332041250531 -49 27034377531719680;-21133589990197 -51 27034377531691008;-39641\
    9136061 -50 27034377531687424;1121288790335 -49 27034377531686920;1293414841905 -51 270343\
    77531686913;10618121711017 -50 27034377531686912;14604856543525 -50 27034377525428224;1171\
    100733541 -48 27034377525399552;-702261447969 -51 27034377525395968;-7029450008211 -51 270\
    34377525395520;37362333815 -50 27034377525395464;4282558739263 -50 27034377525395457;-2398\
    29724223 -45 27034377525395456;7370824692399 -51 27034377523331072;4676237597953 -51 27034\
    377523302400;13564956025157 -51 27034377523298816;4373094512421 -50 27034377523298312;-190\
    5816066929 -50 27034377523298305;-409821844585 -46 27034377523298304;-11354274381329 -51 2\
    7034377517039616;12173156714957 -50 27034377517010944;4891532482375 -51 27034377517007360;\
    14206972747969 -51 27034377517006856;10238389614023 -51 27034377517006849;17443830148849 -\
    51 27034377517006848;-20825951379655 -51 27034377514942464;-6873005900935 -50 270343775149\
    13792;-15489627320913 -51 27034377514910208;-2857163597479 -49 27034377514909704;-64554239\
    76083 -50 27034377514909697;-9411655287585 -51 27034377514909696;8050692377007 -51 2703437\
    7510748160;3935589203239 -50 27034377510719488;-15565768600319 -51 27034377510715904;-3890\
    8805777 -42 27034377510715456;-5879633286463 -51 27034377510715400;-22406701530179 -51 270\
    34377510715393;803240877603 -46 27034377510715392;6637542638639 -51 27034377508651008;7198\
    802834407 -50 27034377508622336;4501377232323 -50 27034377508618752;757933826683 -51 27034\
    377508618248;4384668394981 -51 27034377508618241;-1642907383113 -50 27034377508618240;1658\
    57046477 -47 27034377464610816;448952180277 -51 27034377464582144;-17708749819999 -51 2703\
    4377464578560;2363777121745 -49 27034377464578056;-4985529284391 -50 27034377464578049;253\
    5224635531 -49 27034377464578048;23459880015913 -51 27034377458319360;-13128013321965 -51 \
    27034377458290688;-9623593634675 -51 27034377458287104;-1043920671219 -50 2703437745828665\
    6;-296681061699 -47 27034377458286600;13946547045671 -51 27034377458286593;44557715397511 \
    -51 27034377458286592;14544091431379 -51 27034377456222208;-18916122369369 -50 27034377456\
    193536;455667795519 -51 27034377456189952;-1590781652997 -48 27034377456189448;-3956626180\
    929 -50 27034377456189441;-135574669565 -50 27034377456189440;5336657065099 -51 2703437744\
    9930752;-3924686847253 -50 27034377449902080;706938928491 -47 27034377449898496;1047051193\
    6855 -51 27034377449897992;235443404459 -46 27034377449897985;19002872237563 -50 270343774\
    49897984;-667180082287 -48 27034377447833600;-5972052816745 -51 27034377447804928;-3238045\
    418559 -51 27034377447801344;13193269570461 -51 27034377447800840;1442674024075 -51 270343\
    77447800833;9107118208043 -50 27034377447800832;-8581639106667 -51 27034377443639296;-1068\
    6856181573 -49 27034377443610624;-13551867599609 -51 27034377443607040;-9434079301013 -50 \
    27034377443606592;3802053449655 -51 27034377443606536;-724629466665 -49 27034377443606529;\
    -5969661404213 -51 27034377443606528;2569379908285 -50 27034377441542144;29489187547625 -5\
    1 27034377441513472;-9533206468965 -51 27034377441509888;2781928045605 -51 270343774415093\
    84;2653816560995 -48 27034377441509377;-301241058765 -50 27034377441509376;-1172513479747\
    9 -51 27034377439444992;6087319435101 -51 27034377439416320;23463858065713 -51 27034377439\
    412736;1563376523175 -50 27034377439412232;11634995734341 -51 27034377439412225;-140065805\
    00023 -51 27034377439412224;-8706349122209 -49 27034360821580288;-15648197476703 -51 27034\
    360821579840;1094710096753 -49 27034360821579777;1241344680187 -50 27034360821579776;-4935\
    083242423 -51 27034360813223936;429580601529 -49 27034360813195264;6907572093581 -51 27034\
    360813191680;161115515229 -47 27034360813191232;14254696388443 -51 27034360813191169;-2142\
    95826127 -50 27034360813191168;-15794656141321 -51 27034360553177088;-4757024612763 -49 27\
    034360553148416;-2917618871423 -50 27034360553144832;465920153189 -50 27034360553144384;37\
    14790544101 -51 27034360553144328;-119667745313 -50 27034360553144321;-7052650662737 -51 2\
    7034360553144320;-16635429416349 -51 27034360548950528;-3476906271211 -49 2703436054895008\
    0;-15689765990947 -51 27034360548950017;-1487571743381 -50 27034360548950016;-108442782852\
    07 -51 27034360544788480;-1561026879229 -49 27034360544759808;-492322584751 -51 2703436054\
    4756224;-6193594520807 -51 27034360544755776;1870678196219 -51 27034360544755713;-16199141\
    023877 -51 27034360544755712;-17689531441159 -51 27034360536399872;-4389119230071 -50 2703\
    4360536371200;-12082095728789 -51 27034360536367616;3298808102769 -50 27034360536367168;-4\
    368929764737 -50 27034360536367105;217882973223 -48 27034360536367104;-972794514575 -49 27\
    034360418959360;105746897395 -48 27034360418930688;11527672332393 -51 27034360418927104;-2\
    2906891710605 -51 27034360418926656;-506942305715 -50 27034360418926600;663024395959 -51 2\
    7034360418926593;-1006908765419 -48 27034360418926592;1374910565261 -49 27034360414765056;\
    -5661764792499 -49 27034360414736384;-4349915149395 -49 27034360414732800;-29374814413781 \
    -51 27034360414732352;1710499299467 -50 27034360414732296;-335518634165 -46 27034360414732\
    289;-12595458368351 -51 27034360414732288;-367706919423 -46 27034360410570752;153838389607\
    9 -50 27034360410542080;-26588743037091 -51 27034360410538496;5061611328791 -51 2703436041\
    0538048;1978226383547 -50 27034360410537992;-10111380637191 -51 27034360410537985;-7581035\
    691689 -51 27034360410537984;6497769932803 -51 27034360404247040;-2489533791165 -48 270343\
    60404246592;-4868227456183 -51 27034360404246529;-374755227313 -46 27034360404246528;66060\
    12267341 -51 27034360402182144;2017891019027 -51 27034360402153472;8929455049129 -51 27034\
    360402149888;2424169386767 -51 27034360402149440;503585124075 -48 27034360402149384;-11673\
    1240821 -51 27034360402149377;18329299440489 -51 27034360402149376;30031346693599 -51 2703\
    4360397987840;2577326941055 -51 27034360397959168;-6665916654641 -51 27034360397955584;488\
    5276669295 -50 27034360397955136;-362859406805 -50 27034360397955080;-3810515113315 -51 27\
    034360397955073;12431365739011 -51 27034360397955072;14347091694919 -50 27034360343461888;\
    -51781396847065 -51 27034360343433216;-8260594634415 -51 27034360343429632;-3442998334525 \
    -51 27034360343429184;-4002785247827 -51 27034360343429128;-6604537353493 -51 270343603434\
    29121;1490654287193 -50 27034360343429120;6429840842233 -49 27034360335073280;4171826543 -\
    49 27034360335044608;-14361627864219 -51 27034360335041024;-9946603582361 -51 270343603350\
    40576;-6260445879883 -50 27034360335040520;6799987518091 -51 27034360335040513;-8931329987\
    083 -51 27034360335040512;17884118934783 -51 27034360330878976;7968512454291 -51 270343603\
    30850304;-4819788744025 -49 27034360330846720;444475745303 -50 27034360330846272;232080529\
    4007 -51 27034360330846216;-10951187466597 -51 27034360330846209;19247325168583 -51 270343\
    60330846208;2974650834579 -48 27034360328749568;-6669858724245 -51 27034360328749120;-3598\
    541989827 -51 27034360328749057;4080526689707 -51 27034360328749056;958672538019 -48 27034\
    360284741632;2163739110387 -49 27034360284712960;-11713526569883 -51 27034360284709376;285\
    18809556217 -51 27034360284708928;832812739475 -50 27034360284708872;9103402827645 -51 270\
    34360284708865;134406738305 -45 27034360284708864;-12131805149377 -51 27034360280547328;91\
    743605831 -43 27034360280518656;-1886092461537 -49 27034360280515072;8774211652507 -50 270\
    34360280514624;1808726926513 -51 27034360280514568;-9012255045587 -51 27034360280514561"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-8\
    59118489847 -49 27034360280514560;-1141154787779 -51 27034360278417920;2480290467417 -49 2\
    7034360278417472;-781320992355 -47 27034360278417409;-868100746569 -46 27034360278417408;-\
    12163669140111 -50 27034360276353024;-1741213133991 -50 27034360276324352;4656171479493 -4\
    9 27034360276320768;1022735529163 -47 27034360276320320;1218854031363 -50 2703436027632026\
    4;-6921819011169 -51 27034360276320257;-10465293347027 -49 27034360276320256;-176797485717\
    9 -48 27034360270061568;44428218966855 -51 27034360270032896;2697671434429 -51 27034360270\
    029312;-21529039387749 -51 27034360270028864;-14219846537583 -51 27034360270028808;-485046\
    8185203 -51 27034360270028801;-1897102479339 -50 27034360270028800;-6606255293875 -49 2703\
    4360267964416;4230306435915 -49 27034360267935744;-1629994729595 -49 27034360267932160;-42\
    59792533667 -50 27034360267931712;-456171062907 -51 27034360267931656;8801475035105 -51 27\
    034360267931649;-5187847601607 -51 27034360267931648;1006862532377 -48 27034360263770112;-\
    4926843978447 -49 27034360263741440;-9594856366449 -49 27034360263737856;-8727408590943 -4\
    9 27034360263737408;3544951028865 -50 27034360263737352;-1334342936737 -48 270343602637373\
    45;3147406392303 -48 27034360263737344;-26245276557443 -51 27034360261672960;20352434599 -\
    46 27034360261644288;17222973582187 -51 27034360261640704;1447059059427 -49 27034360261640\
    256;14090342866875 -51 27034360261640200;-4656125619737 -51 27034360261640193;-14168718668\
    315 -51 27034360261640192;-2867961881923 -50 27034360259575808;29472414569685 -51 27034360\
    259547136;-6802721730769 -50 27034360259543552"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 6912).take 343) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows).drop
        256).take 343 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.two 256 343 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 10125).take 207) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows).drop
        397).take 207 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.two 397 207 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 550
    (certificateNumeral% "227139399936824386803373297282318046568344013960991473663455325800952\
    5798085401638976453210432083797062945109907153596496767925852641173496180125331658264408\
    0002353357168456281135805223784530468039576970471212106410993483046487675236939061406746\
    644413734425853496553329236727104332454162993578830996278609153")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 6912).take 343)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 10125).take
      207) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice028



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-4060783782365 -51 27034360259543104;\
    10265940902201 -51 27034360259543048;-3164024551 -44 27034360259543041;-19211338857999 -5\
    1 27034360259543040;11389796177709 -51 27025925568757760;-23093771268843 -51 2702592556872\
    9088;-1521181970013 -50 27025925568725504;3300000673707 -50 27025925568725000;-61619582401\
    1 -51 27025925568724993;-12826618629401 -51 27025925568724992;-382962420431 -49 2702592556\
    6660608;15398616125489 -51 27025925566631936;224999191717 -50 27025925566628352;-178241693\
    42507 -51 27025925566627904;746828479013 -50 27025925566627841;-4089670342709 -51 27025925\
    566627840;-1857581909445 -50 27025925499551744;5475320428051 -51 27025925499523072;-990917\
    2530231 -51 27025925499519488;1496043873317 -48 27025925499519040;1202224894167 -51 270259\
    25499518984;1489123316157 -49 27025925499518977;-5504048492763 -51 27025925499518976;-1563\
    510612561 -50 27025925497454592;9034456445601 -51 27025925497425920;9143236184251 -51 2702\
    5925497422336;-2474913063977 -51 27025925497421832;3274007911067 -51 27025925497421825;747\
    064646037 -48 27025925497421824;-339513206479 -45 27025925367431168;2621972940521 -49 2702\
    5925367402496;-711159505459 -51 27025925367398912;-3815095475375 -51 27025925367398464;265\
    9542946777 -51 27025925367398408;3595875344783 -50 27025925367398401;3078659660469 -51 270\
    25925367398400;-7280995980427 -49 27025925365334016;-5488338438563 -49 27025925365305344;2\
    245932991195 -49 27025925365301760;-3060666479623 -50 27025925365301312;-1950683612309 -5\
    1 27025925365301249;-499194737075 -49 27025925365301248;-26022692998595 -51 27025925363236\
    864;12739898013285 -51 27025925363208192;-32482266543 -42 27025925363204608;-145114727656\
    5 -49 27025925363204160;-2802119091917 -49 27025925363204104;13053920500969 -51 2702592536\
    3204097;-16608132941919 -51 27025925363204096;-10051578209513 -51 27025925361139712;103747\
    9751419 -49 27025925361111040;-5128239912589 -51 27025925361107456;2035698164803 -51 27025\
    925361106952;-4531462781041 -50 27025925361106945;-8310278226435 -50 27025925361106944;-95\
    54773304441 -51 27025925359042560;6109766039527 -51 27025925359013888;-4505018491261 -50 2\
    7025925359010304;139197791641 -51 27025925359009856;-16374223541557 -51 27025925359009793;\
    -1481924242083 -48 27025925359009792;2588910020531 -50 27025925231116288;-2476422662775 -5\
    0 27025925231087616;-239785637873 -47 27025925231084032;-640556205105 -49 2702592523108358\
    4;-1611772008049 -49 27025925231083528;-19590368373535 -51 27025925231083521;-651594249238\
    5 -50 27025925231083520;8621329839059 -51 27025925229019136;2670773031795 -50 270259252289\
    90464;3013909692665 -49 27025925228986880;-24023253905147 -51 27025925228986376;-165342586\
    34185 -51 27025925228986369;481616054743 -48 27025925228986368;-6022186837385 -51 27025925\
    224824832;-547921105061 -48 27025925224796160;-12659407651581 -51 27025925224792576;-15371\
    914353909 -51 27025925224792128;2413307166781 -49 27025925224792072;43188415423341 -51 270\
    25925224792065;-3355034410337 -48 27025925224792064;-12380108752623 -51 27025925220630528;\
    -2528469055311 -50 27025925220601856;-1152734321689 -50 27025925220598272;-8096648220585 -\
    51 27025925220597768;-6956246831679 -51 27025925220597761;2394607104661 -51 27025925220597\
    760;-869094257913 -50 27025925098995712;1682128975587 -49 27025925098967040;-604821321599 \
    -49 27025925098963456;12365778671903 -51 27025925098963008;-223084539139 -48 2702592509896\
    2952;-9912803501531 -51 27025925098962945;-54728667951293 -51 27025925098962944;1270550684\
    57 -50 27025925096898560;-2228025543189 -50 27025925096869888;-6154370104823 -51 270259250\
    96866304;-1978993498603 -48 27025925096865856;948650602811 -47 27025925096865793;181667058\
    1347 -48 27025925096865792;-10838654022227 -51 27025925094801408;-2929361234461 -50 270259\
    25094772736;5691809985675 -51 27025925094769152;-6185005315471 -50 27025925094768704;-1900\
    002986847 -49 27025925094768648;-140349044619 -48 27025925094768641;8939798674619 -51 2702\
    5925094768640;-53394790267 -43 27025925092704256;-893653617643 -47 27025925092675584;99705\
    91410951 -50 27025925092672000;-8042247114073 -51 27025925092671552;-9551013942325 -51 270\
    25925092671496;-267196479535 -51 27025925092671489;36848734014131 -51 27025925092671488;-1\
    493745279491 -49 27025925090607104;-1895530034515 -51 27025925090578432;-1078778945747 -5\
    1 27025925090574848;-11998165166707 -50 27025925090574400;7872684314385 -50 27025925090574\
    337;-515022856219 -46 27025925090574336;3924394543259 -49 27025925086412800;1847292157999\
    9 -51 27025925086384128;-5027034367033 -51 27025925086380544;-1438496859493 -50 2702592508\
    6380096;-205057046265 -51 27025925086380040;2036476457923 -48 27025925086380033;3251705244\
    809 -51 27025925086380032;2788347603275 -51 27025925084315648;32627678975737 -51 270259250\
    84286976;401131050761 -49 27025925084283392;15754704183107 -50 27025925084282888;331115566\
    8015 -49 27025925084282881;1134782868181 -49 27025925084282880;-15399740773299 -50 2702592\
    5082218496;-2517460511121 -50 27025925082189824;221497403517 -51 27025925082186240;-107957\
    0373575 -51 27025925082185792;-4467423565749 -51 27025925082185729;-2698106478567 -50 2702\
    5925082185728;21331168433819 -50 27025925029789696;-7474438289665 -50 27025925029761024;75\
    72736675719 -51 27025925029757440;-41384470045 -48 27025925029756992;-84119362817 -45 2702\
    5925029756936;-2876405953259 -51 27025925029756929;-3174846124793 -49 27025925029756928;-3\
    027992227211 -50 27025925027692544;8492382615289 -50 27025925027663872;-6264259032547 -51 \
    27025925027660288;-4927110833883 -51 27025925027659784;-3294801384393 -49 2702592502765977\
    7;24001433583263 -51 27025925027659776;2816615432043 -50 27025925023498240;24854346788997 \
    -51 27025925023469568;13721493602787 -51 27025925023465984;1166125528669 -49 2702592502346\
    5536;8370998095279 -51 27025925023465480;941375889915 -50 27025925023465473;-613196072124\
    5 -51 27025925023465472;2216007145441 -50 27025925019303936;2891092880299 -48 270259250192\
    75264;-4576785277325 -51 27025925019271680;7804580641491 -50 27025925019271176;1171614023\
    3 -51 27025925019271169;4228763886177 -49 27025925019271168;-919382052743 -50 270259250151\
    09632;6313072631339 -50 27025925015080960;-34447382131771 -51 27025925015077376;3732863229\
    437 -51 27025925015076928;-7452920288163 -51 27025925015076872;-9144551733095 -50 27025925\
    015076865;-5678271355557 -49 27025925015076864;-21995408287051 -51 27025925013012480;14178\
    50770055 -50 27025925012983808;2031001410371 -49 27025925012980224;1124358711863 -51 27025\
    925012979720;14718854551947 -51 27025925012979713;-2289645678245 -49 27025925012979712;-30\
    39907063693 -50 27025924962680832;10103402209143 -51 27025924962652160;-2935253693913 -50 \
    27025924962648576;24096440775659 -51 27025924962648128;319289520357 -50 27025924962648072;\
    13511933850287 -51 27025924962648065;-195170677813 -48 27025924962648064;-78214574803 -51 \
    27025924960583680;6800559766737 -51 27025924960555008;-1271181313507 -50 27025924960551424\
    \x3b-15630723712799 -51 27025924960550920;-949424379641 -48 27025924960550913;379399076151\
    3 -50 27025924960550912;1321864870751 -47 27025924956389376;-36121942971491 -51 2702592495\
    6360704;13973801759135 -51 27025924956357120;-7127961805751 -50 27025924956356672;95372205\
    23963 -50 27025924956356616;-3068646864793 -49 27025924956356609;7417944987113 -51 2702592\
    4956356608;-3812537640495 -51 27025924952195072;5684743246581 -51 27025924952166400;200943\
    6564711 -49 27025924952162816;16228703430473 -51 27025924952162312;633672209237 -49 270259\
    24952162305;-9489764102751 -51 27025924952162304;441293352975 -50 27025924948000768;-47849\
    07186777 -50 27025924947972096;845414594715 -49 27025924947968512;-8033924996983 -50 27025\
    924947968064;4594980303251 -49 27025924947968008;-4893280681739 -51 27025924947968001;-259\
    38109359915 -51 27025924947968000;16881006362755 -51 27025924945903616;1209274202475 -50 2\
    7025924945874944;-11110773709083 -51 27025924945871360;-934605980377 -49 27025924945870856\
    \x3b765983682245 -46 27025924945870849;2037332115391 -48 27025924945870848;49983917071 -5\
    1 27025924943806464;-2999476231089 -51 27025924943777792;-11082258470891 -51 2702592494377\
    4208;-1147118368969 -50 27025924943773704;-7024919175517 -50 27025924943773697;-3420796446\
    3 -44 27025924943773696;4432245825235 -49 27025719343218688;29435734089031 -51 27025719343\
    186432;25215042307829 -51 27025719343185921;225922220693 -47 27025719343185920;-5148107802\
    85 -47 27025719339024384;-14787529384577 -50 27025719338995712;3901902299683 -49 270257193\
    38992128;30257327690757 -51 27025719338991624;-38072353018521 -51 27025719338991617;147960\
    29061303 -51 27025719338991616;-660412406649 -47 27025719209000960;11903177659111 -50 2702\
    5719208972288;11492190990043 -51 27025719208968704;16440549438815 -51 27025719208968200;-1\
    1868201923679 -51 27025719208968193;-687275475845 -51 27025719208968192;-50603361179 -50 2\
    7025719204806656;5904477695867 -50 27025719204777984;-540799774489 -46 27025719204774400;-\
    2733705573665 -49 27025719204773896;17391707815 -44 27025719204773889;589189405343 -48 270\
    25719204773888;-8314090559 -43 27025719137697792;6642656936197 -49 27025719137669120;42668\
    7450575 -46 27025719137665536;-569399132193 -50 27025719137665032;-2313836334897 -49 27025\
    719137665025;22033866042629 -51 27025719137665024;-920386820167 -49 27025719133503488;1871\
    540632321 -51 27025719133474816;12530374917103 -51 27025719133471232;-3464960002493 -50 27\
    025719133470728;107962527919 -46 27025719133470721;-2772399184419 -51 27025719133470720;27\
    3425403827 -47 27025719131406336;-520083631741 -46 27025719131374080;-866637687245 -47 270\
    25719131373569;-14986491221355 -51 27025719131373568;5920105076485 -51 27025719007674368;-\
    3702290457407 -51 27025719007645696;10086144803125 -51 27025719007642112;-7603313568963 -5\
    1 27025719007641608;-2112189954993 -51 27025719007641601;-19913985725201 -51 2702571900764\
    1600;-13750622970105 -51 27025719005577216;-4050329434983 -50 27025719005548544;-101391767\
    08437 -50 27025719005544960;2140624150629 -49 27025719005544456;2508262863113 -48 27025719\
    005544449;-5255487920007 -49 27025719005544448;2517353265091 -51 27025719003480064;-902582\
    748841 -48 27025719003451392;-10543155344573 -51 27025719003447808;4041094588939 -51 27025\
    719003447304;5121975267009 -51 27025719003447297;39209033942897 -51 27025719003447296;-429\
    1225075087 -50 27025718999285760;528465474197 -47 27025718999257088;5308977684489 -51 2702\
    5718999253504;31012212383665 -51 27025718999253000;-9200331994235 -50 27025718999252993;-5\
    328511886447 -50 27025718999252992;-1651676984789 -51 27025718997188608;7239515114615 -51 \
    27025718997159936;7338173591847 -51 27025718997156352;-15708200706463 -51 2702571899715584\
    8;-12135941451261 -51 27025718997155841;-8771613936987 -50 27025718997155840;1732266867934\
    9 -51 27025718995091456;777613278961 -50 27025718995059200;6787647143003 -49 2702571899505\
    8689;7332434334235 -50 27025718995058688;-13578895503971 -51 27025718992994304;12202492929\
    101 -51 27025718992965632;-1439670396169 -51 27025718992962048;-2603951416533 -51 27025718\
    992961544;-3896892385633 -49 27025718992961537;-4896383816177 -51 27025718992961536;-85063\
    340039 -48 27025718936371200;-1640972197537 -48 27025718936342528;-1676856767323 -48 27025\
    718936338944;-3127679989347 -51 27025718936338440;8170513341277 -51 27025718936338433;-469\
    3957454463 -51 27025718936338432;-1825899684137 -50 27025718930079744;255978509639 -48 270\
    25718930047488;1340720667989 -51 27025718930046977;-21244468631077 -51 27025718930046976;1\
    355111127441 -51 27025718925885440;-3068009770261 -51 27025718925856768;604252992575 -47 2\
    7025718925853184;-496760859203 -48 27025718925852680;3505100146983 -51 27025718925852673;9\
    928016007485 -50 27025718925852672;-1961694149433 -48 27025718806347776;383925331757 -49 2\
    7025718806319104;639249300237 -51 27025718806315520;746371637811 -47 27025718806315016;165\
    45162747533 -51 27025718806315009;2476705011605 -50 27025718806315008;4243152363817 -51 27\
    025718804250624;-3481582465117 -51 27025718804221952;1422812048795 -50 27025718804218368;-\
    6943227571391 -50 27025718804217864;1239886347449 -51 27025718804217857;-919100875407 -48 \
    27025718804217856;34166187949 -50 27025718802153472;-15106586007613 -51 27025718802124800;\
    -3450983274491 -49 27025718802121216;735054391649 -49 27025718802120712;6879334030863 -49 \
    27025718802120705;7440852980087 -49 27025718802120704;1394322140033 -47 27025718797959168;\
    545709795931 -49 27025718797930496;-32938462912683 -51 27025718797926912;12856378777143 -5\
    1 27025718797926408;-488417405117 -49 27025718797926401;14369286016981 -50 270257187979264\
    00;-8425229669345 -51 27025718795862016;-25147180374469 -51 27025718795833344;-11348821612\
    421 -51 27025718795829760;5983638940807 -51 27025718795829256;-10613446653789 -51 27025718\
    795829249;-116570074865 -49 27025718795829248;-1641099498273 -51 27025718793764864;-734119\
    776245 -48 27025718793736192;4385828461331 -49 27025718793732608;-939798093651 -46 2702571\
    8793732104;-19839957176269 -51 27025718793732097;-496319175919 -49 27025718793732096;-5063\
    929925967 -51 27025718791667712;-34447659095449 -51 27025718791639040;-31139257390089 -51 \
    27025718791635456;5708704301987 -50 27025718791634952;-4995546283967 -51 27025718791634945\
    \x3b-19697802412977 -51 27025718791634944;981110784807 -47 27025718789570560;-404504742026\
    1 -51 27025718789541888;24225821118925 -51 27025718789538304;-299396323309 -50 27025718789\
    537800;2676377182677 -51 27025718789537793;-3861459753219 -50 27025718789537792;6772120082\
    189 -51 27025718787473408;5226936544023 -51 27025718787441152;-2349982654559 -49 270257187\
    87440641;3944759307 -47 27025718787440640;776283978227 -51 27025718785376256;1116288002459\
    1 -51 27025718785347584;-142965414821 -51 27025718785344000;-5672999469421 -50 27025718785\
    343496;-12476660651695 -51 27025718785343489;-7864983709271 -49 27025718785343488;41638370\
    65321 -50 27025715115360256;2251503122685 -51 27025715115331584;1953896278329 -50 27025715\
    115328000;-15332052545371 -51 27025715115327552;1301393706017 -51 27025715115327489;488484\
    6542479 -50 27025715115327488;-6287706789569 -49 27025715113263104;4579494376067 -49 27025\
    715113234432;-7807987408707 -51 27025715113230848;-10098908683243 -51 27025715113230400;-7\
    63575866783 -51 27025715113230337;6838927874203 -50 27025715113230336;8431473095901 -51 27\
    025715048251392;5038596650603 -51 27025715048222720;-6162976604445 -50 27025715048219136;-\
    488896345091 -46 27025715048218688;7078900937183 -51 27025715048218625;3541303047783 -51 2\
    7025715048218624;4060038455901 -51 27025715046154240;-9101301729015 -51 27025715046125568;\
    -3420135098409 -50 27025715046121984;-11228253680171 -51 27025715046121536;675742013013 -5\
    1 27025715046121473;-10108916529837 -50 27025715046121472;-1112400111815 -50 2702571504405\
    7088;-10446276032561 -50 27025715044028416;-2602766122995 -51 27025715044024832;2503538000\
    1823 -51 27025715044024384;604522582137 -46 27025715044024321;-10601216810583 -49 27025715\
    044024320;-34616152869 -51 27025714914033664;-2594379519655 -49 27025714914004992;97407410\
    22819 -51 27025714914001408;1943899141149 -51 27025714914000960;11011893635997 -51 2702571\
    4914000897;1082750722951 -51 27025714914000896;34947298934189 -51 27025714911936512;131127\
    0686195 -48 27025714911907840;18389069850587 -51 27025714911904256;-22023140296801 -51 270\
    25714911903808;16362868224745 -51 27025714911903745;8548121872053 -51 27025714911903744;-2\
    2226701837739 -51 27025714909839360;25042805751799 -51 27025714909810688;3083673128321 -5\
    0 27025714909807104;-24785108994245 -51 27025714909806656;19252467789069 -51 2702571490980\
    6593;7734315954137 -50 27025714909806592;-11951093456309 -50 27025714905645056;-1047628953\
    6153 -50 27025714905616384;9788739953101 -51 27025714905612800;7449005918853 -51 270257149\
    05612352;4560140167363 -51 27025714905612289;1081500156413 -47 27025714905612288;452155616\
    869 -49 27025714846924800;-5844422364795 -50 27025714846896128;102158274521 -46 2702571484\
    6892544;4075829863967 -51 27025714846892096;-3021314187935 -50 27025714846892033;-11000937\
    931691 -51 27025714846892032;-37432411637 -44 27025714844827648;40684335370725 -51 2702571\
    4844798976;-5500267951515 -50 27025714844795392;1503812315615 -50 27025714844794944;-87380\
    18018291 -51 27025714844794881;7106005058323 -50 27025714844794880;-7546652007575 -50 2702\
    5714842730496;1377823024155 -50 27025714842701824;-2391160060079 -50 27025714842698240;-28\
    535189067323 -51 27025714842697792;20789164815041 -51 27025714842697729;3854461364627 -49 \
    27025714842697728;-1944355061373 -50 27025714838536192;4392782133097 -51 27025714838507520\
    \x3b-778003218835 -49 27025714838503936;2176741898693 -51 27025714838503488;3675461854919 \
    -48 27025714838503425;-11547709986089 -50 27025714838503424;567476391479 -50 2702571483643\
    9040;-1700845463895 -51 27025714836410368;-954099894291 -49 27025714836406784;-38471224641\
    79 -51 27025714836406336;1844293316851 -48 27025714836406273;18908254505337 -51 2702571483\
    6406272;1234731340375 -49 27025714779815936;-7722792102425 -51 27025714779787264;644363431\
    2635 -51 27025714779783680;8003732368263 -50 27025714779783232;-152254092029 -46 270257147\
    79783169;-6608853602743 -50 27025714779783168;1068285367351 -50 27025714777718784;45376063\
    72389 -50 27025714777690112;2138711567693 -50 27025714777686528"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "10695225826259 -51 2702571\
    4777686080;-4199769352225 -50 27025714777686017;-43723445477279 -51 27025714777686016;-512\
    383944561 -50 27025714775621632;-19352201954049 -51 27025714775592960;-4120382209163 -50 2\
    7025714775589376;11065025450413 -51 27025714775588928;-1243555265221 -51 27025714775588865\
    \x3b-23919897837873 -51 27025714775588864;3191855951859 -50 27025714771427328;88224913271\
    5 -51 27025714771398656;-2073394032827 -50 27025714771395072;2528537093575 -48 27025714771\
    394624;511017814095 -49 27025714771394561;-4598440268869 -49 27025714771394560;-2582919875\
    067 -49 27025714769330176;-3602261858735 -48 27025714769301504;-1203814444059 -49 27025714\
    769297920;-22310244190211 -50 27025714769297472;-2213423072789 -51 27025714769297409;-1872\
    8276893461 -51 27025714769297408;-15177521846391 -51 27025714767233024;234279539489 -51 27\
    025714767204352;-1626931205187 -48 27025714767200768;-79584165823 -43 27025714767200320;12\
    21302274049 -51 27025714767200257;34396931727651 -51 27025714767200256;1818785835415 -49 2\
    7025714710609920;-13465032477045 -50 27025714710581248;-1338971857455 -50 2702571471057766\
    4;368630207465 -51 27025714710577216;-9003835095337 -51 27025714710577153;-13576826981707 \
    -50 27025714710577152;6336007245627 -51 27025714708512768;4368607431149 -51 27025714708484\
    096;1109392092391 -49 27025714708480512;4043877328687 -51 27025714708480064;1402237280194\
    1 -51 27025714708480001;1240876226883 -51 27025714708480000;15355636767103 -51 27025714704\
    318464;515223900517 -49 27025714704289792;2979476451203 -50 27025714704286208;11728487972\
    9 -49 27025714704285760;-12104962427667 -51 27025714704285697"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 7255).take 347) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows).drop
        87).take 347 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.more
    (PrefixCheck338345.one 87 347 (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 10332).take 166) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows).drop
        92).take 166 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.one 92 166 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 513
    (certificateNumeral% "282055638375833448282314672791684588852149013179592667394820090705355\
    9077046016332493456263909486986229556208488506341776503918063835082373663825322965761389\
    1471617965535299340737432634309222195428957736582528052215743145725413808541218717359011\
    08894153637445937105356783244344763218825227524352661264601110")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 7255).take 347)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 10332).take
      166) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice029



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "7473615865979 -50 27025714704285696;-\
    1181257977625 -51 27025714702221312;-4419977079687 -51 27025714702192640;8955659480889 -5\
    1 27025714702189056;6526748264731 -50 27025714702188608;-5098143365547 -50 270257147021885\
    45;-11898126751747 -51 27025714702188544;-91043204187 -45 27025714700124160;172198354505 -\
    47 27025714700095488;-2869021388659 -49 27025714700091904;13788129221371 -51 2702571470009\
    1456;17629685795905 -51 27025714700091393;-2391497837619 -50 27025714700091392;56663626172\
    85 -51 27025714645598208;-1571064727539 -48 27025714645569536;668465764161 -49 27025714645\
    565952;-76788574017 -51 27025714645565504;-4538081391751 -50 27025714645565441;-2099909782\
    3475 -51 27025714645565440;4343441833259 -50 27025714643501056;-1031608749031 -49 27025714\
    643472384;3611212961389 -49 27025714643468800;-672884324723 -46 27025714643468352;56413477\
    0089 -48 27025714643468289;7234587290341 -50 27025714643468288;-61469068497 -45 2702571464\
    1403904;-10259813278003 -50 27025714641375232;-2676296128735 -50 27025714641371648;-328412\
    1830223 -49 27025714641371200;-21753275678185 -51 27025714641371137;15999975439823 -50 270\
    25714641371136;12906136569407 -51 27025714637209600;-16451028880215 -51 27025714637180928;\
    69035716871 -49 27025714637177344;6023164942217 -51 27025714637176896;-6510834055877 -50 2\
    7025714637176833;-5047612776543 -49 27025714637176832;12129381616423 -51 27025714635112448\
    \x3b-23632608424055 -51 27025714635083776;12487517870417 -51 27025714635080192;11866754880\
    537 -51 27025714635079744;-1092891512567 -49 27025714635079681;-19623458277711 -50 2702571\
    4635079680;1977781753887 -49 27025714633015296;16105915843837 -51 27025714632986624;-17927\
    78934107 -51 27025714632983040;16313736002357 -50 27025714632982592;12616643845 -43 270257\
    14632982529;4891610193235 -51 27025714632982528;-4407858307761 -51 27025714630918144;62928\
    8678703 -50 27025714630889472;-4821523719483 -51 27025714630885888;92263711415 -49 2702571\
    4630885440;1466148890621 -51 27025714630885377;7769641646573 -51 27025714630885376;5530159\
    916579 -50 27025714628820992;4166861935509 -50 27025714628792320;2545773827323 -51 2702571\
    4628788736;-6162700959835 -51 27025714628788288;664999601663 -48 27025714628788225;-102250\
    89414681 -51 27025714628788224;261689487101 -50 27025714511380480;3968781375027 -49 270257\
    14511351808;1266962749557 -49 27025714511348224;8322811337771 -51 27025714511347776;134314\
    7074413 -51 27025714511347713;-131851190929 -51 27025714511347712;9068017965427 -50 270257\
    14509283328;2376307289761 -51 27025714509254656;2203492514495 -51 27025714509251072;567273\
    8269267 -49 27025714509250624;-4480516318153 -50 27025714509250561;-21975522650153 -51 270\
    25714509250560;18788137825889 -50 27025714507186176;-32097752352929 -51 27025714507157504;\
    -17170121567325 -51 27025714507153920;17865415133515 -50 27025714507153472;-2274159610665 \
    -49 27025714507153409;-14509364959895 -51 27025714507153408;35412296828357 -51 27025714502\
    991872;20943898791947 -51 27025714502963200;822393358859 -51 27025714502959616;-2320160864\
    3613 -51 27025714502959168;6601524773691 -51 27025714502959105;20749387561401 -51 27025714\
    502959104;-4021816883759 -51 27025714500894720;882863008183 -49 27025714500866048;-4779920\
    653561 -51 27025714500862464;26564526550343 -51 27025714500862016;-2875486791769 -50 27025\
    714500861953;3989893523525 -49 27025714500861952;-14863729541945 -51 27025714498797568;115\
    3007216955 -50 27025714498768896;4922923296399 -50 27025714498765312;-15059297720963 -51 2\
    7025714498764864;-14132897509173 -51 27025714498764801;-3579956125575 -49 2702571449876480\
    0;-12827016351627 -51 27025714496700416;867823398027 -48 27025714496671744;1671068995771 -\
    48 27025714496668160;212960887217 -48 27025714496667712;-18186454797997 -51 27025714496667\
    649;-4612636489037 -51 27025714496667648;-4508385883875 -50 27025714494603264;364536937670\
    29 -51 27025714494574592;4811087540169 -51 27025714494571008;-23275885055757 -51 270257144\
    94570560;4279516827107 -50 27025714494570497;41359562866615 -51 27025714494570496;44241839\
    57455 -51 27025714490408960;-2276910234751 -50 27025714490380288;252537834411 -49 27025714\
    490376704;8128800247021 -50 27025714490376256;-247970170385 -47 27025714490376193;-2658019\
    1478499 -51 27025714490376192;-5590719356463 -50 27025710417711104;238341838391 -47 270257\
    10417707520;-4489009534833 -49 27025710417707016;4162871333973 -51 27025710417707009;-2055\
    8451702387 -51 27025710417707008;9188639001761 -51 27025710413545472;-22292802535835 -51 2\
    7025710413516800;-635777749901 -47 27025710413513216;2327599203897 -48 27025710413512768;7\
    771394850659 -50 27025710413512712;-7806283397387 -51 27025710413512705;21093729482293 -5\
    1 27025710413512704;2764986890553 -48 27025710409322496;16214757142701 -50 270257104093189\
    12;38666232839865 -51 27025710409318408;-3473513269735 -51 27025710409318401;130581400754\
    7 -48 27025710409318400;3342011407215 -49 27025710405156864;2179872740289 -51 270257104051\
    24608;-2347025723103 -48 27025710405124160;5676422208493 -51 27025710405124097;51594511441\
    41 -51 27025710405124096;-24028010027305 -50 27025710403059712;5109058521117 -49 270257104\
    03031040;2735312504911 -49 27025710403027456;-1398137946137 -49 27025710403027008;-1886434\
    961955 -47 27025710403026952;-23397976716499 -51 27025710403026945;-10787689655795 -49 270\
    25710403026944;-19076909217785 -51 27025710214316032;-15320674872285 -51 27025710214287360\
    \x3b35631736237851 -51 27025710214283776;2741365394221 -49 27025710214283328;391957137489 \
    -49 27025710214283272;-2915091584609 -51 27025710214283265;-34549416518761 -51 27025710214\
    283264;-9324811423305 -51 27025710203830272;11022803368171 -50 27025710203801600;387982916\
    32247 -51 27025710203798016;-29396536425689 -51 27025710203797568;16921706001255 -51 27025\
    710203797512;4622383656489 -50 27025710203797505;31301884830673 -51 27025710203797504;1710\
    1223773147 -51 27025710201733120;199193173065 -49 27025710201704448;-1470384753743 -51 270\
    25710201700864;18901805293307 -51 27025710201700416;1034614906933 -51 27025710201700360;-3\
    218160013403 -51 27025710201700353;11189695274295 -51 27025710201700352;2798782385187 -51 \
    27025710197538816;-7687494575693 -49 27025710197506560;-9230615591699 -51 2702571019750611\
    2;-1604298574369 -50 27025710197506049;35986044625013 -51 27025710197506048;-1232290165377\
    9 -51 27025710195412992;254683869695 -48 27025710195409408;-2821960609259 -50 270257101954\
    08904;3093713265013 -49 27025710195408897;10058856875005 -51 27025710195408896;-1338420248\
    6431 -51 27025650623741952;-1402528584179 -51 27025650623709696;-2625105450405 -50 2702565\
    0623709248;5032893217667 -51 27025650623709185;-6112760028533 -50 27025650623709184;-64335\
    48605125 -51 27025650619547648;10162880432221 -51 27025650619518976;3801435198339 -51 2702\
    5650619515392;2777577479019 -50 27025650619514944;-22085021751865 -51 27025650619514881;72\
    799752157 -50 27025650619514880;-689450935019 -46 27025650489524224;18841185605229 -51 270\
    25650489495552;14857408491813 -51 27025650489491968;-4039942986683 -50 27025650489491520;-\
    343285161083 -45 27025650489491464;-7931281572761 -51 27025650489491457;-20508397181891 -5\
    1 27025650489491456;6625923238043 -50 27025650487427072;2666973131403 -50 2702565048739481\
    6;-3587237500405 -50 27025650487394368;-9978766012305 -51 27025650487394305;-196922117445\
    1 -51 27025650487394304;-3200946387199 -49 27025650485329920;4763398070685 -50 27025650485\
    301248;-944854195279 -51 27025650485297664;1902325731703 -49 27025650485297216;-6961074126\
    541 -51 27025650485297160;570167383635 -49 27025650485297153;-7544745988309 -50 2702565048\
    5297152;1810195881725 -51 27025650481135616;-681945478115 -50 27025650481106944;4872617565\
    131 -50 27025650481103360;453413095525 -47 27025650481102912;-846864678367 -49 27025650481\
    102856;-315810982969 -47 27025650481102849;10501370248271 -51 27025650481102848;2491046428\
    1397 -51 27025650288197632;-8580687424747 -50 27025650288168960;9773931007183 -50 27025650\
    288165376;12550064259183 -50 27025650288164928;16774892301681 -51 27025650288164872;541579\
    0919585 -49 27025650288164864;3997760122053 -50 27025650286100480;7044081026685 -50 270256\
    50286071808;19684962289845 -51 27025650286068224;37418356705989 -51 27025650286067776;-427\
    418128737 -48 27025650286067720;-476346661291 -47 27025650286067713;-3108766850935 -50 270\
    25650286067712;-21875991560367 -51 27025650284003328;-106618624733 -45 27025650283974656;-\
    8843908015455 -49 27025650283971072;-5882841061873 -50 27025650283970624;-100774306825 -4\
    7 27025650283970568;1486623048859 -48 27025650283970561;-19994148643591 -51 27025650283970\
    560;-6079011164283 -51 27025650279809024;-20363548943573 -51 27025650279780352;-7628854110\
    545 -51 27025650279776768;-51112901877 -46 27025650279776320;-24045469882867 -51 270256502\
    79776264;-2926859815995 -51 27025650279776257;-46432699994921 -51 27025650279776256;160517\
    68750615 -51 27025650275614720;7951041145345 -51 27025650275582464;5517597524153 -50 27025\
    650275582016;-14702768455923 -51 27025650275581953;6901590929997 -50 27025650275581952;114\
    49521645119 -51 27025650273517568;-307634255257 -50 27025650273488896;-120284129649 -47 27\
    025650273485312;12038553941259 -51 27025650273484864;20788806258767 -51 27025650273484808;\
    19766945073917 -51 27025650273484800;-17617309291635 -51 27025650216894464;4297655582173 -\
    49 27025650216865792;-26017473775057 -51 27025650216862208;16083161077571 -51 270256502168\
    61760;-6546938963245 -51 27025650216861704;3871193827735 -51 27025650216861697;27392663609\
    257 -51 27025650216861696;8672166607037 -50 27025650212700160;8348990464783 -49 2702565021\
    2671488;-27329604872055 -51 27025650212667904;-9888905989803 -51 27025650212667456;-540828\
    2172957 -50 27025650212667400;6362095845097 -50 27025650212667393;19039737014523 -51 27025\
    650212667392;16678577210387 -50 27025650206408704;374175315723 -47 27025650206380032;-3074\
    2293469059 -51 27025650206376448;18911057101171 -51 27025650206376000;-22373734844675 -51 \
    27025650206375944;-20241548601363 -51 27025650206375937;13612455601929 -51 270256502063759\
    36;-2714104437751 -49 27025650204311552;163177878519 -50 27025650204279296;-4820265958569 \
    -51 27025650204278848;-14709974619669 -51 27025650204278785;-1427343211703 -50 27025650204\
    278784;1519204661623 -48 27025650086871040;32655844953145 -51 27025650086842368;2039099153\
    4855 -51 27025650086838784;-653430070579 -50 27025650086838336;2040477026517 -51 270256500\
    86838280;-13982984672067 -51 27025650086838273;-23894598275575 -51 27025650086838272;46647\
    91525051 -51 27025650084773888;-25944629380359 -51 27025650084745216;-1180462245303 -46 27\
    025650084741632;-1370083929943 -50 27025650084741184;12845715643677 -51 27025650084741128;\
    -1287477415309 -48 27025650084741121;13262243613287 -50 27025650084741120;10117659380825 -\
    50 27025650082676736;18593666939367 -51 27025650082648064;-6718020669579 -51 2702565008264\
    4480;10442066559215 -51 27025650082644032;-14205673865801 -51 27025650082643976;1526117153\
    23 -46 27025650082643969;7418410064995 -49 27025650082643968;19584258801175 -51 2702565007\
    8482432;-4490105597069 -49 27025650078453760;-6228819385417 -51 27025650078450176;79381569\
    91179 -50 27025650078449728;-9141167735723 -50 27025650078449672;-3521655935909 -50 270256\
    50078449665;22240497904645 -50 27025650078449664;17405710173799 -51 27025650074288128;-977\
    7410352741 -51 27025650074259456;9509982116397 -50 27025650074255872;8281416855129 -49 270\
    25650074255424;-2704655740553 -51 27025650074255368;68798672389 -47 27025650074255361;2442\
    9150940585 -51 27025650074255360;-27827814714173 -51 27025650072190976;3046141774627 -51 2\
    7025650072162304;-11828758676613 -50 27025650072158720;300547264493 -47 27025650072158272;\
    13357854383 -46 27025650072158216;-5471842144597 -50 27025650072158209;-16678194319811 -5\
    1 27025650072158208;8936181658033 -49 27025650070093824;39253365929521 -51 270256500700651\
    52;-12291807913131 -51 27025650070061568;-17332376008429 -50 27025650070061120;79074143537\
    71 -51 27025650070061064;-12112107262933 -51 27025650070061057;5485399290049 -51 270256500\
    70061056;-2778516231879 -49 27025650067996672;3813980683847 -48 27025650067964416;-4618145\
    649809 -51 27025650067963968;1277887049459 -51 27025650067963905;-26525112943377 -51 27025\
    650067963904;10123673190041 -50 27025650065899520;678786407369 -49 27025650065870848;79727\
    88604275 -51 27025650065867264;-7665696893145 -50 27025650065866816;1211516842845 -49 2702\
    5650065866760;-5542644734111 -51 27025650065866753;17350217266575 -51 27025650065866752;-2\
    791765956961 -49 27025423124692992;982932197363 -51 27025423124664320;3970177316711 -50 27\
    025423124660736;-18747938741065 -51 27025423124660288;1153262220657 -48 27025423124660232;\
    9996701062685 -51 27025423124660224;1954037302117 -50 27025423057584128;173926611777 -46 2\
    7025423057555456;4163068096005 -50 27025423057551872;851168143481 -48 27025423057551424;10\
    531811524547 -50 27025423057551368;-846283674373 -50 27025423057551360;9622071087027 -51 2\
    7025423055486976;110666394147 -48 27025423055458304;-2977979375429 -49 27025423055454720;-\
    7016928394613 -50 27025423055454272;7699304446183 -50 27025423055454216;42121226107295 -5\
    1 27025423055454208;-4777917352011 -49 27025422923366400;610726111805 -48 2702542292333772\
    8;-161236374143 -46 27025422923334144;8322228057591 -50 27025422923333696;911892817915 -4\
    6 27025422923333640;3671103901441 -49 27025422923333632;-33851993838189 -51 27025422921269\
    248;-2633240710151 -49 27025422921240576;2848858990379 -50 27025422921236992;-29160483347\
    9 -49 27025422921236544;-967571165745 -50 27025422921236488;-57049816197653 -50 2702542292\
    1236480;21896154277297 -51 27025422917074944;6801314101317 -50 27025422917046272;-11314653\
    642707 -51 27025422917042688;2925840519641 -50 27025422917042240;-91604877589 -50 27025422\
    917042184;9775461983067 -49 27025422917042176;3777368243819 -50 27025422856257536;-7079248\
    929407 -51 27025422856228864;-430855003901 -50 27025422856225280;-2118403890029 -51 270254\
    22856224832;-6475858851519 -51 27025422856224776;-1991309674819 -50 27025422856224768;-325\
    2792912021 -51 27025422854160384;19680563739527 -51 27025422854131712;-14935329807595 -51 \
    27025422854128128;2352334071759 -51 27025422854127680;-19347609174987 -51 2702542285412762\
    4;-5470105549017 -49 27025422854127616;-435150199001 -48 27025422849966080;7573901134143 -\
    51 27025422849937408;11449315565357 -50 27025422849933824;-19554418055647 -51 270254228499\
    33376;1956523134697 -51 27025422849933320;-10839896916397 -50 27025422849933312;-690815295\
    857 -49 27025422847868928;12376707684789 -51 27025422847840256;1327958729335 -49 270254228\
    47836672;-11555602384001 -51 27025422847836224;1992903452043 -49 27025422847836168;1777069\
    7727543 -51 27025422847836160;-1414803960897 -50 27025422789148672;1605449424165 -49 27025\
    422789120000;-9641790512209 -51 27025422789116416;11237615416655 -50 27025422789115968;259\
    3684282779 -50 27025422789115912;16158684795311 -51 27025422789115904;-4846392744205 -50 2\
    7025422787051520;11797345108451 -51 27025422787022848;2055724314193 -49 27025422787019264;\
    8717054490625 -51 27025422787018816;-13603365585149 -51 27025422787018760;-25940294747329 \
    -51 27025422787018752;4199980759109 -51 27025422782857216;15874989667115 -51 2702542278282\
    8544;-1889067060783 -48 27025422782824960;-3757138930315 -50 27025422782824512;48589217529\
    21 -51 27025422782824456;13714937667991 -49 27025422782824448;-1295973076911 -49 270254227\
    80760064;-7369362867459 -50 27025422780731392;13117060636063 -51 27025422780727808;3486492\
    92063 -50 27025422780727360;-2832704831189 -49 27025422780727304;-2339318848253 -50 270254\
    22780727296;-9044007925009 -51 27025422778662912;-3586545719823 -51 27025422778634240;-160\
    47756132321 -51 27025422778630656;-7830215225773 -50 27025422778630208;7879791014549 -51 2\
    7025422778630152;4805281201883 -51 27025422778630144;2344921883685 -51 27025422722039808;6\
    177708986119 -51 27025422722011136;-9349126074531 -51 27025422722007552;-360655177483 -51 \
    27025422722007104;-2061829745985 -49 27025422722007048;-4314462725337 -51 2702542272200704\
    0;-1754480904997 -51 27025422719942656;-2005460391539 -51 27025422719913984;545248192629 -\
    51 27025422719910400;-2579721315703 -51 27025422719909952;305776717615 -50 270254227199098\
    96;3246550588871 -50 27025422719909888;5620703637961 -51 27025422715748352;11371754452741 \
    -51 27025422715719680;-5290935714083 -51 27025422715716096;71206825963 -49 270254227157156\
    48;-2240404923535 -49 27025422715715592;129362870917 -48 27025422715715584;571111931871 -4\
    8 27025422713651200;-2239378669761 -49 27025422713622528;6476883714399 -49 270254227136189\
    44;-8195650829593 -51 27025422713618496;160456315271 -46 27025422713618440;-1305131119680\
    5 -51 27025422713618432;965078813161 -50 27025422711554048;3308236694097 -50 2702542271152\
    5376;2164578311277 -49 27025422711521792;3872114049261 -50 27025422711521344;136412567596\
    5 -51 27025422711521288;316583499245 -50 27025422711521280;2967726384755 -49 2702542258782\
    2080;-15050355118065 -51 27025422587793408;-11684376635557 -51 27025422587789824;320214930\
    1571 -51 27025422587789376;-12686785753165 -49 27025422587789320;-15472767191207 -51 27025\
    422587789312;-1379748693485 -49 27025422585724928;11034919017131 -51 27025422585696256;132\
    8451258409 -48 27025422585692672;9249537051357 -50 27025422585692224"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "6699481293297 -50 270\
    25422585692168;17240983395823 -51 27025422585692160;-21614822979 -50 27025422581530624;-49\
    302795251753 -51 27025422581501952;-17632524903015 -51 27025422581498368;-10301254481935 -\
    51 27025422581497920;-1502461719537 -49 27025422581497864;-22348340440403 -51 270254225814\
    97856;-462318901445 -48 27025422579433472;10568525583809 -50 27025422579404800;32704919491\
    285 -51 27025422579401216;-3330372224597 -50 27025422579400768;-38279110942455 -51 2702542\
    2579400712;-46631584597 -48 27025422579400704;14044674110207 -51 27025422577336320;-975470\
    4603125 -50 27025422577307648;430317244441 -48 27025422577304064;-15578183824319 -51 27025\
    422577303616;4340560602273 -49 27025422577303560;17431594315423 -51 27025422577303552;-548\
    766586007 -49 27025422575239168;2617759127149 -49 27025422575210496;243372650281 -48 27025\
    422575206912;-13472727508893 -51 27025422575206464;332157362041 -47 27025422575206408;1396\
    024094585 -50 27025422575206400;-1258318815669 -50 27025422571044864;194957109051 -51 2702\
    5422571016192;455413346617 -46 27025422571012608;-3480233926971 -50 27025422571012160;8467\
    245659737 -49 27025422571012104;271280635173 -46 27025422571012096;-2632867749587 -51 2702\
    5422453604352;-1787955583911 -49 27025422453575680;-34858607359805 -51 27025422453572096;5\
    26065893809 -49 27025422453571648;-2638178149319 -51 27025422453571592;364971936891 -47 27\
    025422453571584;-626758338619 -48 27025422451507200;5848791828507 -50 27025422451478528;-2\
    5937215202123 -51 27025422451474944;-13565273764269 -51 27025422451474496;466676501187 -5\
    0 27025422451474440;57455310172767 -51 27025422451474432;32820776430581 -51 27025422447312\
    896"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 7602).take 345) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.rows).drop
        434).take 345 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.more (PrefixCheck338345.two 434 345
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.rows)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.rows
  exact PrefixCheck338345.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 10498).take 206) =
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.rows).drop
        258).take 206 := by
  have h := PrefixCheck338345.more (PrefixCheck338345.one 258 206 (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.rows
  exact PrefixCheck338345.finish h

theorem checked : ReplayPlan338345.merge 551
    (certificateNumeral% "282055638375833448282314672791684588852149013179592667394820090705355\
    9077046016332424058526975502854543827358667031285098192176424032375403994088773479102958\
    4733997375738543697326314868570997490992531312443255258534040494205807626852096794243646\
    12396964257628297607765353270401377283440293749666690795570240")
    ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 7602).take 345)
      ((EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 10498).take
      206) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice029
end
end

/- ENReplay.Coefficients.Block345UpperMerge06Part0000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.source ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (57, 502,
    (certificateNumeral% "119844494472001281701393717911034041792372178811490532910787199998928\
    6828267238139303129041006714967407609912638485385860816506952911125335182404705404984101\
    3434468218095007717352640309025549919138709144033996390730922191162508471773800540770236\
    7629809784298897959076914883446922622650620483461578882750436693")
    ), (464, 451,
    (certificateNumeral% "903527845668089370775640733127459266533552385065780291185308508242236\
    9915220459696205112676704475638756390190774688829619165229988391417207559717618551667115\
    4295241037815647992690572043081318565593197483509685398712876092545345380473614144814932\
    938161739618329232438105346149370707194845592644745700810852522")
    ), (370, 471,
    (certificateNumeral% "119757038044525830144542266483299206288071946800064206912190626868698\
    9876178266420082119816083957826539189480976708754824878929223511147469157354862881383667\
    6476818836918993363215361263888947829514022056018631821923379945095365561836970293080448\
    9593065474892339790103532272171170667133296946230228520358554282")
    ), (480, 346,
    (certificateNumeral% "119846208990821060515287010395757863692828233623186949468846504709382\
    6273413018172210194794151170253848793108679762731396711315227608843511119394606145212070\
    4507179284340389630248460571116608744249638827181161167021777669891204040498977437349336\
    6983518429733332015007021392291091285748375923244749096109823338")
    ), (302, 378,
    (certificateNumeral% "119142589383686083300841205813781097539538596924836001626581555699390\
    3014199990420938298596498065152021712009044596217729278334992673904177671126450894303818\
    5424446447552927649054889627137193660032585319165181613976207647257203815870739438701462\
    7919833175014389538895707587927126613047578517183877855202945672")
    ), (235, 451,
    (certificateNumeral% "116159521537265221441904122525613892768421496829882136554964654120932\
    0179412228974482667725260114996221374795301472582646751346933429900011734983092198618292\
    5965208068382661947581417347276572608070682548007270105247212307910281092029614251918247\
    9454121075439671523893853610232562215259279650172577183844440746")
    ), (332, 346,
    (certificateNumeral% "114140639959275619213927951011160507890767870495971186649758063620425\
    3999265358562410178497911324553526743574143484030637059963339375327978055947300191337060\
    9950262684979582550647486655773723108511469725115953231884590243368844695219673399107135\
    3152765309137770950762755757153917816911588784135246913865427558")
    ), (496, 380,
    (certificateNumeral% "969951293513291701649802897298619746733125513110198375487182985508965\
    9234967264830978392549231363096390053331325361957739716155471797311334970438041852512383\
    3925158039038872191761037970320602233441799329439647833053899123173438406070270229570724\
    966882042525106605738527393212078166785113879104722534094514850")
    ), (300, 451,
    (certificateNumeral% "105093978495756608034198711406323387498156860816827919855825573596749\
    4754995427693471801430219095250339094040338943983021116811216303979651757731301449592486\
    2632233436424030431770620660675745562213194289025150300179944322966868007747341002979235\
    9865863959573424219209919153990655562069696247430509890309357610")
    ), (377, 316,
    (certificateNumeral% "119449379349844983700631817970958238737366685404275399221011276133184\
    2540425375374720039895058961851686157458359448828200248563559407073435117810684697089093\
    2222920185504683657549051467646361437674061949080573995584740687571108485448122556299184\
    0887037418648484093954707113670072151631554145488692650640239194")
    ), (366, 236,
    (certificateNumeral% "150614077797771599836516367678845723113821122102567112804332597791544\
    2086508188982063642724855868771651724685170671233540157793491218367357664312254583043883\
    5878195200222269577028453656540371607384630741183994229741464202")
    ), (341, 171,
    (certificateNumeral% "992377138238268607896676772369755524237505004458248505306300078107443\
    804230125183135116057388674989777527533471359326224811877738814461269")
    ), (512, 285,
    (certificateNumeral% "119407317725931806437411687069298011883756456651717905421381348589811\
    2198047552701520929686239762811867742280674956193721653724075533352147213164429394965229\
    6103642698606159086513289309165236354716870544961467666143498642352325480950539832014832\
    1082543153857012900603427774333756862625379793839661116925061760")
    ), (413, 153,
    (certificateNumeral% "109586164615591504062453324187810335507443497916970998160243300026724\
    9479340516924812808498364896135061405255562811534605037700679792416212283062481104173790\
    51808027979209405577211232422878601527123758993811970")
    ), (257, 469,
    (certificateNumeral% "362668558856516141715781486315990629031811595144932479172670586124928\
    7355962023870874795556109171218753148544302470710744501801867035900369057101033868806334\
    0814170265364858390834656345593355296700478816778460157276570500387142361252815036437973\
    4113904251800038492686860332964623264219528756997739861")
    ), (458, 102,
    (certificateNumeral% "722049399508656845445975160607056926604689742761307331139814286194929\
    0351089142842500519778284078770185272282813880885418393600")
    ), (421, 107,
    (certificateNumeral% "877833429066113810293907913525389774158057751389122822101408242258802\
    1989741495329131638063626280147990721232694023658621047999423777257977394458452411016924\
    4939857321751713893521598954125815270230039359938961016859806060009700792922655023970368\
    2632793394600408026866970346571325229236397032983664693084160")
    ), (384, 219,
    (certificateNumeral% "634830448113738776596309880995258561969306458830015354207919781194566\
    2899758691597316589942853567692899408002510242245669396239080413957701566318812803070384\
    5814555933705372062990781703757013769840517223204441413372856283127368362857269531927233\
    29005476315823358498653734745136989638432623221800599977738320")
    ), (347, 195,
    (certificateNumeral% "219629811721261487734203858308669449184062622874502099897042882822420\
    4278945173097546661486114983736493364264180246747206376546470749504663326060884820464529\
    5874613303689287111142777763522492509099681742617771887753071987979600471398019157178228\
    3694253263335842886856323108167873556956880720122027453753386")
    ), (343, 207,
    (certificateNumeral% "227139399936824386803373297282318046568344013960991473663455325800952\
    5798085401638976453210432083797062945109907153596496767925852641173496180125331658264408\
    0002353357168456281135805223784530468039576970471212106410993483046487675236939061406746\
    644413734425853496553329236727104332454162993578830996278609153")
    ), (347, 166,
    (certificateNumeral% "282055638375833448282314672791684588852149013179592667394820090705355\
    9077046016332493456263909486986229556208488506341776503918063835082373663825322965761389\
    1471617965535299340737432634309222195428957736582528052215743145725413808541218717359011\
    08894153637445937105356783244344763218825227524352661264601110")
    ), (345, 206,
    (certificateNumeral% "282055638375833448282314672791684588852149013179592667394820090705355\
    9077046016332424058526975502854543827358667031285098192176424032375403994088773479102958\
    4733997375738543697326314868570997490992531312443255258534040494205807626852096794243646\
    12396964257628297607765353270401377283440293749666690795570240")
    ), (501, 74,
    (certificateNumeral% "443719218970022370603432595838629663143812653480102751556324660321850\
    522770609552323797565359527663110645761810814760021873391830080")
    ), (300, 44,
    (certificateNumeral% "216334686998685272524070321596216724835145321044344970981102954311465\
    4407368143291327783052336991043292337460621395941909118124319298183261859289225318321649\
    6855848153095199464974854110226799717845859041280"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice031.rows

theorem rowsMatch : ReplayPlan338345.slices schedule
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows.drop 8748 =
    [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000Slice017.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows.drop 10822
    = [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001Slice021.prefixPageLength))
  simp only [schedule, ReplayPlan338345.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice018.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice019.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice020.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice021.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice022.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice023.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice024.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice025.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice026.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice027.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice028.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice029.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice030.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000Slice031.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.checked.append
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.checked).trans
    (ReplayPlan338345.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.keysMatch).trans
    (ReplayPlan338345.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0000.rows
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0000
end

section
namespace EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002.source ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(512, 512,
    (certificateNumeral% "119846208990821060515287012719268315574531798596153771515620054105155\
    1172036673087551389848816050240140800759199142622384391931792096110816618982870929827495\
    8517859561657699018420147973416406274630205530139000384589210045489497525431594207369388\
    4824775567007123057532159964830625653144203223570886416149424810")
    ), (512, 476,
    (certificateNumeral% "119846208990821060515287012719268315574531798596153771515620054105155\
    1172036673087551389848816050240140800759199142622384391846803533642057506641039141136093\
    1892571473018905981342932537400345859835871874550352960445454559113333169873769006017757\
    5724788522912952728744722843260365612373918494124346818891000490")
    ), (512, 512,
    (certificateNumeral% "119846208990821060515287012719268315574531798596153771515620054105155\
    1172036673087551389848816050240140800759199142622384391931792096110816618982870929827495\
    8517859561657699018420147973416406274630205530139000384589210045489497525431594207369388\
    4824775567007123057532159964830625653144203223570886416149424810")
    ), (503, 380,
    (certificateNumeral% "119846208990821060515287012719268315574531454654401730066901506398830\
    8876774685684997142244814269332865776201123274859681409036477276316822756004114355926945\
    3566574146257448457730049902215439860067330499731039328301291985773270223786898284499627\
    9499800572602296249644232588340327063490708891391432824019659434")
    ), (488, 496,
    (certificateNumeral% "743187296379771646885658987540200144831823413159004614069362556380161\
    3607964049065750263459860135268389327190268083291554476943212475930350181714837652643115\
    4497558312030711114037639772161058594628933240019031323884404592135278707395495719899285\
    18798477407042008402868728733185616591995298647484368824216234")
    ), (279, 444,
    (certificateNumeral% "127141949026498396068964245366048824088672647072012617049573354748831\
    8913436260735702748143460543762007739907887632707410628037691983093026295237456287727078\
    6010818443738661548317364531202992029946020649360555730771217900182442610198522652843310\
    68848696814165")
    ), (316, 390,
    (certificateNumeral% "116581811129210818094079576487309209303174614097355584656306590009624\
    4368531192546020672207189654190391079304262706037865862938438433622882671312680078322289\
    9050028056229124716066898080230536992705355208227664377332949246569458725916176040266470\
    9675330989154349598826081296644921360754437609259176268835493")
    ), (414, 394,
    (certificateNumeral% "116101014959857902374184293571791180715645250722747514136302739545739\
    3549676168764531457267919016503644274108011373056745186307458148895541535873161084198276\
    6860713658084244371366602802145186166185643100729886637092694748455644773116272371340019\
    6379670020150581287448503899682806258324127202427048375175784448")
    ), (392, 464,
    (certificateNumeral% "117037313467598689470712744568464800326825638940567191845801347282532\
    4774039523731895017374203449048125829726067649369101431161513208872012907521780933322790\
    9264896503054024102797742581926256596743701852668888846972321740358986470903936670644905\
    4794822383648144947633414690512953436577002897459745609394698")
    ), (378, 404,
    (certificateNumeral% "299615465549887909754624421473483911202158516259846782809339527583285\
    0712165664412249072539685449938036892192438910076743735986318086424952177867326439959240\
    0679538203531909654431237946776492760757765597494750047589228008575089425598743994237003\
    265587862077098221248343824574300369094522027723623718790190421")
    ), (509, 361,
    (certificateNumeral% "119846208990821039226648475818197061660342761135734687188024007512529\
    4749579565519627346362018267431921549995906591967059278747341694518001059091081537177267\
    2306299682052751192711782552871339937689449121654670366094899509379218539199942674326157\
    7976784522215378723010571328626952932334000134358294875018537122")
    ), (402, 177,
    (certificateNumeral% "374519403096315814110271914747713486170411870612980535986312669075053\
    4668972577509136334067999643625521896994778302518095778078520892147700240283756874739186\
    5552082290557380867579856259812200186666359477398330559275485147449396931799633396907922\
    94148429268591066839458449819995612971236777288015828224049194")
    ), (403, 296,
    (certificateNumeral% "749038784196853722293691283972045939624893987972515016789065971817351\
    2145116944787961724871986162443392254057852624514372920863555067399525128163593508022614\
    6046398814367234931371476725123010063447191947066065519522031514811102330746895665900394\
    00599030061263827471828499737663869961893671991616127308567200")
    ), (284, 369,
    (certificateNumeral% "119798834023601998349470146353099209361147512871039773659681421722882\
    2051028831501542342784129808794652064952468005603403288847698962094892728150964183003211\
    3506951373670184138892824565760279401758931741175311438612824278007793967322867236466856\
    3611995193462646980192218370028351386090236880904420062127347353")
    ), (436, 374,
    (certificateNumeral% "968109966456890014842488605566341510502121137952328084311461037606358\
    0095811048618824702608580600271076566351687927241434007255909218341618112634760410480669\
    0197703420210575319805845447082260685063215618248000648324451307439915988500102310733872\
    539421902211982531935092046642456234")
    ), (363, 239,
    (certificateNumeral% "195508250750122401822165564987220230616359261839463523066544794707272\
    1749378380793338038591416419127368753366414098752779510386641398600548705491042843402820\
    3657742698466165232855977048266833371088791003080873295454252425924499207489207236854284\
    038995968")
    ), (221, 322,
    (certificateNumeral% "922363506860533851900493734397276041069026631366064907686195056023618\
    0264860074164668697740732315394966447152188652226734463108964837380219141609568100237183\
    0163645231701031363899625800755942545699086698749017982579414431982722732131440885330237\
    681206794331980818533297094363608328462947375476975941451776")
    ), (480, 95,
    (certificateNumeral% "236354972279514163779904444622881718113354159238307553913166779903399\
    2500205533213549826952487897301825109734411346768603780760458931207377519060852670945200\
    4908415693225971314261923978563148848756562898076091681009832180179056214932895792908347\
    169915293995849526056413575512602")
    ), (364, 176,
    (certificateNumeral% "211055275923715869064962151270098772905575088941772052268478142621117\
    9027943796198690594000447772266616042433448056806184611802570093520041175356505916505073\
    8994641473477017600")), (512, 0, 0), (322, 0, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice020.rows

theorem rowsMatch : ReplayPlan338345.slices schedule
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002.rows
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002.rows.drop 8602 =
    [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002Slice016.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003.rows.drop 6881
    = [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add (PrefixCheck338345.add
    (PrefixCheck338345.add (PrefixCheck338345.add
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003Slice013.prefixPageLength))
  simp only [schedule, ReplayPlan338345.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice018.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice019.checked,
    EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001Slice020.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002.checked.append
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003.checked).trans
    (ReplayPlan338345.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002.rows
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003.keysMatch).trans
    (ReplayPlan338345.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0002.rows
      EN.Certificate.ReplayResidualRows.Block345UpperMerge05Part0003.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block345UpperMerge06Part0001
end
end
