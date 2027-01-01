/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block313UpperMerge05Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheck000325

/-! Check a stage of collecting the remaining coefficients of the loss certificate for block
313. -/

@[expose] public section

/- ENReplay.Coefficients.Block313UpperMerge06Part0000Slice000 -/
section
/- ENReplay.Coefficients.Block313UpperMerge06Part0000Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge03Part0006Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge03Part0006Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge03Part0006Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge03Part0006Slice001.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 0 512
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 512).take 512)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge03Part0006Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge03Part0006Slice002.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 0 512 (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 1024).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 0 512
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 1536).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 0 512 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 2048).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 0 512 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 2560).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 0 512
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 3072).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 0 512 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 3584).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 0 512 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 4096).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.rows).drop
        0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 0 512
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 4608).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "185114779296073 -51 43432005;491001411615\
    85 -51 43432003;42671169899255 -51 43432002;2580750559007 -47 43431983;31719187739187 -50 4343\
    1981;-6268184469101 -49 43431978;354126419647 -43 43431975;35203241330803 -51 43431973;1146371\
    74979047 -51 43431970;28407926619977 -50 43431969;60000058190351 -51 43253167;2620181199865 -4\
    9 43253165;-28623897256195 -51 43253069;-3626272672215 -49 43253066;-16838501194915 -49 432529\
    43;-102178226973855 -51 43252941;-53785116869197 -51 43252938;-34742727339561 -51 43252935;-39\
    89596732295 -50 43252934;85702895396591 -51 43252909;24510045726789 -51 43252906;1314951086948\
    5 -51 43252902;-1990202808769 -50 43252847;-7503237860487 -51 43252845;19749063831105 -51 4325\
    2842;-11680304693897 -51 43252839;1340148423531 -48 43252838;25040840308577 -51 43252783;81194\
    586986951 -51 43252781;6717618882133 -48 43252778;-8083242964363 -50 43252775;-4164455978787 -\
    50 43252774;5886040803305 -50 43252749;-218695291719 -49 43252746;-7196393366435 -49 43252742;\
    10573290251133 -51 43252143;3680508248085 -48 43252141;-131304800480895 -51 43252045;-10513207\
    571005 -49 43252042;111306590497451 -51 43251919;-88438359749513 -51 43251917;-15874722575704\
    9 -51 43251914;89589640676537 -51 43251911;-53556805394673 -51 43251910;78671448878325 -50 432\
    51885;-28751667377723 -51 43251882;123490385995667 -51 43251878;39644731622001 -51 43251877;88\
    439061906487 -51 43251823;79990639262699 -50 43251821;17267868950181 -50 43251818;473025130283\
    7 -50 43251815;44931626644211 -50 43251814;11819552708049 -51 43251813;-15491002762403 -51 432\
    51812;13159545881249 -48 43251811;180485068260077 -51 43251759;7534918993785 -47 43251757;9284\
    686576405 -49 43251754;-1032969190519 -49 43251751;43510773016833 -49 43251750;36201000625543 \
    -51 43251749;70312623899295 -51 43251748;51471576144693 -51 43251747;18495573766903 -51 432517\
    46;-63372304207577 -50 43249135;-63603031460229 -51 43249071;-3560024353119 -51 43249069;-2943\
    4975974977 -50 43248975;1549553990521 -49 43248973;474738369045 -48 43248970;-109217167591853 \
    -51 43248879;-2049423398477 -50 43248877;-1852772871151 -47 43248874;2990685077435 -51 4324887\
    1;83981512143653 -51 43248847;-2528278711725 -47 43248845;-44957686770751 -50 43248842;3930308\
    4887559 -49 43248839;-44787747481203 -51 43248838;-59909701924535 -51 43248815;1478248382607 -\
    45 43248813;-19609763640569 -50 43248810;-5747495678571 -48 43248807;2551036581909 -51 4324880\
    6;6856495482983 -49 43248805;11533778928835 -48 43248783;-77702933841721 -51 43248781;-6776171\
    031279 -51 43248778;82977705994999 -51 43248775;-5896296977185 -51 43248774;-15477019895967 -5\
    1 43248773;-8943506476223 -51 43248772;-37165348162585 -51 43248751;-44709103945315 -51 432487\
    49;-15095638173505 -51 43248746;14715432407645 -51 43248743;22780219574299 -51 43248742;-12818\
    2823145543 -51 43248741;-71178897924221 -51 43248740;-29047675925207 -51 43248739;-27818729735\
    243 -51 43248687;23940903775871 -49 43248685;54986313895677 -50 43248682;-76191741729411 -51 4\
    3248679;20116763213003 -49 43248678;127876850708939 -51 43248677;-16282806481019 -49 43248676;\
    -34875963410519 -50 43248675;-5055742668013 -50 43248673;-17935043307169 -51 43248655;46193049\
    68067 -51 43248653;13512959348241 -50 43248650;-16542518255579 -51 43248647;25568455594581 -5\
    1 43248646;24432029553325 -51 43248645;26380472442351 -51 43248644;23995059044241 -50 43248643;\
    -9300084218403 -50 43248641;-8327264124436808252887 -76 43248111;20809059285895473885679 -76 \
    43248047;8687366464207 -48 43248045;-14685977637244184381013 -76 43247951;29044632213049155555\
    39 -74 43247949;-8658062804834771102127 -77 43247946;-21287858581110645992009 -77 43247855;120\
    04050353697361388751 -77 43247853;-427810465323872845653 -72 43247850;-1704930270894653327440\
    7 -77 43247847;27969655424693551030867 -77 43247823;23025170058401991213389 -77 43247821;28134\
    40523644757517327 -75 43247818;2841140694506897071863 -74 43247815;-9509773977304579527181 -7\
    7 43247814;1351948413503817776761 -74 43247791;265434059278154261735 -77 43247789;-21583261998\
    78594493925 -74 43247786;-5096080191701679757839 -77 43247783;12803548068904994525045 -75 4324\
    7782;6864638997613500735375 -76 43247781;-17248899401709772174049 -77 43247759;-8237092422183 \
    -51 43247757;-9551857010528664581479 -77 43247754;49102960429495109666621 -77 43247751;1131216\
    3257932611572539 -76 43247750;-9751102942048880121945 -77 43247749;266134883674223 -51 4324774\
    8;17454667188053149212047 -76 43247727;-20108134758941001418927 -76 43247725;-1853979832123704\
    8656875 -76 43247722;-871858898765425491783 -77 43247719;5760189271802136713153 -74 43247718;1\
    1919127347579611337717 -76 43247717;3780549301071744224019 -76 43247716;519602964030247207714\
    3 -75 43247715;4197115411111918759297 -75 43247663;9403518221346797531771 -77 43247661;5210643\
    74110263525113 -72 43247658;426860582782319646945 -72 43247655;10582294672656211320115 -75 432\
    47654;-10721119006712812540881 -77 43247653;338893195151644855607 -74 43247652;-46544147765837\
    21706409 -76 43247651;-3314206561400938190997 -77 43247649;89808642383577 -51 43247023;2328905\
    7618043 -50 43247021;-8938346741883 -50 43246765;-23891313346731 -50 43246762;-19948031484249 \
    -51 43246757;-28734851911575 -50 43246703;170083542729929 -51 43246701;126810774255595 -51 432\
    46698;7629066136651 -50 43246695;-41984122875875 -49 43246694;84963629818619 -51 43246693;3357\
    3956591263 -50 43246692;-25584717766163 -49 43246691;-6050129764769 -49 43246605;797744868595\
    7 -49 43246597;-80846110135133 -51 43246595;778690315759973 -51 43245999;393941347339 -46 4324\
    5997;350274906967803 -50 43245741;-215748779584893 -50 43245738;-356062567724575 -51 43245733;\
    -260007249769233 -51 43245679;3540341600917827 -51 43245677;339054113303771 -49 43245674;57467\
    2408840675 -51 43245671;1017812811868319 -51 43245670;428190199806931 -51 43245669;70242571621\
    7855 -50 43245668;-59065951380311 -51 43245667;2620181199865 -49 43236847;60180622883857 -50 4\
    3236783;-46181307212873 -50 43236781;-43583265475587 -51 43236687;39965663799323 -51 43236685;\
    -67766909817095 -51 43236682;-194002379821545 -51 43236591;-76579368662881 -51 43236589;-22578\
    609217505 -51 43236586;-27046918212813 -51 43236583;-1722904815891 -47 43236559;-6775110751371\
    1 -51 43236557;-88404729497485 -51 43236554;-20778930191055 -50 43236551;19786571618295 -51 43\
    236550;-13988783696283 -49 43236527;95050470633945 -50 43236525;25850671607203 -51 43236522;60\
    036003688879 -51 43236519;18582659585575 -51 43236518;89123088611269 -51 43236517;-20401994857\
    853 -51 43236463;27516706411257 -50 43236461;133601724920665 -51 43236458;-23733427417101 -51 \
    43236455;11271164075791 -48 43236454;-42745726564869 -51 43236453;-2477151496635 -51 43236451;\
    -73605209914029 -51 43236431;13456314793395 -50 43236429;198428436813511 -51 43236426;85005851\
    558629 -51 43236423;-1976992210117 -50 43236422;3619104940107 -50 43236421;-66102973300959 -5\
    1 43236419;4655021962337 -51 43236418;-76826591777811 -51 43236399;106442395960835 -51 4323639\
    7;84107804263877 -51 43236394;5463433081543 -49 43236391;-748996979541 -50 43236390;4657031681\
    1937 -51 43236389;-2635499395167 -49 43236387;2963785326861 -50 43236386;4856686355509 -51 432\
    36385;-25857284179993 -51 43236367;90164002728927 -51 43236365;-19781575216163 -51 43236362;77\
    82398260359 -51 43236359;-5304536680971 -50 43236358;2739478350785 -49 43236357;3566728210776\
    9 -51 43236355;20224719383625 -51 43236354;-3449289399577 -50 43236353;3680508248085 -48 43235\
    823;-1517152396181914240187 -75 43235759;1411612650710305474983 -75 43235757;-1718741081254655\
    058621 -75 43235663;5057364291257422119241 -77 43235661;-18919399629629086515541 -77 43235658;\
    -2468346753503365159933 -76 43235567;123697163228251355507 -71 43235565;406484014075758724991\
    9 -76 43235562;-3592792312714886001019 -77 43235559;40995000705844961619871 -77 43235535;-2035\
    0288810462208527003 -77 43235533;-4229216045136948877381 -77 43235530;-9944638154102482413795 \
    -77 43235527;-4689246736164290475539 -77 43235526;-971039605433027204487 -77 43235503;70902905\
    0035503924947 -75 43235501;-859681781099739884163 -75 43235498;-3655827393038232532509 -76 432\
    35495;8739602693289865017545 -76 43235494;2250602349662087372957 -75 43235493;-171412301645 -5\
    0 43235439;40724959227497601317765 -77 43235437;3356844844697484428965 -76 43235434;-107217663\
    21837756574699 -77 43235431;34088937954050922236421 -77 43235430;4986709409418252969273 -77 43\
    235429;30516762586051 -51 43235427;491012628703220771287 -76 43235407;25672578001028231049103 \
    -77 43235405;10319622471254099465973 -77 43235402;-1802792315093573640083 -76 43235399;9217376\
    199295033590159 -75 43235398;6105245568716622197249 -76 43235397;-5284339737178484082471 -77 4\
    3235395;-626830701874530678189 -76 43235394;-8278876485070228959213 -76 43235375;5384070240108\
    320390869 -76 43235373;9078762673371217112315 -77 43235370;-66164093923543646001 -75 43235367;\
    10438959460300170991273 -76 43235366;14168768644587575243061 -77 43235365;96769016038089810875\
    7 -74 43235363;3977404451067263421895 -76 43235362;10972216951688230022363 -77 43235361;-35600\
    24353119 -51 43234799;-28370161504353 -49 43234735;-6914394616477 -49 43234733;-4073962404890\
    5 -50 43234639;-4359554325367 -47 43234637;-22871311176161 -51 43234634;-54224059633265 -51 43\
    234543;23450325042783 -51 43234541;52705265515647 -51 43234538;-11318734203067 -48 43234535;-1\
    79360197118047 -51 43234511;-4035302401635 -49 43234509;-46185643383015 -51 43234506;596875021\
    90119 -51 43234503;7284294859801 -48 43234502;-51857486360793 -51 43234479;-6739541596803 -49 \
    43234477;-6938550612703 -48 43234474;46533051871425 -51 43234471;29824679425501 -51 43234470;1\
    177528309923 -49 43234415;4694255781827 -48 43234413;15415634832847 -51 43234410;-273718964874\
    5 -51 43234407;12186920574569 -49 43234406;-6004389121815 -49 43234383;-18609767500747 -50 432\
    34381;3952623831459 -48 43234378;21048629340715 -50 43234375;-722829505787 -47 43234374;-13710\
    5764468551 -51 43234319;-13917858939369 -49 43234317;20389765479315 -51 43234314;4016148479169\
    9 -51 43234311;27819928047953 -50 43234310;8687366464207 -48 43233775;-679325069367 -48 432337\
    11;12270282727483 -49 43233709;57616493347607 -49 43233615;-134902828112677 -51 43233613;16535\
    10160291 -44 43233610;155927009714765 -51 43233519;9373535367827 -48 43233517;34601065385783 -\
    49 43233514;82847556500587 -50 43233511;646075212483 -49 43233487;-3065804033539 -46 43233485;\
    -19908608507655 -50 43233482;133780072626277 -50 43233479;-103874369894157 -51 43233478;112481\
    159616189 -51 43233455;-152340340763795 -51 43233453;-2399087682387 -46 43233450;1112473205857\
    73 -50 43233447;-119873003112319 -51 43233446;-33405678201593 -51 43233391;-55772466026625 -5\
    0 43233389;-52341964061675 -51 43233386;66591841763181 -51 43233383;-55085712357623 -51 432333\
    82;76265736101659 -49 43233359;-40159485120637 -51 43233357;145741720837491 -51 43233354;10201\
    3388474053 -51 43233351;-19717997427755 -51 43233350;-2636468016407 -49 43232751;2037899657935\
    3 -50 43232687;12682638139539 -51 43232685;22094112504001 -50 43232431;126830781616695 -50 432\
    32429;85982542619 -48 43232426;53858697326495 -51 43232421;-37428300564733 -50 43232367;-31764\
    275540427 -51 43232365;52789042933091 -51 43232362;-39144689915737 -51 43232359;-690390466701 \
    -48 43232357;-41920813286011 -51 43232355;-22102161329783 -49 43232303;21966836924271 -49 4323\
    2301;-43210627933533 -51 43232298;45426410396761 -51 43232295;16604837201371 -50 43232294;-667\
    76381129131 -51 43232293;262467804105537 -51 43232291;-32635404562989 -50 43232289;52137400128\
    1 -46 43232271;-9373656777669 -51 43232269;4386892409637 -50 43232261;-34325070433939 -51 4323\
    2259;18951072740189 -50 43232257;-3749802043271068499239 -77 43231727;7810857150795964809731 -\
    77 43231663;-20763185073709 -48 43231661;-52865074167759597224171 -76 43231407;446766489260015\
    6393363 -76 43231405;334901655432048673783 -74 43231402;11169857671013660268113 -77 43231397;-\
    1441670684623110742583 -76 43231343;-26862993808409656471265 -77 43231341;-2874440041129470742\
    205 -74 43231338;3354852618669923938837 -76 43231335;-640387193970870091605 -72 43231333;-9913\
    062284048666645287 -77 43231331;-115572912615393331467189 -77 43231279;1288315439059280000065\
    3 -76 43231277;-10533788143144300361309 -76 43231274;-33632810834085373800725 -77 43231271;-10\
    979135034069394582739 -77 43231270;-10172336441102809521137 -75 43231269;-16514790805100671224\
    41 -74 43231267;-62569229707662292242957 -77 43231265;1316134813419 -47 43120047;-133172610128\
    525 -51 43120045;1020652568483 -47 43119951;-6209615391947 -51 43119949;-33855913230373 -51 43\
    119823;-18010888847567 -50 43119821;-1141767701611 -49 43119791;-63503099635937 -51 43119789;-\
    50857586104613 -51 43119786;-48997514689483 -51 43119782;3849527224019 -51 43119781;-529395465\
    7857 -51 43119759;-31098299962401 -51 43119757;-19504242847149 -50 43119754;9736573488711 -49 \
    43119750;-5774560129433 -47 43119749;-1084914782205 -47 43119748;-82413047081413 -51 43119695;\
    55944654631389 -50 43119693;36471785987567 -51 43119690;-6139213385885 -48 43119686;2294081053\
    9 -40 43119685;-138421820589349 -51 43119684;-13377893062901 -49 43119683;-8943506476223 -51 4\
    3119682;4402249943103 -51 43119631;-16418715995473 -50 43119629;463693508975 -50 43119621;2911\
    151006625 -49 43119620;-2204626869627 -48 43119618;-7098750270187 -49 43118927;-2689818250740\
    7 -49 43118925;-28689987274091 -51 43118922;-75735220598923 -50 43118799;-288440718994995 -51 \
    43118794;1267293237895 -48 43118735;-155131067669543 -51 43118733;-65139725841191 -50 43118730;\
    -435336285917487 -51 43118726;-137947351185665 -51 43118725;-137486467929749 -51 43118724;-10\
    604929455423 -51 43118671;-330788897883229 -50 43118666;-195868661975725 -50 43118662;-1898493\
    85258521 -49 43118660;66510669547981 -50 43118659;173390225011171 -51 43118658;30317419012693 \
    -50 43113967;4395402422491 -48 43113807;-12266675440097 -50 43113805;28121186696951 -51 431136\
    79;17331016826431 -50 43113674;4914885371787 -47 43113615;-52352117754341 -51 43113613;1981037\
    979621 -50 43113610;66124723509359 -51 43113606;48347578792441 -51 43113605;18061363353451 -4\
    9 43113604;38563855720061 -50 43113551;655922145377 -50 43113546;17592334903931 -51 43113542;8\
    3595345398623 -51 43113540;-1141982653195 -47 43113538;13109380010187 -51 43113487;-1320846117\
    8091 -50 43113485;-4617682463779 -49 43113482;5751167954421 -50 43113478;51491102211469 -51 43\
    113477;27396353503511 -49 43113476;1396630931309 -48 43113474;9812573573777 -49 43113473;-2275\
    3676747427 -51 43113472;-5869112176815 -48 43111919;-44922763385385 -51 43111855;2328905761804\
    3 -50 43111853;-11050752718495 -50 43111759;29886511763503 -51 43111757;136422941111931 -51 43\
    111631;69839535551907 -51 43111629;1386663655987 -46 43111626;-53946209149599 -50 43111599;166\
    08767597583 -48 43111597;-9719569463271 -49 43111594;47255445191207 -51 43111590;-882854117624\
    85 -51 43111589;64323537725375 -50 43111567;-205907139354045 -51 43111565;20305938436095 -50 4\
    3111562;-8103499510673 -49 43111558;215153094796221 -51 43111557;-91968729333363 -51 43111556;\
    -6757774161147 -47 43111503;-7429112112809 -49 43111501;72849042303849 -51 43111498;-193200320\
    18467 -49 43111494;86202383370949 -50 43111493;127354095741195 -51 43111492;-4300937703787 -4\
    8 43111490;-36087884088285 -50 43111439;-258085246090269 -51 43111437;1459250306519 -46 431114\
    34;73496539032723 -50 43111430;95678780117757 -51 43111429;185967274913127 -51 43111428;231452\
    88094837 -51 43111426;42671169899255 -51 43111424;-8767084769983 -49 43110895;68131069237165 -\
    49 43110735"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 5120).take 511) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows).drop
        0).take 511 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 0 511 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 857
    (certificateNumeral% "945524339716477581782892061155892810363907439062135203979813481564488\
    9575432630563012249630673632395195778036311867174830834087961429619777672178095633251308\
    2063857356559755019731537499108710880922819680251413864117249880396772549900633826771520\
    751730338671360331418943120189189908042808696891023737761387861")
    (EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.take 346)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 5120).take 511)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "25993172678953 -49 43110733;393941347339 \
    -46 43110730;-116022470403439 -50 43110607;-58246623127919 -50 43110602;267342203840573 -51 43\
    110543;-487414638382799 -51 43110541;-39301577038433 -50 43110538;81199872777997 -49 43110534;\
    -244590671263201 -51 43110533;-176970332419551 -51 43110532;-11912436451091 -48 43110479;-4628\
    99390474651 -51 43110474;-186237223982691 -49 43110470;-21747420377783 -47 43110468;-890951727\
    0081 -51 43110466;-30957019409739 -51 42974639;-5062672047631 -50 42974637;-1149024195495 -49 \
    42974511;8945570350043 -51 42974509;4017376582425 -50 42974447;27567491402195 -51 42974445;-11\
    860803872053 -50 42974415;-21264075332781 -50 42974413;-21984965394685 -51 42974383;1261153663\
    7331 -49 42974381;-36492090831485 -51 42974377;-6729599565913 -50 42974375;26694867678215 -51 \
    42974374;-20946457126553 -51 42974373;-17505770774335 -51 42974287;-18460176595295 -51 4297428\
    5;3370101481415 -48 42974281;11918968741 -50 42974280;4710832041177 -50 42974279;3665551528573\
    3 -51 42974278;-261988952783 -51 42974277;972472459963 -51 42974275;2749572108087 -49 42974274;\
    -1604321178115 -48 42974255;-4424666089995 -51 42974253;-3650617486429 -51 42974249;942824972\
    2095 -49 42974247;-5893698973789 -51 42974246;-6305192285289 -48 42974245;-5586101118283 -50 4\
    2974242;5387728518897 -50 42974241;4089060249303 -49 42974223;5031044692215 -51 42974221;28371\
    05774595 -49 42974213;38866572314623 -51 42974210;-2384547031255 -51 42974209;537312666795 -4\
    6 42973615;8156867765383 -51 42973613;2536102844931 -51 42973487;49398329516401 -51 42973485;-\
    13736919855449 -50 42973423;2610554328417 -48 42973421;7612314860113 -51 42973391;179854017661\
    3 -50 42973389;-13151546781671 -50 42973359;51075209754061 -50 42973357;148944971177 -48 42973\
    353;-5888989334499 -49 42973351;32332031985305 -50 42973350;31972732907961 -51 42973349;-11664\
    35449921 -49 42973263;30050971680205 -51 42973261;-15154823155701 -51 42973257;1735312468461 -\
    49 42973256;30340509580595 -50 42973255;13448222829621 -48 42973254;19423859052841 -51 4297325\
    3;19796757033309 -50 42973251;6471710816013 -48 42973250;18864278887735 -51 42973231;-44157061\
    42651 -50 42973229;15453265611389 -51 42973225;33597661414409 -51 42973223;-39060021747309 -5\
    1 42973222;57860080016087 -51 42973221;28796905811641 -49 42973218;-96608260693 -48 42973217;-\
    19942617154957 -49 42966447;-7971804322223 -51 42966445;70562844254343 -51 42966287;3871172165\
    695 -47 42966285;-6234325541397 -50 42966281;-164597085073 -50 42966280;-81764363849679 -51 42\
    966223;11967448578551 -51 42966221;5070867196629 -51 42966217;-567404570811 -50 42966216;-4518\
    95527157 -50 42966215;-39091708045457 -50 42966189;-2091102724569 -50 42966184;-1349842885951 \
    -51 42966182;-23920037644107 -50 42966181;29558599529503 -51 42966063;-12966406218637 -50 4296\
    6061;-37166593970905 -51 42966057;49752559654301 -51 42966056;-3104130190163 -49 42966055;2865\
    3208889291 -51 42966054;59097553782393 -51 42966053;23414629438841 -51 42966050;-1868661060711\
    3 -50 42966049;14052461340095 -51 42966029;-9471543109985 -51 42966024;-2484299902009 -49 4296\
    6022;14612155466485 -51 42966021;-9793729399897 -51 42966017;-1337237589085 -50 42966016;-2765\
    6160511177 -51 42965423;-51436602071171 -51 42965421;-27197687225719 -50 42965263;-10079010058\
    9307 -51 42965261;-112476112795117 -51 42965199;-206314034034341 -51 42965197;-26776503410050\
    7 -51 42965165;-71470537714319 -51 42965160;-1242697502537 -45 42965158;-15411382360891 -50 42\
    965157;-38633236353741 -50 42965039;-23949736638017 -49 42965037;-9373572233093 -50 42965033;-\
    14953424405 -44 42965032;23167830224657 -50 42965031;26657908800839 -50 42965030;-349448681842\
    99 -50 42965029;28287534543225 -49 42965026;-50785096290073 -51 42965025;41194154576441 -51 42\
    962351;-4806278138533 -50 42962223;13619684453935 -50 42962221;44418581911729 -51 42962217;-16\
    421589240315 -51 42962159;5308199369357 -47 42962157;-12225584740737 -51 42962153;-63947853227\
    423 -51 42962152;-2477151496635 -51 42962151;7013070042541 -50 42962127;92907239571 -45 429621\
    21;34742715249851 -51 42962119;3668940467367 -51 42962095;-8648718177171 -51 42962093;-5170884\
    11383 -46 42962089;54253120729197 -51 42962087;8226288654165 -50 42962086;-19180715999999 -51 \
    42962085;4437936040371 -51 42961967;-975142274391 -51 42961961;14354523446981 -50 42961959;-66\
    10005937927 -51 42961957;-2707080164211 -49 42961935;1655510367 -39 42961933;50281233144223 -5\
    1 42961929;-40472088564529 -51 42961927;-3800301726341 -51 42961926;31763350120627 -51 4296192\
    5;-2013301169109 -51 42961921;264583461791 -44 42961920;-1387076870021 -48 42960303;-294931393\
    06037 -51 42960079;-33314394207749 -51 42960077;40756980337831 -51 42960073;43397890057059 -5\
    0 42960071;7162997672339 -50 42960070;2769938526333 -48 42960045;12644783037975 -49 42960038;6\
    4144917743639 -51 42960037;1312006468113 -51 42959885;-56964344563665 -51 42959878;78754520488\
    933 -51 42959877;-399398452689 -46 42959872;-9543112816261 -51 41680271;-6562169794369 -51 416\
    80268;-1943093965671 -51 41680236;-7350012528611 -51 41680172;-1123096548059 -51 41680171;6045\
    770918941 -50 41680170;-5401553097503 -50 41680169;-4265904010507 -50 41680079;-1290183135113 \
    -51 41680076;3147257392497 -50 41680075;285224869329 -46 41680073;-4611642120065 -51 41680071;\
    -480848490029 -47 41680070;13161556538931 -51 41680012;-12844486005757 -51 41680011;-101799442\
    9071 -47 41680010;-1117487419207 -50 41680009;9302253558085 -50 41680006;6202778228689 -50 416\
    79980;2605817495159 -51 41679979;4280250692141 -50 41679977;15799862768947 -51 41679974;-88501\
    50070373 -51 41679919;8858184187 -49 41679916;148983177763 -51 41679915;12280946959385 -50 416\
    79913;-1342157378373 -49 41679911;18523870945733 -51 41679910;-3165628200555 -51 41679884;-820\
    040175717 -49 41679883;11901174362197 -51 41679881;74519433395 -44 41679878;32895011735909 -5\
    1 41679247;4481330581207 -50 41679244;8631839425475 -51 41679212;-23994959387081 -50 41679148;\
    -6906444183187 -51 41679147;1398826966995 -48 41679146;-16116419862933 -51 41679145;4506450352\
    237 -49 41679055;12729582377401 -51 41679052;3522332743237 -51 41679051;-64828314949385 -51 41\
    679049;-5907752589611 -51 41679047;3949067746701 -50 41679046;32596422305975 -48 41678988;1234\
    1732823519 -51 41678987;-56445312109913 -51 41678986;-40145448450403 -51 41678985;338199404061\
    07 -51 41678982;6065942667563 -48 41678956;-4049400472071 -50 41678955;-18938481198783 -51 416\
    78953;-1827221285263 -48 41678950;21752066891031 -50 41678895;315055799593 -48 41678892;419571\
    9415789 -51 41678891;-25288061179511 -51 41678889;-16283628700505 -51 41678887;-1284724930879\
    9 -51 41678886;125693551205 -49 41676271;-7267190726829 -51 41676143;-1943093965671 -51 416761\
    40;-6562169794369 -51 41676139;-379595790419 -46 41675919;42174406054379 -50 41675916;-3190468\
    0768331 -51 41675915;-1009584500341 -48 41675914;3505796122369 -50 41675913;5703913960657 -51 \
    41675909;-9970949798683 -51 41675908;17123625814551 -50 41675887;13742531746487 -51 41675884;1\
    0450238048151 -49 41675883;14650206517765 -51 41675881;1145086540479 -48 41675879;-49219565274\
    15 -51 41675876;872647662891 -50 41675875;-9134240498639 -51 41675823;3164973760871 -50 416758\
    20;-570599978675 -50 41675819;8551767990427 -48 41675817;1678027534113 -50 41675815;1852387094\
    5733 -51 41675814;-4481802308537 -50 41675812;6342163091207 -50 41675811;-480848490029 -47 416\
    75809;10126333660909 -51 41675791;-15345037529215 -51 41675787;5433590246439 -49 41675780;2865\
    0354654451 -51 41675779;-132861812397 -49 41675777;-50192559979415692017 -74 41675247;74418645\
    8929758115029 -77 41675119;8631839425475 -51 41675116;4481330581207 -50 41675115;3511377335025\
    920383015 -75 41674895;14744523262812824962847 -76 41674892;-2124922859511341795883 -76 416748\
    91;-1955285555454237615539 -76 41674890;-1255482097641007982951 -75 41674889;24551877366129065\
    83157 -77 41674885;-789114440131592008567 -77 41674884;3259935595509777072841 -76 41674863;110\
    65408916750086890787 -77 41674860;5766910191981756368835 -77 41674859;5553289052244797805435 -\
    77 41674857;356806145055561933977 -76 41674855;237693002134280042541 -77 41674852;138042337187\
    767343995 -74 41674851;-307887886121080806885 -75 41674799;6042779139981 -51 41674796;84626508\
    96595 -50 41674795;-623174309832784437131 -76 41674793;2063973418393329740711 -77 41674791;-12\
    847249308799 -51 41674790;-6460455514278960048043 -77 41674788;-83471405050871962903 -74 41674\
    787;3949067746701 -50 41674785;-35506587584871 -50 41672079;-1445925623593 -48 41672076;247496\
    8839957 -51 41672044;2590742468213 -48 41671820;28080731237549 -51 41671819;37859115137 -45 41\
    671818;19748646563 -43 41671817;15870238613649 -51 41671813;33407389848321 -51 41671812;-16587\
    992861647 -49 41671727;20921596186975 -51 41671724;19239006150413 -51 41671723;803667464443 -5\
    0 41671721;-14201430088655 -51 41671719;3191902537875 -49 41671718;8947407955747 -51 41671716;\
    -6446700846091 -51 41671714;-5285001452513 -50 41671713;14545417316259 -51 41671692;1086909994\
    1175 -51 41671691;-2258401450857 -51 41671684;38833970955 -45 41671681;4549216172608139299303 \
    -77 41671055;1590143909680068347969 -77 41671052;762737568850911115125 -76 41671020;-362635684\
    8493997928413 -77 41670796;-95287222124654529911 -77 41670795;-319196072934390053307 -76 41670\
    794;-3329842420888830777115 -77 41670793;-1919540161674696814219 -77 41670789;-747849990476917\
    305365 -77 41670788;1558704455895459902549 -77 41670703;722307832883687411863 -77 41670700;-37\
    5337838345747127933 -76 41670699;-353897447849458735265 -74 41670697;194790706859176642245 -7\
    6 41670695;1883180334578173215163 -77 41670694;349106172327882961155 -76 41670692;-32601901048\
    90873683741 -77 41670690;-505486181500645102697 -76 41670689;-25676038093897 -51 41549167;-425\
    76460674647 -51 41549164;-15119044149045 -51 41549163;-547081705977 -48 41549103;7834280564455\
    5 -51 41549099;-10542003663211 -51 41549098;-5043884584023 -50 41549097;502757438403 -49 41549\
    007;7756995190985 -50 41549003;-5554125094525 -51 41549001;-13788591601365 -51 41548998;-15943\
    742515187 -51 41548943;-69723702755817 -50 41548939;5499433377701 -51 41548938;-3578426189305 \
    -50 41548937;4803806253265 -50 41548934;-590820861203 -48 41548879;-3583190378789 -50 41548876;\
    -8545970789117 -50 41548875;43982698091079 -51 41548873;-9021653461015 -51 41548870;-64756667\
    28191 -51 41548847;8196589261273 -51 41548843;34739836170475 -51 41548841;-1744879440435 -48 4\
    1548838;-8913222899063 -51 41548815;-7031199430871 -50 41548811;1175051439823 -48 41548809;133\
    1956456613 -50 41548806;-3945420912627 -51 41548143;6532542959057 -49 41548140;-1127839013583 \
    -49 41548139;87670621169621 -51 41548079;163390080389483 -51 41548075;-32657968191245 -50 4154\
    8074;-291059620829 -46 41548073;2958429506925 -50 41547983;32431883621761 -50 41547979;-841206\
    74857925 -51 41547977;33017590874801 -51 41547974;9375409809225 -49 41547919;-68721371805825 -\
    50 41547915;17379022634183 -51 41547914;-4436588419823 -49 41547913;12412900996677 -48 4154791\
    0;46596071589 -49 41547855;-27503845580023 -50 41547852;-8467853967759 -48 41547851;2131695116\
    3803 -51 41547849;-426019900809 -49 41547846;5591749962205 -50 41547823;-29077756848031 -50 41\
    547819;-668296242667 -48 41547817;21230497449 -41 41547814;90068253415 -46 41547119;2976504098\
    3697 -51 41547116;172303428215 -45 41547115;-8381165368075 -51 41547055;122149954487909 -51 41\
    547051;-19258047780957 -51 41547050;26708239871107 -50 41547049;1810217411561 -50 41546959;-28\
    410002412295 -51 41546955;-17006241895273 -50 41546953;19848032996841 -51 41546950;-1574187247\
    1325 -50 41546895;-186927725074579 -51 41546891;25372735939869 -50 41546890;6150250093695 -51 \
    41546889;4420134242213 -51 41546886;-6387627877225 -51 41546885;832156396323 -51 41546884;1297\
    2852850917 -51 41546831;74953132814611 -51 41546828;36742874858791 -51 41546827;1890923000297\
    5 -51 41546825;447963877687 -46 41546822;-23012756963017 -51 41546820;17295968302479 -51 41546\
    819;872647662891 -50 41546818;-9557375026113 -51 41546767;5596586118943 -51 41546763;469057323\
    2939 -51 41546761;159627570645 -44 41546758;9833186623559 -51 41546756;18580419930303 -51 4154\
    6754;-5851930585903999739911 -77 41546095;-10230237755291701668209 -76 41546092;-6892651878060\
    772739509 -76 41546091;-583169543859406478397 -74 41546031;16568011631178464065301 -77 4154602\
    7;3790138013994841796217 -77 41546026;-404203208154883873611 -75 41546025;21771059697933898904\
    9 -75 41545935;-1113197780497456903257 -76 41545931;-8484131141046425541903 -77 41545929;29839\
    34151051553868343 -77 41545926;-1710376875595525840261 -77 41545871;-11776724122162188394999 -\
    76 41545867;5767224862891725890161 -77 41545866;-111578787038848904061 -76 41545865;1564663347\
    8768766530457 -77 41545862;1704198227112107033717 -77 41545861;292440188616877329545 -77 41545\
    860;3866174211750178345105 -76 41545807;20288287844389178818665 -77 41545804;83481732839702244\
    20053 -77 41545803;6205952241031405170415 -77 41545801;535579058199520515295 -72 41545798;-936\
    103970428617578431 -76 41545796;-33913584415640411415 -74 41545795;138042337187767343995 -74 4\
    1545794;-1426118294349 -51 41541103;-16884443793211 -48 41541007;-14293089191839 -51 41541004;\
    -545733391913 -47 41540975;-95280575431073 -51 41540972;-15119044149045 -51 41540971;251925777\
    72903 -50 41540911;195626754938815 -51 41540908;198417718995965 -51 41540907;9080234337195 -5\
    1 41540906;-2733625756049 -49 41540905;-4923815295723 -49 41540815;-6404497930915 -49 41540812;\
    7734363472401 -51 41540811;1642557101307 -51 41540809;-36092982043801 -51 41540806;-176864198\
    01297 -51 41540751;-10975817175389 -48 41540748;2156206346291 -48 41540747;-15378774273589 -5\
    1 41540746;-26280838659421 -51 41540745;74772239127923 -51 41540742;30776015306697 -51 4154074\
    1;43691416349677 -51 41540740;2109496053551 -51 41540687;-7023271138213 -49 41540684;130723056\
    6351 -49 41540683;12094872745963 -51 41540681;-11611541774835 -50 41540678;47200491427473 -51 \
    41540676;-41473558607 -49 41540674;-368163164993 -47 41540655;32229534449401 -51 41540652;3301\
    3054476415 -50 41540651;63142973543445 -51 41540649;5605049320545 -50 41540646;-1274868616608\
    7 -50 41540644;16597972979591 -51 41540642;-5285001452513 -50 41540641;32480152954447 -51 4154\
    0623;16788715449031 -51 41540620;37631776681981 -51 41540619;758007669633 -51 41540617;8611814\
    040491 -50 41540614;114207903249 -47 41540612;12063118161563 -50 41540610;-1405211725819 -48 4\
    1540609;430437642515 -46 41540079;4705694174715078723623 -76 41539983;1710254162876529465509 -\
    77 41539980;8050804821205 -51 41539951;10387284730676333028713 -77 41539948;-1127839013583 -4\
    9 41539947;4258184765295377408201 -76 41539887;2096590525805699425935 -74 41539884;12896955198\
    788883935315 -77 41539883;-10596813225805031821851 -77 41539882;-4898672095554619106679 -77 41\
    539881;-2050071655750553393945 -77 41539791;-2124045823422341397169 -77 41539788;-192066700152\
    67245965601 -77 41539787;3145274491071003902309 -77 41539785;-1004402401937973347317 -74 41539\
    782;67096034932960341599 -71 41539727;4831677289817640367233 -76 41539724;-2530739001057698584\
    151 -75 41539723;-18392292519250352349417 -77 41539722"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 5631).take 174) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows).drop
        511).take 174 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 511 174 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 563
    (certificateNumeral% "191124884665839292634235077078738480369857757737340616879077877763213\
    282451196065419153544858179985910426")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 346).take 389)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 5631).take 174)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-561448842133886734161 -76 41539721;91508\
    14362309971224021 -77 41539718;-2340819006707180072587 -77 41539717;-1150543530554150285333 -7\
    7 41539716;16851358580675 -51 41539663;2013840371947566838325 -77 41539660;-28822255492505 -5\
    0 41539659;603706877103518735997 -75 41539657;137611283689807300293 -76 41539654;2760330011846\
    473602631 -76 41539652;-17018204949 -50 41539650;1033013694791829926409 -76 41539631;158096031\
    2604781566255 -77 41539628;1823717742817105219741 -76 41539627;657574402292364920373 -75 41539\
    625;1126171269295461934323 -75 41539622;-513697446869133003089 -74 41539620;-38066391367545744\
    99613 -77 41539618;-505486181500645102697 -76 41539617;-7802091928209 -51 41538959;50321019716\
    507 -51 41538956;45677615472285 -51 41538924;2631161300235 -49 41538923;64346506015977 -51 415\
    38703;-21864869432331 -50 41538700;2251549880501 -50 41538699;31351218421815 -51 41538698;-183\
    19547068099 -51 41538697;2415632768749 -49 41538693;67587919748059 -51 41538692;1852727146136\
    5 -49 41538639;50566599884975 -51 41538636;7223386455589 -48 41538635;6014804894377 -49 415386\
    33;12249329949381 -51 41538630;-2823999577959 -48 41538628;30387435622171 -51 41538626;2849644\
    0339133 -50 41538572;27626397142619 -50 41538571;18194919552631 -51 41538564;22769425290449 -5\
    0 41538562;4848418168081 -51 41537935;-827740752043 -48 41537932;-12527334553924177766367 -76 \
    41537900;-6691881638143109971441 -76 41537899;-26154045673239908347025 -77 41537679;-216171055\
    9272669350543 -74 41537676;-37607792301841063126465 -77 41537675;-2675642725522815488553 -77 4\
    1537674;2280947752189210060625 -76 41537673;4371851132474688794233 -77 41537669;18724499254286\
    75552437 -75 41537668;610211479107810381857 -76 41537615;9909953000487056413711 -76 41537612;-\
    2542302732758348050137 -76 41537611;21845392929996696751651 -77 41537609;122871863721465571345\
    99 -77 41537606;-8771685771232503586063 -77 41537604;7564555456335168735799 -77 41537602;-2370\
    9915512321 -51 41536879;-55179083596383 -51 41536876;-2725684203095 -51 41536875;3153287262225\
    3 -51 41536655;18614198027815 -47 41536651;-2795016681157 -50 41536650;-5912800458959 -49 4153\
    6649;9811119000203 -50 41536645;-423366928075 -50 41536644;18292786006201 -51 41536559;1650083\
    3170341 -51 41536555;15917094323933 -49 41536553;6200762006535 -50 41536550;899585274479 -48 4\
    1536548;-5576097610609 -49 41536545;8465273048199 -51 41536527;4839962477387 -48 41536523;-864\
    2403848951 -51 41536516;3639928791939 -49 41536513;1068295032359394903655 -77 41535855;7108243\
    444920455673471 -77 41535852;30027563299115279385 -75 41535851;2536565981103531655525 -76 4153\
    5631;12435636982794382755917 -77 41535627;-13456736643941437844851 -77 41535626;32902007015696\
    52258937 -77 41535625;-6213534934079858430491 -77 41535621;-4273626319231261402487 -77 4153562\
    0;-3705058695448216893735 -77 41535535;-8262067735818399599235 -76 41535531;114616660219751688\
    10405 -77 41535529;1162556067063411675665 -77 41535526;8790517419699712049509 -77 41535524;-12\
    81374028891056014325 -74 41535521;-40352459663625 -51 41475471;-1426118294349 -51 41475468;169\
    44303823289 -51 41475436;4787483676453 -48 41475372;616131104813 -46 41475371;-1669495823789 -\
    51 41475212;1549019042095 -50 41475211;-1106947353609 -47 41475210;-528437965103 -51 41475209;\
    1863222086631 -48 41475205;2571006625339 -49 41475204;375702924807 -47 41475119;6836062943175 \
    -51 41475116;11160431921819 -50 41475115;-3595773575371 -51 41475113;398615973111 -46 41475108;\
    11522336912841 -50 41475106;-41473558607 -49 41475105;28630763792459 -51 41475084;21615032322\
    69 -49 41475083;4085727902841 -51 41475076;5199584187727 -50 41475073;14133293719823 -49 41474\
    447;430437642515 -46 41474444;1499528216729 -48 41474412;50060806319061 -50 41474348;-88250381\
    0889 -47 41474347;22068644916847 -48 41474188;7041162548415 -51 41474187;-40705876021463 -50 4\
    1474186;401145482849 -49 41474185;-6277543977387 -51 41474181;-1500150338103 -49 41474180;5006\
    8410843671 -50 41474095;16664974294319 -51 41474092;5049160378531 -50 41474091;-1617103815970\
    7 -50 41474089;5311281264455 -50 41474084;-8142725108023 -51 41474082;-17018204949 -50 4147408\
    1;-7802091928209 -51 41471343;3826578117185 -49 41471340;50321019716507 -51 41471339;247052664\
    0117 -49 41471279;42209110943811 -51 41471275;10795033172447 -51 41471119;115329401723501 -51 \
    41471115;-11183018595515 -51 41471114;-7611615039321 -50 41471113;28920578855953 -51 41471109;\
    14171440005845 -51 41471108;19435884537435 -51 41471023;73087339555485 -50 41471019;3206730335\
    4279 -51 41471017;5710243583437 -50 41471012;5269701312665 -50 41471009;22884666950615 -51 414\
    70991;11818610244397 -48 41470987;3376086579923 -49 41470980;12553260769169 -50 41470977;48484\
    18168081 -51 41470319;-3064027745943 -51 41470316;-827740752043 -48 41470315;-412903701533 -4\
    4 41470255;-378905270180103 -51 41470251;-3201456195987 -48 41470095;-46046204142395 -49 41470\
    091;-127635269247015 -51 41470090;2288483202615 -47 41470089;2167050236761 -49 41470085;339247\
    75326007 -49 41470084;-5805020114389 -51 41469999;-50509821147939 -51 41469995;74477834690055 \
    -51 41469993;-535612237055 -48 41469988;17064144109501 -49 41469985;-7795873923985 -50 4088564\
    7;-1269783640045 -48 40885644;133644358693 -49 40885612;5366657631673 -48 40885548;-2890595365\
    591 -49 40885547;74464987334383 -51 40885516;3821670401175 -51 40885515;24973740802255 -51 408\
    85455;1330575130881 -49 40885452;1672094860277 -50 40885451;22561159030671 -51 40885420;-42181\
    4866215 -47 40885419;10662716872787 -50 40885417;-42267190377 -48 40885416;-5536508211269 -51 \
    40885414;-11301105980331 -51 40885413;-6131939165129 -49 40885388;-17724019622385 -51 40885387;\
    -1082751684425 -51 40885385;2916757235319 -51 40885384;993348090587 -49 40885382;606435619340\
    9 -50 40885381;26260517647195 -51 40885380;9688348589599 -49 40885295;-1286925354541 -49 40885\
    292;-4636876950605 -49 40885291;-4560810329647 -51 40885289;-8776013312149 -50 40885288;276448\
    8933923 -51 40885287;-2291305862489 -51 40885286;20141284740789 -51 40885285;1701749824019 -5\
    0 40885284;-9128009301133 -51 40885282;6455326688433 -51 40885281;5321219561463 -50 40885260;-\
    363030163859 -46 40885259;-268241915809 -50 40885253;14813350226829 -51 40885252;1301205906495\
    5 -51 40885249;-50759296144213 -51 40884623;-15090456925717 -51 40884620;1036521647211 -47 408\
    84588;34509056150065 -50 40884524;-902210966089 -48 40884523;-35630512502275 -50 40884492;-710\
    1254132313 -51 40884491;31656734901291 -51 40884431;11257677976525 -50 40884428;3056040006275\
    9 -51 40884427;-49238158763365 -51 40884396;1224265023449 -51 40884395;8720290441877 -50 40884\
    393;8275436913471 -49 40884392;6833552652099 -50 40884390;17736478489299 -51 40884389;21693174\
    673065 -50 40884364;7814458843733 -51 40884363;16122318727187 -51 40884361;-13892598121161 -5\
    1 40884360;-3779010488425 -50 40884358;36600799728437 -51 40884357;19788433733129 -51 40884356;\
    1605705259245 -49 40884271;-18008952338151 -51 40884268;9162071089107 -51 40884267;8010219930\
    4951 -51 40884265;5018763489881 -50 40884264;957176291043 -50 40884263;7330002730379 -50 40884\
    262;81696558043117 -51 40884261;31655728552639 -50 40884260;1125946505865 -51 40884258;1251061\
    0139523 -50 40884257;-10377952991471 -51 40881519;8470124420027 -50 40881516;15659289486213 -5\
    1 40881515;9602797055977 -50 40881455;30456542451383 -51 40881451;155374377663 -46 40881391;-3\
    851704778201 -49 40881388;-41493343484177 -51 40881387;10597400176573 -49 40881359;10839685869\
    7043 -51 40881355;2618665823957 -48 40881327;113631742886403 -51 40881323;-8845775680603 -50 4\
    0881321;6668429654403 -51 40881319;39161525228387 -51 40881318;-11510326325799 -50 40881317;16\
    865543958317 -51 40881295;120455182831455 -51 40881291;-555254191099 -49 40881289;-10144001386\
    01 -50 40881287;4425998929167 -49 40881286;-50667984472599 -51 40881285;20531780649057 -50 408\
    81284;-18086762013605 -50 40881199;-86206598309769 -51 40881195;31913076300225 -51 40881193;25\
    995594955725 -51 40881191;3147141860405 -51 40881190;17640917235767 -50 40881189;-472022064658\
    75 -51 40881188;14707790622321 -51 40881185;9642830678901 -51 40881167;49354123634185 -51 4088\
    1163;-5446407014073 -50 40881157;14161748157711 -51 40881156;4287318730919 -49 40881153;-14165\
    094530409 -51 40880495;-420955003059 -49 40880492;38864225042711 -51 40880491;78879589611343 -\
    51 40880431;328654246357435 -51 40880427;15201917702109 -50 40880367;24630204618483 -49 408803\
    64;35824950069173 -50 40880363;28299590781577 -51 40880335;172536330404067 -51 40880331;476840\
    07168321 -51 40880303;384407273667551 -51 40880299;-5964515231659 -50 40880297;-2419846321993\
    5 -51 40880295;50665908502355 -51 40880294;64928295546233 -51 40880293;62066948555047 -51 4088\
    0271;273904638728803 -51 40880267;-1206330843613 -46 40880265;-10598800970417 -49 40880263;-73\
    6953439329 -50 40880262;-88280160342429 -51 40880261;12157362862991 -50 40880260;1730383802402\
    3 -51 40880175;113950998780299 -51 40880171;46795151528103 -51 40880169;1163780219993 -49 4088\
    0167;21735110600665 -50 40880166;50207106157879 -51 40880165;64113480755311 -51 40880164;26623\
    78059659 -48 40880161;70463756285725 -52 40630671;-1409711537549 -49 40630572;146319271941621 \
    -52 40630569;-7491487357121 -50 40630479;8404692937105 -51 40630473;151573986266159 -52 406304\
    71;4730392172441 -50 40630444;6436737835571 -49 40630441;18004741407927 -49 40630438;154019907\
    903097 -52 40630437;413391163697 -49 40630412;1080142887419 -51 40630409;2133444668221 -50 406\
    30406;2509437537165 -51 40630405;55852167072815 -52 40630404;2963859942627 -47 40630380;214097\
    53591053 -51 40630377;1081528522247 -47 40630374;19759085470771 -51 40630373;21926388641983 -5\
    1 40630372;105231743099093 -52 40630371;3429345276529 -51 40630319;1310414683233 -50 40630313;\
    4905593638647 -48 40630311;34832661483109 -51 40630309;7287752190347 -49 40630308;142424792113\
    49 -50 40630307;62553199047527 -52 40630306;13524218859063 -51 40627695;9900933356785 -51 4062\
    7599;25509628341975 -51 40627567;133644358693 -49 40627564;-1269783640045 -48 40627563;1470522\
    1196905 -49 40627503;-11088531124237 -51 40627500;24314322805597 -51 40627499;15115208659869 -\
    50 40627439;1214819665527 -51 40627436;-80012089151427 -51 40627435;24973740802255 -51 4062740\
    7;1672094860277 -50 40627404;1330575130881 -49 40627403;-17588590999947 -51 40627375;344057744\
    4839 -50 40627372;-47680270138735 -50 40627371;-5451122056389 -51 40627369;9106664606209 -51 4\
    0627367;-5536508211269 -51 40627366;2325119424687 -51 40627365;-16058905751867 -49 40627343;34\
    42445703087 -50 40627340;-1906498495655 -48 40627339;-2879271667217 -51 40627337;-841125051113\
    7 -50 40627335;993348090587 -49 40627334;-44244238053619 -51 40627333;3352730114005 -50 406273\
    32;91798159131 -42 40627311;-155666253117 -44 40627308;58181888141633 -51 40627307;-1475237109\
    1119 -51 40627305;-13816253972695 -49 40627303;2764488933923 -51 40627302;2312155140061 -50 40\
    627301;-2292902409743 -50 40627300;-14132823115143 -50 40627299;-2050829977227 -47 40627247;-4\
    636876950605 -49 40627244;-1286925354541 -49 40627243;-15317033498287 -51 40627241;-3571636186\
    9819 -51 40627239;-2291305862489 -51 40627238;-41805966457905 -51 40627237;9776959249177 -48 4\
    0627236;-1774010270945 -50 40627235;6455326688433 -51 40627233;-7723139041449 -51 40627215;-40\
    33708067347 -50 40627212;-59500297049093 -51 40627211;-2834882715279 -49 40627205;138880903916\
    59 -50 40627204;-28086430442641 -51 40627203;9351583745671 -50 40627201;5097134083747 -51 4062\
    6671;5969360723595 -47 40626575;-80351788892597 -51 40626543;1036521647211 -47 40626540;-15090\
    456925717 -51 40626539;-40335196525517 -48 40626479;-157078917476729 -51 40626476;-27316291785\
    0477 -51 40626475;-4356912291 -42 40626473;-158723858632897 -51 40626415;114114976708431 -51 4\
    0626412;-55643956470993 -48 40626411;-64069878237535 -50 40626409;26556587438607 -50 40626383;\
    30560400062759 -51 40626380;11257677976525 -50 40626379;3340424793447 -48 40626377;23117002289\
    2107 -51 40626375;-47057913602295 -50 40626351;114365782352931 -51 40626348;-17660326862349 -5\
    1 40626347;8317810952937 -51 40626345;44386557771055 -48 40626343;40251675943481 -51 40626342;\
    80852294633251 -51 40626341;48133206325851 -51 40626319;-27605491886037 -51 40626316;-60637185\
    802791 -50 40626315;-19839888998215 -49 40626313;29134088817661 -49 40626311;1403362825195 -5\
    1 40626310;-29528988158847 -51 40626309;13877639819291 -50 40626308;-4141830135657 -51 4062628\
    7;47675600551925 -51 40626284;-132192217130763 -50 40626283;-293557424767649 -51 40626281;5377\
    4975840149 -51 40626279;-53420478860807 -51 40626278;21729959089565 -50 40626277;214790714231\
    9 -48 40626276;19887212690741 -51 40626275;33922822114799 -50 40626223;9162071089107 -51 40626\
    220;-18008952338151 -51 40626219;9217698095581 -49 40626217;38471316812919 -48 40626215;733000\
    2730379 -50 40626214;44769204414497 -50 40626213;97797145053083 -51 40626212;48488608178095 -5\
    1 40626211;12510610139523 -50 40626209;-11640329046701 -48 40625551;-3930575302355 -47 4062554\
    8;-1116295759281 -48 40625516;77517188439383 -51 40625452;21754025823717 -50 40625451;-1238764\
    1031019 -48 40625359;30900690098303 -51 40625356;-6673141547173 -49 40625355;232187240324671 -\
    51 40625324;34835765875007 -51 40625323;-59148717077655 -51 40625321;-1210741668663 -51 406253\
    18;1932222086743 -51 40625317;117565918962849 -50 40625292;6655593525745 -49 40625291;-4115434\
    825595 -50 40625289;-17445686183893 -50 40625286;-19316908979347 -49 40625285;2286553147731 -4\
    7 40625284;-16664455038221 -50 40625260;21150514285141 -50 40625259;40708516748281 -51 4062525\
    7;-30539224223973 -50 40625254;-22958814526647 -51 40625253;-6341248157247 -49 40625252;-32081\
    925310629 -51 40625251;66238700462217 -50 40625164;9594546545837 -49 40625163;1956384144533 -5\
    0 40625157;-3356141131061 -48 40625156;-29369700339705 -51 40625155;589062747216655 -51 406245\
    27;-61491313363911 -51 40624524;-37179521275977 -51 40624492;-364226693976969 -51 40624428;-27\
    396930596871 -51 40624427;223018308054503 -52 40624425;555700925930757 -50 40624335;2926422991\
    6837 -47 40624332;80800624392993 -50 40624331;-96161168614933 -51 40624329;2373516700913387 -5\
    2 40624327;29315813840187 -49 40624300;24455507843405 -51 40624299;-375762265559371 -51 406242\
    97;97334048918241 -51 40624294;173708386499363 -51 40624293;273281295437515 -50 40624268;36465\
    72441301 -49 40624267;-72371867753045 -51 40624265;231867063899043 -51 40624262;-1520809545325\
    23 -50 40624261;23706193790903 -49 40624260;546942914557513 -51 40624236;-71788742613701 -51 4\
    0624235;-109321973996423 -49 40624233;415469720349203 -51 40624230;2339418659005 -46 40624229;\
    19433111454895 -48 40624228;232844424537863 -51 40624227;6016571732777 -49 40623503;3135204707\
    727 -49 40623500;1619965873003 -48 40623468;47403591421017 -50 40623404;-4094229161785 -50 406\
    23403;35697561242357 -51 40623311;2537534321965 -48 40623308;4631294373367 -50 40623307"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 735).take 477) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.rows).drop
        223).take 477 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 223 477
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 5805).take 85) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows).drop
        173).take 85 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 173 85 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 562
    (certificateNumeral% "182736830984038770607171029561395193843871514751136418621226324999657\
    5629808509165483361730306971574817755554019160184845028640809358413952347566886243290295\
    6381567510715064355699130528151661559715152027706212493144969842969626238397015268372586\
    81457184614759139252055534351086793131124345680625735303168")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 735).take 477)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 5805).take 85)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-46702406376989 -51 40623276;-16377919391\
    99 -49 40623275;-11476213848635 -50 40623273;-542097399329 -46 40623270;9756232462111 -50 4062\
    3269;-30648636200067 -51 40623244;-157998997833 -48 40623243;1313682653839 -50 40623241;-21796\
    0585495 -46 40623238;6633582572987 -51 40623237;6260823414103 -50 40623236;-15086733838189 -5\
    1 40623151;18691440425281 -51 40623148;-3482772743907 -51 40623147;47372307059173 -51 40623145;\
    10888633276783 -50 40623143;9788340626015 -50 40623142;-728991942631 -48 40623141;15247558721\
    5 -43 40623140;8026439293203 -51 40623138;-1153931955721 -49 40623137;4756175192995 -50 406231\
    16;3163122349989 -49 40623115;3533123792301 -51 40623109;1832610526033 -49 40623108;-563786351\
    1863 -50 40623105;40112977038417 -50 40622479;-2836880531545 -50 40622476;43163579702867 -51 4\
    0622444;633055798069573 -51 40622380;-3681223408713 -49 40622379;27132634511085 -47 40622287;4\
    1451446075639 -51 40622284;26757098630485 -50 40622283;-8667679692709 -51 40622281;-1741429945\
    3553 -50 40622279;-79288900436515 -51 40622278;56212688633009 -49 40622252;194652650271 -51 40\
    622251;-32622270751597 -49 40622249;28793804311497 -49 40622246;21319304673129 -51 40622245;86\
    179514091817 -50 40622220;53528208594843 -51 40622219;-21039195806977 -51 40622217;-4558260387\
    689 -48 40622214;-1985126823337 -49 40622213;2444849580141 -50 40622212;92766506326219 -50 406\
    22127;-86467521372775 -51 40622124;69974299166713 -51 40622123;74786927351811 -51 40622121;277\
    343418256669 -51 40622119;-26308586001541 -50 40622118;11635238322891 -49 40622117;89101507440\
    403 -51 40622116;48008449771677 -51 40622114;-12651712972719 -51 40622113;-2128035730309 -47 4\
    0619407;-42691841367313 -50 40619404;-10377952991471 -51 40619375;-62754746958859 -51 40619372;\
    15659289486213 -51 40619371;6971567133237 -50 40619311;-18514401691477 -51 40619308;781421025\
    5417 -50 40619307;155374377663 -46 40619247;-3851704778201 -49 40619244;-41493343484177 -51 40\
    619243;48924625229815 -51 40619215;41257515490025 -51 40619212;23879691397217 -49 40619211;349\
    50970330111 -51 40619183;4891878925827 -46 40619180;111047630595261 -51 40619179;-108033538394\
    41 -49 40619177;6668429654403 -51 40619175;65160181196337 -51 40619174;-35531305473233 -51 406\
    19173;19292893716845 -51 40619151;94183814527173 -51 40619148;80837052713161 -51 40619147;2533\
    8393974859 -51 40619145;-1014400138601 -50 40619143;-4962105990457 -49 40619142;-5872945060479\
    9 -50 40619141;76092565842419 -51 40619140;-18165863080223 -50 40619055;-14374046954407 -49 40\
    619052;-3947079367025 -51 40619051;10961729720919 -48 40619049;25995594955725 -51 40619047;122\
    96397982399 -49 40619046;11626365832415 -49 40619045;-38583473000921 -51 40619044;318470144512\
    37 -51 40619041;5878498927525 -49 40619023;52087309290131 -51 40619020;28877755020043 -51 4061\
    9019;-4946020898565 -49 40619013;36301878395859 -51 40619012;21375111095253 -51 40619009;-1186\
    5698447777 -51 40618383;-10157267115577 -49 40618380;-14165094530409 -51 40618351;-44284063794\
    567 -51 40618348;38864225042711 -51 40618347;2093960984915 -50 40618287;-113887241097283 -50 4\
    0618284;152008333501835 -51 40618283;15201917702109 -50 40618223;17056803654161 -48 40618220;3\
    5824950069173 -50 40618219;13854120823375 -49 40618217;33731907562557 -50 40618191;92010768380\
    035 -51 40618188;55292133903293 -48 40618187;-630629406041 -47 40618185;27607907962923 -51 406\
    18183;63078163917511 -51 40618182;89872676428789 -51 40618159;-2096690364605 -50 40618156;3283\
    21334218137 -51 40618155;-102185473014627 -51 40618153;-20201237201887 -50 40618151;6438864094\
    9217 -50 40618150;-2951286435899 -51 40618149;40191422504613 -51 40618127;145578525075695 -50 \
    40618124;96743638750759 -51 40618123;3147747470701 -46 40618121;24103617943937 -50 40618119;-1\
    25788447682401 -51 40618118;6966629961175 -49 40618117;207966191621159 -51 40618116;6880629390\
    1997 -51 40618031;-28435322841137 -51 40618028;138992749144451 -50 40618027;254314534865383 -5\
    1 40618025;56183241594569 -51 40618023;434479353487245 -51 40618022;332509651678319 -51 406180\
    21;-156137325057 -50 40618020;26958876926897 -48 40618017;22018121490879 -50 40615311;-1196225\
    9891 -49 40615212;79714753557811 -52 40615209;11589437277459 -51 40615119;29436187165541 -51 4\
    0615113;17030354698789 -51 40615111;-12466235041383 -51 40615084;-8625402978787 -51 40615081;-\
    2552457909963 -50 40615078;60689776595077 -52 40615077;-21876591590873 -51 40615020;-298852362\
    3431 -50 40615017;-8894613899571 -50 40615014;-5721958343011 -51 40615013;18998410399633 -51 4\
    0615011;-16853710717583 -51 40614959;1017611482301 -49 40614953;93782373821 -45 40614951;66969\
    82090855 -51 40614949;-1682270199663 -49 40614947;23103709247229 -52 40614946;-9954879204301 -\
    51 40614924;19449381570973 -51 40614921;-4066204380743 -50 40614918;3944885187079 -50 40614917;\
    7455023968107 -51 40614915;-7609299739187 -51 40614913;46099286786231 -52 40614912;1262756908\
    90189 -51 40611183;90842830253105 -50 40610991;-6086078892479 -49 40610988;68208811799811 -51 \
    40610987;-6979048602273 -51 40610985;11044737896671 -48 40610981;-13792044331031 -49 40610927;\
    -51850114459955 -51 40610924;-19204676374315 -51 40610923;28409400415025 -50 40610921;44511439\
    21029 -49 40610919;30736606516905 -50 40610917;10232109812615 -49 40610915;91068284703671 -51 \
    40610863;22292979414255 -51 40610857;2193750976855 -50 40610855;1139524752191 -46 40610853;198\
    51868165285 -49 40610851;5851858589035 -49 40610831;130476342217629 -51 40610827;1486887264485\
    17 -51 40610821;2107989726411 -48 40610819;4102990085183 -47 40610817;10044068195943 -49 40610\
    816;-84066557404923 -51 40606095;-53261819128235 -51 40606092;-18906794049287 -51 40606060;-12\
    4099656907639 -51 40605868;-19901412041703 -51 40605867;13949589197591 -49 40605865;-180619452\
    349 -48 40605861;177792023729651 -51 40605743;-57198221845793 -51 40605740;25958898364157 -51 \
    40605739;-162506258319437 -51 40605737;17762629772751 -51 40605735;-6815133042549 -51 40605734;\
    -157548834068495 -51 40605733;49138502168627 -51 40605730;89855858759 -48 40605729;-297862394\
    3605 -50 40499567;4447502289397 -51 40499503;-16338851072923 -50 40499499;-31756890563917 -49 \
    40499497;26715193718575 -51 40499407;-1060660530555 -48 40499401;45678747353689 -51 40499375;-\
    49461141878397 -51 40499371;-9002651205067 -48 40499369;30650845402209 -51 40499366;5805618157\
    8755 -51 40499365;491545087521 -50 40499343;6604216102103 -51 40499339;-80061758080597 -51 404\
    99337;-27322012649605 -50 40499334;-35173640376285 -51 40499333;-55986409057673 -51 40499332;-\
    7944254841251 -49 40499279;-11999402669667 -51 40499276;37374220736839 -51 40499275;-177304545\
    41489 -51 40499273;-78774659508917 -51 40499270;36753945099061 -50 40499269;-139063214173681 -\
    51 40499268;-9012940095409 -51 40499267;1890493902669 -48 40499266;-21969550063065 -51 4049924\
    7;-9877908464513 -49 40499241;27020755128785 -51 40499237;-65361121597125 -51 40499236;-629804\
    27330415 -51 40499234;9900933356785 -51 40498543;41101376189945 -51 40498540;13524218859063 -5\
    1 40498539;473850338127 -51 40498479;40201946539833 -51 40498475;-81464085489 -46 40498383;-15\
    530832395759 -48 40498379;6815096374559 -50 40498351;-16938786288511 -48 40498347;-26776555801\
    963 -51 40498345;9444802129225 -51 40498342;6813112702509 -50 40498341;24608911028559 -51 4049\
    8319;-214686930907 -43 40498315;-224564997849 -48 40498313;-19739258257593 -51 40498310;-56372\
    950440437 -51 40498309;-19555057419185 -51 40498308;-155666253117 -44 40498255;-1338478585239\
    5 -51 40498252;91798159131 -42 40498251;-25508594259759 -51 40498249;-73429351136301 -51 40498\
    246;-14330735229643 -49 40498245;17556592381473 -49 40498244;5579988759243 -51 40498243;-14132\
    823115143 -50 40498242;1774774554397 -50 40498191;-19466468803367 -49 40498187;-5401523514749 \
    -50 40498181;12962830556489 -51 40498180;-11197661008127 -50 40498178;-43658261806609 -50 4049\
    7519;-924765398387 -46 40497516;5097134083747 -51 40497515;-9662775997749 -50 40497455;-488310\
    110203201 -51 40497451;7630777432521 -50 40497449;-29655656330133 -51 40497359;-53261448539629\
    1 -51 40497355;-173299152028335 -50 40497353;-1138839627423 -47 40497327;-105825167085927 -50 \
    40497323;-52411747216829 -50 40497321;-36081361325737 -51 40497318;28434172738567 -51 40497317;\
    -77808600257599 -51 40497295;-12903837732747 -47 40497291;-15606464394349 -48 40497289;-88963\
    890149499 -49 40497286;-246195458964323 -51 40497285;20228498440387 -51 40497284;-315827916637\
    69 -49 40497231;-639614768873787 -51 40497228;-198650861478567 -51 40497227;16602716324345 -5\
    0 40497225;-391996459264707 -51 40497222;-259441556098989 -51 40497221;-46786074210333 -49 404\
    97220;-69818893736475 -49 40497219;-165896425645397 -51 40497218;2893697487037 -51 40492527;78\
    658276192487 -51 40492431;3135204707727 -49 40492428;-426584092131 -45 40492399;1619965873003 \
    -48 40492396;50648951367315 -51 40492335;4954630622957 -49 40492332;-29855669699063 -51 404923\
    31;7908131580569 -48 40492239;2537534321965 -48 40492236;4631294373367 -50 40492235;4017376582\
    425 -50 40492233;2432533944211 -47 40492207;-102668540929983 -51 40492204;19708505885073 -50 4\
    0492203;-37758936383129 -51 40492201;-15403157955177 -50 40492198;62351964495237 -51 40492197;\
    16149733555513 -49 40492175;56210500814203 -51 40492172;26510931500699 -50 40492171;-568585033\
    9455 -50 40492169;-3475450399179 -50 40492166;-27493739637755 -51 40492165;11114173460949 -50 \
    40492164;-21858210168243 -51 40492111;-9879723107075 -49 40492108;-2395598351981 -50 40492107;\
    -1896575106349 -50 40492105;29745132720973 -50 40492102;6154378423059 -51 40492101;28061602276\
    97 -49 40492100;22795499437325 -51 40492098;-5391095576989 -51 40492079;18691440425281 -51 404\
    92076;-3482772743907 -51 40492075;3071712087463 -48 40492073;9788340626015 -50 40492070;-67575\
    91808423 -51 40492069;56431332072427 -51 40492068;-13606224801261 -51 40492066;-1153931955721 \
    -49 40492065;6340218421761 -50 40492047;56382467301527 -51 40492044;15085243817885 -49 4049204\
    3;-17505770774335 -51 40492041;4710832041177 -50 40492038;16714303433529 -50 40492037;27711200\
    674591 -51 40492036;8379035962065 -50 40492034;26641484911703 -51 40492033;2749572108087 -49 4\
    0492032;1056138928543 -51 40491503;85850775025477 -50 40491407;-63625468165193 -51 40491404;-8\
    940244692891 -49 40491375;23332044971079 -51 40491372;81264499091745 -48 40491311;178393020651\
    123 -51 40491308;-57391112970767 -51 40491307;10771828594143 -50 40491305;519660643328395 -51 \
    40491215;37890383279661 -49 40491212;30949227387721 -50 40491211;-3361764038339 -45 40491209;-\
    130139929653379 -51 40491206;98266332847237 -51 40491183;34882605988941 -49 40491180;-17810572\
    625611 -51 40491179;234764722079091 -51 40491177;56671392321817 -51 40491174;-105437956967053 \
    -51 40491173;314009020153541 -51 40491151;156227252239431 -51 40491148;171521682778775 -51 404\
    91147;-7067529703265 -48 40491145;-55375262775723 -51 40491142;23266878711399 -48 40491141;-91\
    7874040339 -47 40491140;-114489893169533 -51 40491087;25082600037793 -51 40491084;217777408179\
    63 -51 40491083;95799929371947 -51 40491081;60531803628881 -51 40491078;-143506025925789 -51 4\
    0491077;89185137653917 -50 40491076;-85512369898621 -51 40491074;32862306448945 -49 40491055;6\
    1759812300355 -50 40491052;36416516634763 -50 40491051;170056455000701 -51 40491049;4834385006\
    397 -48 40491046;-1511754833147 -51 40491045;2256294409967 -45 40491044;-4554371384631 -48 404\
    91042;70839784095351 -51 40491041;51100812115521 -50 40490479;21810284757047 -49 40490383;8987\
    1750613441 -51 40490351;-1116295759281 -48 40490348;-3930575302355 -47 40490347;3512182232193\
    5 -51 40490287;23448722481895 -50 40490284;7125476835167 -51 40490283;-4888543351301 -47 40490\
    191;-6673141547173 -49 40490188;30900690098303 -51 40490187;-13736919855449 -50 40490185;20609\
    3487469345 -51 40490159;21931683226591 -51 40490156;170172029378291 -50 40490155;-407638939065\
    45 -50 40490153;-24766699006659 -51 40490150;89621035353219 -51 40490149;47641599932567 -50 40\
    490127;799875708913 -45 40490124;296104628075501 -51 40490123;-14494528431899 -51 40490121;-13\
    975061246971 -50 40490118;74673820185373 -51 40490117;12293057894041 -49 40490116;551028457403\
    81 -50 40490063;46363080951913 -51 40490060;-23014652209307 -51 40490059;1556202715089 -46 404\
    90057;-27480787033537 -51 40490054;15401410588423 -51 40490053;71466549538035 -51 40490052;-45\
    35278880519 -50 40490050;153477685565049 -51 40489999;7471494369797 -48 40489996;2782033843513\
    65 -51 40489995;-1166435449921 -49 40489993;30340509580595 -50 40489990;14557885096323 -49 404\
    89989;-8794483205631 -51 40489988;16275394166239 -49 40489986;6471710816013 -48 40489984;-7726\
    255849795 -49 40489455;-3408952455421 -50 40489359;4587610926655 -49 40489327;-37179521275977 \
    -51 40489324;-61491313363911 -51 40489323;-638371494712867 -51 40489263;-52818101709421 -49 40\
    489260;-634477255235015 -51 40489259;-24965752054013 -50 40489257;-276534318072749 -51 4048916\
    7;80800624392993 -50 40489164;29264229916837 -47 40489163;-43544427063509 -48 40489161;1378360\
    0566463 -51 40489135;-7771449046877 -51 40489132;161843504245103 -51 40489131;-19138145681121\
    1 -51 40489129;-167877296311469 -49 40489126;-25482762404449 -49 40489125;9514784534659 -47 40\
    489103;27368362719717 -50 40489100;265050634856737 -51 40489099;-126199591883969 -50 40489097;\
    182105857173397 -51 40489094;22691040569285 -50 40489093;-128385166508767 -51 40489092;-265752\
    83152805 -49 40489039;-14814193512033 -50 40489036;-504527175715055 -51 40489035;-335715077435\
    339 -51 40489033;-176708507610301 -49 40489030;-96387810647573 -51 40489029;-30490320040457 -5\
    0 40489028;-584274969580329 -51 40489026;-2128035730309 -47 40488303;-79694995798913 -51 40488\
    300;-42691841367313 -50 40488299;-657807480685 -48 40488239;-16671261816013 -50 40488235;65350\
    24523523 -51 40488143;14189711190925 -50 40488139;14001643738455 -51 40488111;76978006667661 -\
    50 40488107;-12760931998279 -50 40488105;12999327983975 -50 40488102;-12510652821635 -51 40488\
    101;37927339977 -45 40488079;54565684408879 -51 40488075;27559410739255 -51 40488073;-11735131\
    14953 -46 40488070;-66790916736999 -51 40488069;35029004544305 -51 40488068;-39550533309 -49 4\
    0487983;6190832781279 -49 40487979;55780761467127 -51 40487977;46038450069191 -51 40487974;561\
    1814429063 -50 40487973;4309366732477 -50 40487972;4284805957229 -49 40487969;13871165031199 -\
    51 40487951;31610940675989 -51 40487947;-4445634783057 -50 40487941;5535032559537 -49 40487940;\
    4225836171577 -51 40487937;-1696851361055 -51 40487279;-25720701684045 -51 40487276;301896170\
    63405 -51 40487275;103817140217093 -51 40487215;-59693906192869 -51 40487211;45137296987799 -5\
    1 40487119"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 1212).take 410) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.rows).drop
        188).take 410 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 188 410 (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 5890).take 342) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows).drop
        258).take 342 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 258 342
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 752
    (certificateNumeral% "119816949662454160842335021500621802398027091874049767462146501871059\
    0827338384741029128352945204959743930617402689148246143325977667013754945676795821005862\
    1337654862458579883630950627957689415995947463366306785738720538925430487467977752159650\
    9642717680311352373412387326883262114795063196177318876991717376")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 1212).take 410)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 5890).take 342)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "210591506151829 -50 40487115;638060037160\
    3 -48 40487113;174580343023099 -51 40487110;25443991679117 -49 40487087;16959267432463 -47 404\
    87083;134077434843219 -51 40487081;1960268492349 -45 40487078;-12707198374719 -48 40487077;-14\
    993837631537 -50 40487055;443267899742047 -51 40487051;2177039157157 -45 40487049;-13937815884\
    783 -49 40487046;209899948471083 -51 40487045;183651465895177 -51 40487044;14866021069471 -50 \
    40486959;565975599704001 -51 40486955;160983693717705 -51 40486953;221022299239097 -50 4048695\
    0;421455941233983 -51 40486949;-81993721450027 -51 40486948;100124183516693 -50 40486945;-3915\
    8830435237 -51 40484207;5248109013207 -51 40484143;12809838557287 -51 40484139;-1204492450971\
    7 -50 40484137;290426173509 -51 40484047;2223403199415 -50 40484041;1029816421173 -51 40484015;\
    -17471736271921 -51 40484011;76187295036409 -51 40484009;-159895541393 -44 40484006;-78113294\
    64573 -51 40484005;-8266655193233 -51 40483919;-24294550739583 -51 40483916;19445863237979 -5\
    0 40483915;40203420597009 -50 40483913;79375570123123 -51 40483910;20359114973993 -50 40483909;\
    -721218717163 -47 40483907;-9597525012275 -51 40483906;7846349024727 -50 40483887;-2223729749\
    897 -51 40483881;-22497652334419 -51 40483877;10208866078239 -50 40483874;-36557964193 -49 404\
    83855;3350189037933 -49 40483851;35503579473751 -50 40483849;-2025658812553 -51 40483846;51911\
    210294529 -51 40483845;-27949476852997 -51 40483842;-12479007091955 -51 40483841;448088113267\
    9 -49 40483840;18083106666793 -51 40482159;1063125330973335 -52 40482156;-14561926907589 -49 4\
    0482095;266040966754139 -51 40482091;544863290269269 -52 40482089;19031197046117 -49 40481999;\
    37824859751419 -50 40481995;4778363479761 -48 40481993;486980555394969 -52 40481990;5536179636\
    045 -47 40481967;46903549074891 -50 40481963;234435898375575 -51 40481961;22221409403747 -50 4\
    0481958;179222712428719 -52 40481957;234988840119 -51 40481871;596015941051907 -51 40481868;13\
    3015439587915 -50 40481867;19821604575773 -49 40481865;169681944374125 -49 40481862;2847807410\
    74807 -51 40481861;495165394789703 -51 40481859;-30545113175027 -51 40481858;12597397651501 -5\
    0 40481807;472345110759345 -50 40481803;37764276436947 -48 40481801;246424070319767 -51 404817\
    98;20478818076379 -48 40481797;239539076471279 -49 40481794;356964428875157 -51 40481792;-7971\
    804322223 -51 40476143;29911879175581 -51 40476047;43000508645945 -51 40476015;29834411279487 \
    -51 40475951;40087209300743 -51 40475948;-20040850082431 -50 40475947;13491844571511 -50 40475\
    945;-7826178728153 -50 40475855;9196871065049 -50 40475849;-21286283310445 -49 40475823;617556\
    2618251 -49 40475820;3304396348093 -46 40475819;-15255574958767 -50 40475817;26215360910537 -5\
    1 40475814;-182758000174651 -51 40475813;-2633566972311 -51 40475727;-9419032586719 -50 404757\
    24;48233432997131 -50 40475723;91472429630839 -51 40475721;3216847506617 -48 40475718;77824117\
    851205 -51 40475717;-3717506566611 -48 40475714;-3162980415507 -48 40475695;-18224843409101 -5\
    1 40475689;-8294879229773 -50 40475685;-5133518076687 -51 40475682;-72256208701713 -51 4047566\
    3;19301160575833 -50 40475660;16743935459143 -51 40475659;-82362068370493 -51 40475657;-488013\
    2005705 -49 40475654;-79467987619261 -51 40475653;45509234849849 -51 40475650;39400340209371 -\
    51 40475649;-48324941567027 -51 40475648;-7730445763249 -48 40475023;13594739598987 -50 404750\
    20;2137631602107 -51 40474988;22685465063923 -51 40474927;-32703362993373 -51 40474924;-979578\
    2434187 -50 40474923;-6914394616477 -49 40474921;37855360669063 -50 40474831;-22064401178207 -\
    51 40474828;18928651958773 -50 40474827;-6873744554409 -50 40474825;6681430257481 -50 40474822;\
    -7671608034951 -51 40474799;52098273518115 -51 40474796;-34787025181809 -49 40474795;20397655\
    54589 -50 40474793;-201131512387643 -51 40474790;12682638139539 -51 40474789;-28154307717065 -\
    51 40474700;7413514312899 -51 40474697;27052991362165 -51 40474694;-6283135733163 -51 40474693;\
    -3137762084809 -49 40474671;37922128964009 -50 40474668;6561896834687 -48 40474667;-167728465\
    96849 -49 40474665;41235741686355 -49 40474662;-40940443614115 -51 40474661;10747398032015 -5\
    0 40474658;-111032935269311 -51 40474657;-27197687225719 -50 40473999;-51436602071171 -51 4047\
    3996;8616650748479 -46 40473964;-11393202909697 -47 40473775;-93503396485257 -51 40473772;1992\
    3949497897 -46 40473771;-40644459709929 -50 40473769;-53869161681643 -50 40473765;232355286219\
    19 -50 40473679;-128334048125007 -50 40473676;380979006818187 -51 40473675;8654655349957 -48 4\
    0473673;254181470253693 -50 40473670;184292757848637 -50 40473669;-3503412842541 -47 40473666;\
    -98714367322429 -51 40473612;-155013602134561 -51 40473611;-32214323407775 -50 40473605;180933\
    903740095 -51 40473602;-65458033254145 -51 40473600;4452174420189 -50 40470895;1833605526543 -\
    48 40470892;-17084345069559 -49 40470891;13159362794853 -49 40470703;-8929305457483 -46 404706\
    99;-149904698226667 -51 40470697;38573434962109 -51 40470693;1511804635283 -47 40470575;292800\
    950587477 -51 40470571;-65719477103 -51 40470569;12501470613933 -50 40470566;-186140222665209 \
    -51 40470565;-35739163807503 -51 40470561;5705802363917 -48 40426895;13019041582299 -51 404268\
    92;7613384384589 -50 40426860;2803351802207 -49 40426796;2054396368613 -51 40426795;-309996471\
    63457 -51 40426668;19273311848727 -51 40426667;3589228354413 -50 40426665;1993311146799 -46 40\
    426661;-15601840686443 -50 40426543;-2179193009781 -48 40426540;1102502269827 -51 40426539;-30\
    113432144459 -51 40426537;1385057416863 -46 40426533;-19248117063209 -51 40426530;120200423995\
    31 -51 40426529;50626997434839 -49 40426508;65318825569913 -51 40426507;-3499766496647 -49 404\
    26505;-1984925091601 -50 40426501;606508940953 -46 40426500;55603136437677 -51 40426497;242667\
    5023423 -49 40426496;37842809511787 -51 40422767;179397302633823 -51 40422764;94044756465659 -\
    51 40422763;853290471425 -51 40422703;-30038104739917 -50 40422699;-1761955302229 -48 40422575;\
    36858955605631 -49 40422571;3924022827907 -51 40422569;55716080358515 -51 40422565;-569560661\
    4879 -50 40422447;42102845845127 -49 40422443;-610894297073 -47 40422441;-19499854901017 -51 4\
    0422437;23784233635135 -51 40422433;61118263198181 -51 40422415;19863931543109 -47 40422411;-6\
    263658780709 -51 40422409;93418184573073 -50 40422405;-21538868223761 -51 40422404;59464996816\
    5 -44 40422401;3146845303117 -49 40422400;73338412997751 -52 40418668;-5219249313077 -51 40418\
    603;144229305551779 -51 40418601;5549872642389 -51 40418475;-20547880224339 -51 40418473;65549\
    61255049 -47 40418469;22990296844083 -51 40418351;1852355610535 -50 40418347;54484751728699 -5\
    1 40418345;12908646129151 -50 40418341;158762550727117 -51 40418338;36337917077173 -50 4041833\
    7;4958854022199 -50 40418315;12793682242527 -49 40418313;11216667140347 -49 40418309;395442815\
    75253 -51 40418305;153137954730009 -52 40418304;44366395569123 -51 40410511;1056138928543 -51 \
    40410508;64343973188009 -51 40410476;-96705813170511 -50 40410412;-43722313430395 -50 40410411;\
    -46162049115971 -51 40410409;-80049344549223 -50 40410284;-6349285665337 -50 40410283;-310184\
    20619191 -50 40410281;2707001905135 -49 40410277;-176346221593069 -51 40410159;-621264290865 -\
    47 40410156;31074856589527 -51 40410155;67062044039917 -51 40410153;9108341707027 -48 40410149;\
    78183121541361 -51 40410146;12627374071531 -51 40410145;17741484936219 -48 40410124;539582467\
    3465 -50 40410123;-6985720763555 -50 40410121;53886220106073 -51 40410117;51177854702313 -51 4\
    0410113;-125281416014197 -51 40410112;-3408952455421 -50 40406383;732403376212853 -52 40406380;\
    -7726255849795 -49 40406379;-183875476240813 -51 40406319;-1053085306424367 -51 40406315;9233\
    5645777675 -51 40406313;-16113478445141 -50 40406191;-21496051533545 -50 40406187;248008825426\
    11 -50 40406185;16533686675571 -47 40406181;42160355589635 -51 40406063;38214138355367 -51 404\
    06059;-39155956823255 -49 40406057;-67185123887599 -50 40406053;140122590956413 -51 40406049;2\
    0075217837115 -50 40406031;25063202425133 -51 40406027;-113707965198173 -51 40406025;-42454093\
    549325 -50 40406021;26623010625243 -49 40406017;238707729369895 -52 40406016;77923060030483 -5\
    1 40361228;568548964575 -47 40361224;-2410096577 -42 40361167;6634612835901 -51 40361160;21992\
    706091231 -52 40361159;-26271266877013 -51 40361096;-3133981076851 -51 40361094;-826418016983 \
    -50 40361093;89571526927405 -52 40361092;14284962540785 -51 40360972;398331484977 -48 40360971;\
    2405580980049 -50 40360968;-1889695953611 -50 40360966;133144251711 -45 40360964;222620072576\
    59 -50 40360961;20519660330247 -51 40360960;7764153232015 -49 40357103;19499293659335 -51 4035\
    7100;-20339295917289 -51 40357099;19836357417529 -51 40357096;7154417666171 -51 40357095;29089\
    68336655 -50 40357071;65338040791987 -51 40357063;-2639595867895 -51 40357007;92845313982059 -\
    51 40356999;8977213237739 -51 40356998;29458095158675 -51 40356997;34897384154771 -51 40356996;\
    -27334258159397 -51 40356879;24161524695611 -49 40356875;-2389938125419 -50 40356871;73441556\
    30179 -51 40356870;22895930450575 -51 40356868;15609179312667 -50 40356865;-49760978477 -51 40\
    356864;7263418335987 -49 40355180;88679480592791 -51 40355023;3612531559101 -47 40355019;70679\
    3820282525 -52 40355015;100283425989085 -51 40355014;-12752962994133 -50 40354955;-11273604478\
    037 -51 40354950;-23762138668789 -51 40354949;126342966642601 -51 40354948;12624673577945 -50 \
    40354827;61250947127155 -50 40354822;-73083418515727 -51 40354820;102924028512477 -52 40354816;\
    882924359022118936201 -76 8322412;407006815192315066463 -76 8322411;-9733021807512047362177 -\
    77 8322347;72897262016966527957 -73 8322346;-1235535840600711123459 -76 8322345;-5429208572459\
    844424541 -77 8322284;-137061908883823436429 -73 8322283;838860576630733668157 -75 8322281;-65\
    3331326432761419313 -77 8322280;203641555632822964739 -77 8322279;5733469661086355301627 -76 8\
    322187;111638390904354075343 -77 8322186;540043375364000519557 -76 8322185;-590442178919120199\
    9221 -77 8322183;-1515015810008467611261 -77 8322124;714094059848098864245 -76 8322123;-181081\
    990715748537127 -74 8322121;-83326669089005954769 -74 8322120;843366295820615782881 -77 832211\
    9;-1068954433893677875455 -75 8322091;-35942371768842860837 -75 8322089;363423722300560471865\
    3 -77 8322087;286506891853104317541 -77 8322059;518803761997647331519 -77 8322057;-15093326568\
    32762765947 -77 8322055;2722848040301785230471 -75 8321388;-19671326490629006077 -75 8321387;-\
    34761414579668728631497 -77 8321323;492887060460604844827 -73 8321322;1494056810524274903233 -\
    77 8321321;2974678042879806349929 -76 8321260;1323293791800850247477 -77 8321259;5755559914981\
    389835769 -76 8321257;-1232393867965882249491 -76 8321256;-6865989619396893093 -72 8321255;158\
    81739601045577750145 -77 8321163;1319920803824642742073 -76 8321162;-4710284110672001342335 -7\
    7 8321161;149232088331833276599 -71 8321159;11575000867714991316109 -77 8321100;10080002198301\
    6736589 -76 8321099;-655229993924958835123 -76 8321097;-2134409886873671489939 -77 8321096;-53\
    483845207995726485 -76 8321095;4283633127987907090473 -77 8321067;481238619594202010439 -75 83\
    21065;286519640347897155667 -75 8321063;-1930904398774097869083 -76 8320364;291518214569879047\
    0483 -76 8320363;-1104766573645304230341 -76 8320139;21417644341175874011 -71 8320138;-1332901\
    652040001964443 -75 8320137;221655481307552563433 -73 8320133;-690972357359632218343 -75 83201\
    32;-12389469848853614269415 -77 8320076;1970235617189611348663 -76 8320075;-761313220262975754\
    9987 -77 8320073;219002281945202262661 -76 8320072;472855223180564706641 -76 8320071;321524566\
    2517526419203 -76 8320068;1367136287768573833387 -77 8320067;2632059901652942024473 -77 832006\
    6;1229585762822852585859 -77 8320011;-108428067541853753441 -73 8320004;756596861570802532227 \
    -77 8320002;741687306551304011404186742481 -103 8319340;161061452670549247169596366625 -102 83\
    19339;-1865693137261159077529259067779 -103 8319115;282479638862338078948297765591 -103 831911\
    4;-111269300714473067723791199415 -102 8319113;-41930321927050324791318495887 -101 8319109;299\
    278006609614371046917508403 -102 8319108;-152257728223761782236554541643 -101 8319052;21827964\
    8262410238512029227673 -102 8319051;-35661865682998038568480954131 -98 8319049;155066724220357\
    900721408721475 -101 8319048;209811935423278188100930620025 -102 8319047;290226997492814046258\
    802627949 -101 8319044;-94886240576387408755468125477 -100 8319043;-80834595992330067423546769\
    991 -103 8319042;3483048702173 -49 8125836;-6098450657097 -51 8125804;-15056733506315 -50 8125\
    740;-9934322301167 -50 8125739;5642925155039 -50 8125738;6845032972693 -51 8125737;-1015995615\
    1053 -50 8125676;-2993607546201 -50 8125673;3924902660745 -51 8125644;-2359137145249 -50 81256\
    43;-12593854634999 -51 8125641;1453994076979 -51 8125639;-3425092503611 -51 8125638;3128941683\
    9393 -50 8125580;5230285451829 -51 8125579;4475982173297 -49 8125578;-35646517577 -48 8125577;\
    -4616146365651 -51 8125575;12196674549313 -51 8125574;20901129596741 -51 8125548;101407772507\
    3 -50 8125547;-18088997427801 -51 8125545;-78538516791 -43 8125543;1504611021509 -51 8125542;4\
    0085633961 -50 8125484;2742703090193 -51 8125483;-26870017811857 -51 8125481;4519252399777 -5\
    1 8125479;-8981592725277 -51 8125478;-5200223281945 -51 8125452;-2988298319089 -50 8125451;-68\
    9746663837 -50 8125449;-942850445417 -50 8125447;14945539652007 -51 8125446;-450887745565 -48 \
    8124812;17792427095703 -51 8124780;-83957795890623 -51 8124716;-1743606460035 -48 8124715;-528\
    2659412017 -48 8124714;-5327665322387 -48 8124713;1108585220745 -47 8124652;52527742975131 -5\
    1 8124649;44552562059 -49 8124620;542265396049 -46 8124619;-1975124618423 -49 8124617;74150221\
    68317 -50 8124615;-572201042983 -48 8124614;130994446235061 -51 8124556;79329554404375 -51 812\
    4555;-28823412315929 -51 8124554;-23786197934641 -50 8124553;-3917769082405 -51 8124551;125814\
    23581111 -49 8124550;66046649255391 -51 8124524;5652475832431 -50 8124523;-19729933958517 -51 \
    8124521;3923320495311 -50 8124519;8376154509729 -51 8124518;13115139181317 -50 8124460;2578137\
    8891741 -51 8124459;1822488081875 -49 8124457;8518275545063 -50 8124455;9689318642245 -51 8124\
    454;98541023615974401135 -76 8123788;-526940505499033980883 -77 8123756;407006815192315066463 \
    -76 8123755;992255719403741395059 -75 8123692;14041492460001016412069 -77 8123691;-31287112332\
    693 -51 8123690;-1796369775667 -48 8123689;-1676059988765274775165 -77 8123628;714094059848098\
    864245 -76 8123627;-8884529375627 -50 8123625;-1651399922103736879139 -76 8123596;159972208885\
    7091036941 -77 8123595;-26829033016091 -51 8123593;4450794383117 -51 8123591;2451382969319 -5\
    0 8123590;905256036101954435231 -76 8123532;-2758508721444269137041 -75 8123531;45034034482329\
    81789139 -77 8123530;3716873259392689571525 -77 8123529;-232520730344214123303 -74 8123527;472\
    0735758736645197321 -77 8123526;-2587746613405485049413 -76 8123525;-944254183011320036115 -7\
    5 8123524;-2889772635857072542671 -77 8123500;-45147729797086016279 -74 8123499;-6479610834406\
    752457431 -77 8123497;-114748625496005207761 -74 8123495;2943337928467167732227 -77 8123494;22\
    12227412386797234249 -76 8123492;-40577561359645557229 -75 8123491;-1392894515733126761215 -7\
    7 8123468;-137061908883823436429 -73 8123467;-943508827299613235259 -76 8123465;84336629582061\
    5782881 -77 8123463;-806959280588165777759 -76 8123462;2331441097603055770563 -76 8123460;4055\
    719352602100544335 -77 8123459"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 1622).take 429) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.rows).drop
        86).take 429 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 86 429 (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6232).take 230) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows).drop
        88).take 230 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 88 230
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 659
    (certificateNumeral% "643617379342515174669489854888814573251260620920859981947857261786315\
    6770411380577540077926874783943289805101765092050554608285739173541288322644372013033702\
    01478990572182")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 1622).take 429)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6232).take 230)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "203641555632822964739 -77 8123458;1010548\
    969222786549787 -75 8123404;5244368461387059675935 -77 8123403;23021181019569 -51 8123401;-128\
    5171610841 -51 8123399;6924332106547 -51 8123398;-96672300764082998299 -74 8123396;-7295911363\
    44489655309 -76 8123395;-3815499340443495375633 -77 8123394;952360923973433102657544792789 -10\
    3 8122764;104554596403371133855245154877 -101 8122732;-19671326490629006077 -75 8122731;262040\
    3360821203434687943822077 -103 8122668;1050677950140070330243111066053 -101 8122667;5228139988\
    106942610135 -77 8122666;3589998473370542072211 -76 8122665;6010557850597983030073 -76 8122604;\
    100800021983016736589 -76 8122603;-474875957846438868719 -75 8122601;835543895660087886262078\
    680801 -103 8122572;318714481414142284370001222079 -102 8122571;8666528319212712564121 -77 812\
    2569;-1429211742667124696599 -77 8122567;805384127313560667457 -75 8122566;4352376706107846633\
    33225948557 -103 8122508;671057477807676789149934926415 -103 8122507;-614672214378732320384339\
    693765 -103 8122506;-614110409737138051289500188007 -103 8122505;-3008960560672924194961 -77 8\
    122503;-598202838377249161095822923209 -102 8122502;948340716027265179780755905109 -103 812250\
    1;150755820990175406197238007467 -102 8122500;319968081622042202976371521 -100 8122476;1974100\
    498110908507505637471515 -103 8122475;-46307197566914470896069251245 -99 8122473;1376680165744\
    151819995 -77 8122471;338502805699936160710267703847 -103 8122470;3895696841204750174487176110\
    21 -102 8122468;-594758888405923629851262974755 -103 8122467;285533414383565210857506518057 -1\
    03 8122444;1323293791800850247477 -77 8122443;93155517734300758402779767541 -102 8122441;-5348\
    3845207995726485 -76 8122439;1119445074761827095097956181121 -103 8122438;-4226694888759354221\
    3256867569 -99 8122436;-914528266296712234330488874019 -103 8122435;-6865989619396893093 -72 8\
    122434;-6098450657097 -51 8121708;3483048702173 -49 8121707;10677547269113 -49 8121484;-248831\
    81560801 -51 8121483;4475982173297 -49 8121482;-35646517577 -48 8121481;5642925155039 -50 8121\
    477;6845032972693 -51 8121476;20901129596741 -51 8121452;-2286469606495 -48 8121451;-567628594\
    8363 -49 8121449;-78538516791 -43 8121447;-2993607546201 -50 8121444;-289881438911 -47 8121388;\
    3333802875469 -50 8121387;-917083953909 -47 8121385;3011931710643 -50 8121383;-8981592725277 \
    -51 8121382;-12593854634999 -51 8121380;1453994076979 -51 8121379;-3425092503611 -51 8121377;-\
    11176819920123 -51 8121355;-689746663837 -50 8121348;-942850445417 -50 8121347;14945539652007 \
    -51 8121345;17792427095703 -51 8120684;-450887745565 -48 8120683;117045594554781 -51 8120460;-\
    578530185781 -48 8120459;-28823412315929 -51 8120458;-23786197934641 -50 8120457;-528265941201\
    7 -48 8120453;-5327665322387 -48 8120452;66046649255391 -51 8120428;14521157598391 -50 8120427;\
    -11823851520461 -50 8120425;3923320495311 -50 8120423;52527742975131 -51 8120420;217913855181\
    01 -50 8120364;25959589139977 -51 8120363;7201955831493 -48 8120361;25412705599855 -51 8120359;\
    9689318642245 -51 8120358;-1975124618423 -49 8120356;7415022168317 -50 8120355;-572201042983 \
    -48 8120353;27218343811887 -51 8117644;-18659914708971 -51 8117612;-45289939420087 -50 8117388;\
    13769211324683 -50 8117387;-11213700909109 -50 8117386;34465240127855 -51 8117385;-9089499754\
    055 -50 8117381;580558866299 -50 8117380;-25013390392047 -51 8117324;12396740299099 -51 811732\
    1;1178264142643 -51 8117316;-7176674001357 -50 8117292;651300368505 -48 8117291;-1988489125755\
    7 -50 8117289;-134514010325 -51 8117287;-23605536448063 -51 8117286;-27511671129577 -51 811728\
    4;4915047022223 -51 8117282;-3156665915883 -50 8117281;-30128576657779 -51 8117260;85061897531\
    21 -51 8117259;-12812360032631 -51 8117252;3816372967761 -50 8117250;5487423508935 -51 8117249;\
    -313175787850021894057 -77 8116620;3080317379556284330853 -77 8116588;-1351679858522817948242\
    7 -77 8116364;-720700244882160040461 -77 8116363;839826234731440381301 -77 8116362;10068271609\
    25427317203 -75 8116361;884356836710620749957 -77 8116357;290015702770972163107 -77 8116356;-1\
    050435992919491731259 -77 8116300;459204056184002466159 -75 8116297;1915426989498437198103 -7\
    6 8116292;12391468317459261116155 -77 8116268;-1813793264532053850329 -77 8116267;-14835152862\
    541437020793 -77 8116265;-2178565966803511000071 -77 8116263;-1955819769601333815455 -77 81162\
    62;1873033532537323308497 -75 8116260;-2317899275279487894789 -77 8116258;14750074295803907874\
    31 -76 8116257;-18614866615215 -51 8060268;-3890649161359 -50 8060267;-4448719616507 -51 80602\
    04;29386535356067 -50 8060203;-20091368054027 -51 8060202;-2767926401703 -47 8060201;-38178853\
    0291 -47 8060140;32304565236223 -51 8060139;-22279739258521 -49 8060137;-18342450415529 -51 80\
    60135;14653877107629 -51 8060044;-74807769736815 -51 8060043;19026649430981 -51 8060042;154002\
    33400833 -50 8060041;11256067358707 -49 8060039;-18806028027721 -51 8059980;911647263723 -48 8\
    059979;146213730113 -46 8059977;158432754455 -46 8059975;-10658597576475 -51 8059948;-17073111\
    825511 -51 8059947;2651571686287 -49 8059945;19922790021613 -51 8059943;-6508987568475 -51 805\
    9916;2067865734435 -49 8059915;-954665014591 -47 8059913;9831106471917 -51 8059911;-1930533490\
    1461 -51 8059244;-6412148856489 -50 8059243;129586953104903 -51 8059180;149010789353251 -51 80\
    59179;-47639976074475 -50 8059178;-48144398309289 -50 8059177;-4606185344475 -50 8059116;37759\
    173413773 -51 8059115;-69497191576943 -50 8059113;22225390057559 -51 8059111;1733359806287 -4\
    7 8059020;-94322216041291 -50 8059019;11794500706791 -48 8059018;17775336257079 -49 8059017;19\
    7117027874803 -51 8059015;8580045841063 -51 8058956;-8630428931993 -49 8058955;47616305447497 \
    -51 8058953;10969434091919 -49 8058951;6287419643171 -49 8058924;-55229716951145 -51 8058923;5\
    872201737263 -49 8058921;30653161764107 -50 8058919;-250276890239275826505 -77 8058252;-967259\
    1193292151649851 -77 8058220;3073452047961322255187 -76 8058219;4692060470986903320501 -76 805\
    8156;20351975076176506013595 -77 8058155;-28286915244767 -51 8058154;-216942735281 -44 8058153;\
    -212629331181646482379 -75 8058092;417493766080682186915 -76 8058091;-54683939725053 -51 8058\
    089;-2211424348277 -48 8058087;-7097432176879057502437 -76 8057996;-19171849455337332883289 -7\
    7 8057995;2404715547695296829591 -77 8057994;-2105912448112059912129 -77 8057993;1717741635034\
    848440855 -77 8057991;-1090210123819089366657 -77 8057989;-6405867596836446407275 -77 8057988;\
    2292339654289167959219 -77 8057964;-12500380610207804710371 -77 8057963;-116753026590257446257\
    7 -77 8057961;219002281945202262661 -76 8057959;503823219932082230469 -76 8057956;220942095565\
    513631683 -73 8057955;-7404054530485355405327 -77 8057932;223154749891660280453 -74 8057931;-7\
    49330873204150819949 -75 8057929;473364361253786301777 -76 8057927;132860959643249280385 -73 8\
    057924;799741471098082121335 -74 8057923;2632059901652942024473 -77 8057922;281870002177451448\
    3359 -77 8057868;-3235173893705101229363 -77 8057867;-3790974720647 -51 8057865;1003416502646\
    1 -51 8057863;-2743338195610027393423 -76 8057860;651386530416589385457 -75 8057859;2007629325\
    415508817059 -77 8057858;510940845215785212273 -75 8057228;193142627272520459951325572817 -10\
    3 8057196;94408255779417074170912448289 -102 8057195;790630986382402362794660256163 -103 80571\
    32;683610673808037759042554365755 -101 8057131;-1201651203340148581885 -75 8057130;-5537367338\
    21280710529 -77 8057129;-407115486237505014123534023317 -103 8057068;6296926526797450444442572\
    15063 -103 8057067;-6025041295834068299413 -76 8057065;16990444704003446517 -74 8057063;158531\
    434149964246332091624591 -103 8056972;195890235930682467544760963935 -103 8056971;161843579034\
    2539974019553915607 -103 8056970;-886295921722712801763488885943 -102 8056969;-203706933717487\
    806251387059755 -100 8056967;-71024214418239265312449708687 -101 8056965;229157251185738434954\
    073836851 -102 8056964;2886597780348776991717 -76 8056940;412262642646686174985813719415 -101 \
    8056939;-373906712356545648358549534295 -103 8056937;155066724220357900721408721475 -101 80569\
    35;-28154796093868839920067366681 -103 8056932;-1923883132164100287643 -76 8056931;-3057371180\
    1924312077253596275 -103 8056908;-207988935382684485591041617189 -103 8056907;-452205076701047\
    811549792320177 -103 8056905;350217298740291814486296349305 -102 8056903;110525095778088637251\
    7600142541 -103 8056900;-125742111795265909605129897253 -100 8056899;-808345959923300674235467\
    69991 -103 8056898;299473285307 -51 8056172;-3053244960589 -50 8056171;-9095003772077 -51 8056\
    108;110355518910161 -51 8056107;-31127852333505 -51 8056106;-29714954046177 -51 8056105;263623\
    96284715 -51 8056044;-32285907551531 -51 8056043;-10181368661729 -51 8056041;21096132225135 -5\
    0 8056039;-4667134313259 -51 8055948;-61982832279127 -50 8055947;42915941307631 -50 8055946;19\
    160438710349 -50 8055945;14162353457165 -48 8055943;-31287112332693 -51 8055941;-179636977566\
    7 -48 8055940;-1199872633493 -50 8055915;-6131975606497 -51 8055913;-1872894549787 -50 8055911;\
    -8884529375627 -50 8055908;2851505061909 -51 8055852;1692695604261 -48 8055851;2823207650300\
    5 -50 8055849;6542795688225 -51 8055847;-26829033016091 -51 8055844;4450794383117 -51 8055843;\
    2451382969319 -50 8055841;-627700944413 -46 8055820;2251904999119 -50 8055819;8933985467045 -4\
    9 8055817;27572545984267 -51 8055815;23021181019569 -51 8055812;-1285171610841 -51 8055811;692\
    4332106547 -51 8055809;6464877522050211217219 -77 8055148;2789847533955655079191 -76 8055147;8\
    069788535415450233045 -76 8055084;14909540263855624871837 -77 8055083;-5300121921639472319475 \
    -77 8055082;327343380712613925383 -76 8055081;1934359353627151498665 -75 8055020;-638397218146\
    0384774765 -77 8055019;4424596001286823122971 -77 8055017;5703786019623616942589 -77 8055015;-\
    7441908885060191408517 -76 8054924;-18480266124115882066693 -77 8054923;1854376514469063407882\
    3 -77 8054922;21321235236663355393353 -77 8054921;30138896781953917128803 -77 8054919;52281399\
    88106942610135 -77 8054917;3589998473370542072211 -76 8054916;446114833480974744037 -77 805489\
    1;-1698500572823006524715 -77 8054889;1755545026308911654967 -76 8054887;-47487595784643886871\
    9 -75 8054884;-6028580073059373153239 -77 8054828;1842042401026298961069 -76 8054827;177301757\
    34062365728225 -77 8054825;236819791878706175433 -73 8054823;8666528319212712564121 -77 805482\
    0;-1429211742667124696599 -77 8054819;805384127313560667457 -75 8054817;-21978219011157 -50 80\
    54124;2443164379553 -47 8054123;397437136305 -47 8053900;-45910347323397 -51 8053899;344565350\
    07133 -51 8053898;11819186122871 -51 8053897;-8142045149355 -49 8053893;4921331018733 -49 8053\
    892;-2199378638757 -51 8053868;-54166874700107 -51 8053867;27248482451299 -51 8053865;-1894629\
    3692935 -51 8053860;-8977481292825 -51 8053859;-19649623541977 -50 8053771;713562634549 -46 80\
    53764;21350396113843 -51 8053763;-7632555499391 -51 8053100;-49970522754863 -51 8053099;-46745\
    800850907 -50 8052876;-52588993670609 -49 8052875;111798655847477 -50 8052874;-5319087179561 -\
    47 8052873;3904518895547 -46 8052869;24446284562819 -49 8052868;-3162906948371 -49 8052844;-29\
    049969204455 -51 8052843;44777743976521 -49 8052841;350954819153581 -51 8052836;13158259489762\
    7 -51 8052835;-23171136695529 -51 8052108;-27061321694259 -51 8052076;-3890649161359 -50 80520\
    75;-3892755593801 -49 8052012;10925333177597 -48 8052011;-20091368054027 -51 8052010;-27679264\
    01703 -47 8052009;-381788530291 -47 8051948;32304565236223 -51 8051947;-22279739258521 -49 805\
    1945;-18342450415529 -51 8051943;-30026080159803 -51 8051852;-82097463184775 -51 8051851;20148\
    702878423 -50 8051850;20906271933461 -50 8051849;11256067358707 -49 8051847;-45820409960569 -5\
    1 8051845;-29451094573229 -51 8051844;-22026868205713 -51 8051788;911647263723 -48 8051787;152\
    78290879699 -51 8051785;158432754455 -46 8051783;-15160519242753 -50 8051780;-63671743568783 -\
    51 8051756;-11200357649465 -51 8051755;9111333126447 -50 8051753;19922790021613 -51 8051751;-5\
    8815038978125 -51 8051748;956539479805 -51 8051746;-3825133103377 -49 8051745;-1632118035561 -\
    48 8051724;4568585714729 -49 8051723;-954665014591 -47 8051721;9831106471917 -51 8051719;-4431\
    2409887217 -51 8051716;-3050645819805 -50 8051714;-874846604871 -51 8051713;21912511148785 -5\
    1 8051084;3208600191671 -51 8051052;-6412148856489 -50 8051051;290077922986715 -51 8050988;232\
    79265867309 -48 8050987;-47639976074475 -50 8050986;-48144398309289 -50 8050985;-460618534447\
    5 -50 8050924;37759173413773 -51 8050923;-69497191576943 -50 8050921;22225390057559 -51 805091\
    9;143283637997265 -51 8050828;-16497755628189 -48 8050827;119930251649111 -51 8050826;11676241\
    2400943 -50 8050825;197117027874803 -51 8050823;-35744688267465 -50 8050821;-229569449703 -46 \
    8050820;-236495184305 -48 8050764;-8630428931993 -49 8050763;25282157365053 -50 8050761;109694\
    34091919 -49 8050759;-10523764692073 -50 8050756;44384419678335 -51 8050732;-16937778500285 -5\
    1 8050731;18584595220225 -49 8050729;30653161764107 -50 8050727;42020445919803 -50 8050724;-12\
    32522027107 -50 8050722;11142039504621 -51 8050721;-25640640580133 -51 8050028;4716810651497 -\
    51 8050027;-71926108711117 -51 8049804;31594664370753 -50 8049803;7973815424065 -51 8049802;59\
    672678751145 -51 8049801;-28286915244767 -51 8049797;-216942735281 -44 8049796;-1180764973585\
    9 -50 8049740;-4918298509287 -49 8049739;46846659799653 -50 8049737;7586748499 -50 8049735;-54\
    683939725053 -51 8049732;-2211424348277 -48 8049730;-398778654761 -48 8049676;5953124461635 -5\
    1 8049675;-3790974720647 -51 8049668;10034165026461 -51 8049666;-1317862551553300364355 -75 80\
    49004;-993210030960025981049 -76 8049003;5881707223678588482061 -76 8048780;164005905325068277\
    21297 -77 8048779;-806333337470197764369 -75 8048778;-8306811678894988106229 -77 8048777;-1201\
    651203340148581885 -75 8048773;-553736733821280710529 -77 8048772;-2658677377918825227681 -77 \
    8048716;-55341345175206356387 -75 8048715;88864833160640026077 -74 8048713;2092202951267564689\
    895 -76 8048711;-6025041295834068299413 -76 8048708;16990444704003446517 -74 8048706;228573255\
    8619584373347 -76 7994667;1471127323873994040081 -77 7994666;2263153794883931168577 -77 799466\
    5;1708808727357278314393 -75 7994569;209203874996094525157 -74 7994566;494900320658918743553 -\
    77 7994444;-825998366833216941671 -75 7994443;-6354579257855043145819 -77 7994441;-60878777148\
    22481361917 -77 7994438;160894982036014876579 -77 7994379;164567564605819090813 -77 7994377;27\
    0521331690877531345 -75 7994374;2689185080837405161155 -76 7992684;-3072437942784754277335 -7\
    7 7992683;22756077692791459120489 -77 7992619;686736935960766622511 -77 7992618;16225092163516\
    64535841 -77 7992617;14875607010595905449653 -77 7992523;-7966613475125251108457 -77 7992521;-\
    3738060603526789580989 -77 7992518;-14229539162385912925685 -77 7992459;-237070159671004039418\
    5 -76 7992458;-2095713779114766569097 -77 7992457;-6179495262219684572925 -77 7992454;-3170924\
    709541217273069 -76 7992453;-652972525421928948771 -76 7992452;-1028401744645699611761 -75 799\
    2396;-5643594651617815389165 -76 7992395;-14831023936633160653413 -77 7992393;-808396027665948\
    7775993 -77 7992390;1432973678364192834249 -75 7992388;36789458429959859091 -70 7992387;-40577\
    561359645557229 -75 7992386;2755951542285388257243 -77 7992331;-1247117128005137732749 -75 799\
    2329;-1590219172933318648947 -77 7992326;-1292182168110311317911 -77 7992324;-2353343097687319\
    95019 -73 7992322;2472890708363068757445096099369 -102 7991595;-63437981730134595337395036439 \
    -99 7991594;390176168146379351975556307009 -102 7991593;-658188988703924385018285266279 -102 7\
    991497;-21660562479304967210686014983 -100 7991494;49882471703982393506478510069 -101 7991372;\
    -1695735575150542354534331013249 -103 7991371;-1176306795571873064985716835721 -102 7991369;-2\
    183567590142378520584174211773 -103 7991366;-334814994558610973276941485947 -102 7991364;-1650\
    05948317451241867650868455 -102 7991363;-393511701731320150636463517133 -103 7991362;-40900681\
    34178929312773 -77 7927148;-250276890239275826505 -77 7927147;7949008378995054099091 -77 79270\
    83;-8783777643871032140071 -77 7926923;498872615005360480727 -77 7926922;-77887152277833170363\
    7 -77 7926921;-4636697824739930381585 -77 7926917;-3641978167397917533903 -77 7926916;-6780686\
    695999336667447 -77 7926860;2292339654289167959219 -77 7926859;-1121632163752932599915 -77 792\
    6857;-824267382719724972827 -75 7926852;5030795481016083137293 -77 7926851;2209420955655136316\
    83 -73 7926850;-1831474394556704552471 -77 7926795;-1875913655275197365895 -76 7926788"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 2051).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.rows).drop
        3).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 3 512
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 2051).take 512) [
      ] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice015
end
end

/- ENReplay.Coefficients.Block313UpperMerge06Part0000Slice016 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "964144646377765956665 -75 7926786;4071523\
    2196905356618579 -77 7926059;-2902502481747416553531 -77 7926058;510940845215785212273 -75 792\
    6057;13229316892582959928709 -75 7925836;-9017585978741171144991 -77 7925835;-1784528584245139\
    105451 -76 7925833;-312223390803630100331 -75 7925828;-1353109403385906550593 -75 7925827;-148\
    4381905884821474393 -75 7925826;-1844895482882937582909 -76 7337324;-1439402072849475261999 -7\
    6 7337323;-1234543327649329759867 -77 7337259;-1676713500538343565391 -75 7337196;170372596351\
    0211614205 -76 7337195;534420663669775626723 -73 7337163;-6369856671779784049075 -76 7337131;4\
    000944540617538676979 -77 7337129;-2734657147966481497659 -76 7337127;-1124236513923573479 -6\
    8 7337126;-1844665598862374456803 -77 7337125;-1160335107458325912457 -75 7337099;839965533175\
    860816219 -77 7337097;-369381919854618294503 -75 7337095;247561439202909093965 -76 7337094;-14\
    19357711215756754343 -76 7337093;-2312279089393207770151 -76 7337092;2950136121197766272197 -7\
    5 7337036;171209692579157416291 -77 7337035;326462349443359676425 -77 7337033;6247962567320169\
    36339 -75 7337032;2103697923919517152403 -77 7337031;1763755174024614683507 -77 7337030;983535\
    8624268335162731 -77 7337029;197797936913150768339 -74 7337028;-4875233797740725131197 -77 733\
    7027;-1888434031023094582275 -77 7337026;4110049642666648908343 -77 7336971;-18176701537500246\
    16663 -77 7336965;-372931489869614716847 -76 7336964;36418534686106230065 -77 7336962;41406052\
    96806058208897 -77 7336300;5729884905050359746187 -77 7336299;-29609395229154689185669 -77 733\
    6235;2187218110830682468509 -77 7336172;1972585250018647332343 -76 7336171;-145925920883961199\
    26493 -77 7336139;-8482358157018261076463 -75 7336107;3427981998984670461651 -76 7336105;-1461\
    1782077732801614991 -77 7336103;-266986930767903521 -70 7336102;-585090780389538516275 -74 733\
    6101;-8318415578685476602327 -77 7336075;-4014668226987317913817 -77 7336073;16013811567537330\
    47731 -77 7336071;828785478166807816037 -75 7336070;4485713953374368138891 -77 7336069;-531483\
    2795699801071995 -76 7336068;-4929893176906917913555 -77 7336012;9648246610252244785415 -77 73\
    36011;19704099795365833045343 -77 7336009;2109820719723427948233 -77 7336008;99476900377272037\
    7341 -75 7336007;718019599860054821415 -75 7336006;2408088577441160167239 -76 7336005;81616444\
    37315627366227 -77 7336004;409684485652337947035 -76 7336003;76325877668662652051 -76 7336002;\
    -2755358545855 -47 7331212;-12533064904465 -51 7331180;-2299854265565 -51 7331116;661064122898\
    9 -51 7331115;50588466112285 -51 7331084;4871909322989 -49 7331083;-20039412145135 -51 7331020;\
    680700383825 -46 7331019;-39024982562021 -50 7330988;-3836976061015 -49 7330987;434350016708\
    9 -51 7330985;7625690358959 -51 7330984;-21129720120157 -50 7330982;-13611256260735 -50 733098\
    1;-14077830933221 -49 7330956;-12061725938711 -51 7330955;-3246670683777 -50 7330953;794398887\
    651 -49 7330952;-54421115523743 -51 7330950;-12193947222315 -50 7330949;-10641663817409 -51 73\
    30948;-2740141757441 -48 7330892;1886480129513 -48 7330889;-150521451015 -49 7330888;-34997692\
    67583 -49 7330886;-2525658898325 -51 7330885;-5232205693281 -51 7330884;8863120373205 -49 7330\
    860;-4350454695077 -49 7330859;475939279065 -46 7330857;16154413577051 -51 7330856;-1737126470\
    0839 -51 7330854;31041480969173 -51 7330853;34060299167883 -51 7330852;7154554817121 -51 73308\
    50;-1491368563887 -49 7330849;-6330174100943 -51 7330828;-2702076331847 -51 7330827;-759876172\
    3315 -50 7330821;-4255981115081 -49 7330820;12302383067713 -51 7330818;-21469635036395 -51 733\
    0817;-22524488520863 -51 7330188;-1991352121901 -48 7330156;-118156850789745 -51 7330092;40714\
    58126231 -49 7330091;-90444177588801 -51 7330060;-16011158801373 -51 7330059;-14306372162193 -\
    50 7329996;32841211248449 -51 7329995;-70118062256663 -50 7329964;-3567908050085 -50 7329963;-\
    63926216675417 -51 7329961;18675745398519 -51 7329960;-4479551297687 -50 7329958;-175328084023\
    47 -50 7329957;-16989951071329 -50 7329932;10950500349869 -50 7329931;-75878909197297 -51 7329\
    929;-17901048154371 -51 7329928;-27634445176277 -50 7329926;-170140250867417 -51 7329925;-2238\
    1180843999 -51 7329924;-33267406293299 -51 7329868;22265848647399 -50 7329865;16381792979687 -\
    50 7329864;-11274600622275 -51 7329862;7084431153911 -51 7329861;10344947785139 -50 7329860;-3\
    8563620155701 -51 7329836;26253452250783 -51 7329835;-21985939982743 -50 7329833;-194999217887\
    93 -50 7329832;-2478487121621 -48 7329830;-64932983733973 -51 7329829;-103490067798879 -51 732\
    9828;-2144503076735 -50 7329826;-6510693467729 -50 7329825;-18128270416715 -50 7329132;2052182\
    146445 -47 7329131;2227984421233 -51 7329068;3523144105073 -51 7329067;-19947734518335 -50 732\
    9004;4436061808361 -49 7329003;-36182904295 -49 7328972;-34685564213587 -50 7328971;9399721063\
    983 -51 7328940;25881232586337 -51 7328939;1066522205575 -50 7328937;-7083202538685 -51 732893\
    5;25455026822637 -51 7328934;-12286716507923 -50 7328933;-14369843270287 -51 7328908;259166890\
    79345 -50 7328907;308385193771 -49 7328905;31210483032693 -51 7328903;58079883833043 -51 73289\
    02;-36017721815163 -51 7328901;-43467802054729 -51 7328900;1594202247025 -50 7328844;-33318624\
    501863 -51 7328843;25330209934127 -51 7328841;-10951315521741 -51 7328839;77780124445239 -51 7\
    328838;-35701384672279 -51 7328837;-1114385429875 -47 7328836;22257531049677 -51 7328834;-2086\
    9139500697 -51 7328780;5439551120543 -51 7328779;1401457427309 -48 7328773;6823032902013 -51 7\
    328772;14298078719985 -51 7328770;-79049635540377 -51 7328108;30364343704557 -51 7328107;18906\
    320188889 -50 7328044;5454706447467 -47 7328043;-25259083113059 -49 7327980;1243818881819 -49 \
    7327979;12735519915769 -51 7327948;106736873204285 -51 7327947;-1308762001437 -46 7327916;3759\
    1338610005 -49 7327915;-40560142228643 -51 7327913;27629800905305 -51 7327911;-13720153260233 \
    -49 7327910;-20859584460157 -50 7327909;-30527126339653 -51 7327884;65846820073647 -51 7327883;\
    -25665428752725 -50 7327881;33483737411559 -50 7327879;-57071788786645 -51 7327878;4234720225\
    0085 -51 7327877;-55189256981583 -51 7327876;-65199295355823 -51 7327820;358196044885 -49 7327\
    819;-30548951440655 -50 7327817;5122327334489 -48 7327815;-5742650380601 -47 7327814;-61153800\
    799971 -51 7327813;-3559435661237 -49 7327812;3779630671551 -47 7327810;510531321965616184518\
    7 -76 7327084;339496185857386629357 -76 7327083;585100946994942802317 -75 7327019;-37620210279\
    96469681037 -77 7326956;-6856547397605395098649 -77 7326955;1178264142643 -51 7326953;-9089499\
    754055 -50 7326952;580558866299 -50 7326951;1249454951768052586101 -76 7326923;3816372967761 -\
    50 7326921;-12812360032631 -51 7326919;13628423227791731360917 -77 7326891;-243108796467360277\
    25 -71 7326889;-1200991479095569013359 -73 7326887;-1027097692166809212145 -76 7326886;7960206\
    345795913267851 -77 7326885;10304780104571743156933 -76 7326859;-3032451806849683844013 -77 73\
    26857;-6232853637500039835231 -77 7326855;112293174149715968043 -76 7326854;-72129720353744434\
    97453 -77 7326853;3181977725436072106847 -77 7326852;2792426681410278339831 -75 7326763;789313\
    208870719398597 -75 7326761;-7106136708611146982825 -76 7326759;3754779582136918412131 -77 732\
    6758;1468433130478488087509 -77 7326757;1734930109044447803457 -76 7326756;-366148327903806632\
    1205 -77 7326753;267714922165822465917 -76 7326731;4915047022223 -51 7326729;-27511671129577 -\
    51 7326727;5487423508935 -51 7326726;-2422022369450442250561 -77 7326725;68651897240462681411 \
    -73 7326724;-558667250077295910441 -74 7326721;-3156665915883 -50 7326720;-2406533006644211379\
    761 -76 7326060;10655789698122789599183 -77 7326059;1155644284296058788497 -73 7325995;2109613\
    2225135 -50 7325993;2319557508391005150751 -77 7325932;824966277241442240085 -77 7325931;-1018\
    1368661729 -51 7325929;-31127852333505 -51 7325928;-29714954046177 -51 7325927;-28847177449517\
    2568437 -77 7325899;27572545984267 -51 7325897;8933985467045 -49 7325895;461631484102593239021\
    1 -75 7325867;1933057641392789356019 -77 7325865;-5352312833486453624581 -76 7325863;-53418909\
    70260241324377 -76 7325862;948832979159258905633 -76 7325861;12615813347968383707169 -77 73258\
    35;-4226277789579499339589 -77 7325833;4988498196085735038679 -76 7325831;20737602777857643880\
    5 -72 7325830;4386936946993568991069 -76 7325829;-1108626878022045357619 -75 7325828;-10064467\
    043469297492607 -77 7325739;10943771143719148859749 -77 7325737;2388290536660128595399 -76 732\
    5735;-288353096355492320915 -74 7325734;988338088886161872709 -75 7325733;80387517451860874680\
    13 -77 7325732;-3873491398312412164169 -77 7325729;10599451516083 -51 7324971;21270756325865 -\
    51 7324908;1376509633157 -48 7324907;-15160519242753 -50 7324905;-45820409960569 -51 7324904;-\
    29451094573229 -51 7324903;-3050645819805 -50 7324873;-44312409887217 -51 7324871;-11122302758\
    697 -51 7324843;-402605022249 -48 7324841;-5584994658429 -48 7324839;-6547956716013 -51 732483\
    8;-23171136695529 -51 7324837;14314797354321 -50 7324811;-911211680995 -48 7324807;12503599901\
    47 -48 7324806;-2111613769761 -49 7324805;3808189753873 -50 7324683;956539479805 -51 7324681;-\
    58815038978125 -51 7324679;-874846604871 -51 7324678;-13253286498077 -49 7324677;293637708802\
    3 -50 7324676;-3825133103377 -49 7324672;27248482451299 -51 7323947;-8977481292825 -51 7323945;\
    34456535007133 -51 7323884;11819186122871 -51 7323883;-18946293692935 -51 7323881;-8142045149\
    355 -49 7323880;4921331018733 -49 7323879;21350396113843 -51 7323849;713562634549 -46 7323847;\
    -7816080245009 -50 7323819;-54166874700107 -51 7323817;-9548360460157 -49 7323815;-47461351290\
    815 -51 7323814;-7716905482769 -51 7323787;-2199378638757 -51 7323785;10995577335449 -50 73237\
    83;8162104206861 -51 7323782;-21978219011157 -50 7323781;2443164379553 -47 7323780;70463756285\
    725 -52 7272812;-1409711537549 -49 7272747;146319271941621 -52 7272745;-7491487357121 -50 7272\
    684;8404692937105 -51 7272681;151573986266159 -52 7272680;4730392172441 -50 7272619;6436737835\
    571 -49 7272617;18004741407927 -49 7272615;154019907903097 -52 7272613;413391163697 -49 727258\
    7;1080142887419 -51 7272585;2133444668221 -50 7272583;2509437537165 -51 7272581;5585216707281\
    5 -52 7272580;3429345276529 -51 7272524;1310414683233 -50 7272521;4905593638647 -48 7272520;34\
    832661483109 -51 7272517;7287752190347 -49 7272516;62553199047527 -52 7272515;2963859942627 -4\
    7 7272491;21409753591053 -51 7272489;1081528522247 -47 7272487;19759085470771 -51 7272485;2192\
    6388641983 -51 7272484;14242479211349 -50 7272482;105231743099093 -52 7272481;5318602097369861\
    645637 -77 7271788;5958101824087004549985 -77 7271787;13779206974979045948535 -77 7271723;4953\
    428585079984877173 -77 7271660;152275702355214655007 -76 7271659;-3031794900509668634577 -75 7\
    271595;-1250936804216005593817 -77 7271593;-1255864433832276053005 -76 7271591;-31317408849310\
    30147157 -77 7271589;3122691365558078396363 -77 7271563;-2877031389777385624759 -77 7271561;25\
    6697037936023155 -73 7271559;2925906902720222608669 -77 7271557;-403631847610892854683 -74 727\
    1556;1640722378861077144447 -77 7271500;640265876711032763345 -77 7271499;-1751509899294856697\
    517 -77 7271497;1730705146394766995875 -76 7271496;-292000819466266798063 -77 7271495;63993537\
    4922384164599 -75 7271493;963897483117324752071 -77 7271492;-109935432228367811073 -72 7271491;\
    -3563770862054437445983 -77 7271490;-1131605380105785387115 -77 7271435;51570730632117593239\
    9 -76 7271429;-2982620302341881555249 -77 7271428;5519207657644842814947 -77 7271426;384436147\
    8071653458361 -77 7270764;-1287654984892633090801 -77 7270763;74526578945461093059123 -77 7270\
    699;50010039436546375286429 -77 7270636;4471255163323059389107 -77 7270635;-918042369279891099\
    0525 -76 7270633;-3153017818215391229153 -76 7270632;-11841082827043072043615 -77 7270631;1040\
    8321215814394853181 -75 7270571;16390190616426390398093 -76 7270569;-281466870114022215341 -7\
    2 7270567;841074796582101521999 -76 7270565;8281618128676034697493 -76 7270539;-17734151956679\
    029350399 -77 7270537;-38012528812715368758495 -77 7270535;10206976762883902265193 -76 7270533;\
    -17087510840732536160355 -77 7270532;9646695488016850550545 -76 7270476;10281319042157210434\
    1 -76 7270475;1491563540746616441135 -77 7270473;8258874949261372374513 -76 7270472;1280752330\
    302886267733 -77 7270471;7142377377370401498017 -76 7270469;-8525588465901906531867 -76 727046\
    8;4731987010923405358893 -76 7270467;-6972459950894341559095 -76 7270466;1931082678007 -45 726\
    5676;6724878064585 -50 7265644;-4660413987235 -50 7265580;574960377405 -48 7265579;-1101391273\
    3461 -51 7265548;-23087437039495 -50 7265547;-10151005675977 -47 7265452;-31333449208207 -51 7\
    265451;-12632505146471 -50 7265449;30003373265145 -50 7265448;-915104878441 -47 7265445;-20957\
    459291667 -48 7265420;-2138087066617 -49 7265419;12352480142453 -51 7265417;8363919885451 -51 \
    7265416;-106461671470185 -51 7265413;-16731288646855 -51 7265412;-4789850462701 -48 7265356;89\
    26055348271 -50 7265353;561012712463 -46 7265352;3519874060265 -51 7265349;-10920695893777 -5\
    1 7265348;-6843136971607 -50 7265324;-2327934313645 -51 7265323;-95741601853 -45 7265321;23292\
    1351883 -51 7265320;-10518817806101 -48 7265317;-19009670841637 -50 7265316;11928804808467 -5\
    0 7265314;2093600445189 -51 7265313;-43807625145607 -50 7265292;-5585192062875 -50 7265291;-19\
    549165781263 -51 7265285;-2424174387505 -47 7265284;-12552396921 -47 7265282;-31525455599093 -\
    51 7265281;116161282121299 -51 7264652;89561937296965 -51 7264620;-96913847793247 -49 7264556;\
    -125742065269591 -50 7264555;-4356912291 -42 7264553;-48086128805093 -48 7264524;-619524593650\
    77 -51 7264523;-64069878237535 -50 7264521;21456439975923 -51 7264492;3340424793447 -48 726448\
    9;231170022892107 -51 7264488;-14870937494451 -48 7264428;87836708500133 -51 7264427;106401035\
    348023 -51 7264425;198351176230329 -51 7264424;26584570639283 -51 7264423;10585897258657 -49 7\
    264421;-46309702590871 -50 7264396;-82701291723335 -51 7264395;2245984910141 -50 7264393;85733\
    772165183 -51 7264392;8961383802045 -51 7264391;27660954423973 -51 7264389;115363916158231 -5\
    1 7264388;67518468491489 -51 7264332;36815037801251 -51 7264329;330639924908029 -51 7264328;28\
    624147435227 -50 7264325;1454158110233 -46 7264324;28090101587171 -49 7264300;-38872951045485 \
    -51 7264299;-1647164967589 -44 7264297;18287071411463 -49 7264296;-55334831442893 -51 7264295;\
    127643932423939 -51 7264293;56665715503219 -50 7264292;4480513731417 -47 7264290;2158432586798\
    7 -49 7264289;-22227154584381 -50 7263596;-89496838103511 -51 7263595;-22249864706545 -51 7263\
    532;-62127880090317 -51 7263531;-6415710453673 -50 7263468;-20993158137589 -51 7263467;2385063\
    9080445 -51 7263404;89396903145009 -51 7263403;7772990016587 -51 7263401;7994518389023 -51 726\
    3399;-5074682584671 -48 7263397;-15894646013423 -51 7263372;21813424336645 -49 7263371;6789458\
    9180631 -51 7263369;39025243615133 -51 7263367;-10866592176217 -51 7263365;-19851012041907 -5\
    1 7263364;-4012082248409 -49 7263308;61968281616069 -50 7263307;46667337001309 -50 7263305;531\
    4973039585 -48 7263303;-7918077350255 -50 7263301;-18803521235267 -51 7263300;8497693325507 -5\
    0 7263298;-311131421799 -47 7263244;-1184152436177 -50 7263243;4396405927735 -49 7263237;-1314\
    807074929 -48 7263236;22517238706001 -51 7263234;111544663614979 -51 7262572;123799394558935 -\
    51 7262571;132274504758127 -50 7262508;-54113924678833 -51 7262507;1688992164167 -46 7262475;9\
    2885859531481 -51 7262473;-239888500754339 -51 7262444;-81220295626241 -51 7262443;93697964185\
    593 -50 7262441"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 2563).take 470) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.rows).drop
        3).take 470 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 3 470
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6462).take 97) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows).drop
        318).take 97 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 318 97
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 567
    (certificateNumeral% "290833152196925421321121158795111780919498110445133061041647265896030\
    5740070217433998817466726839491560485184357223197126939949555110313740320018079842774402\
    6138141773318018509686738940984078031620236192719895192986326811163706522930042497093643\
    622366581296750496526889761870238560817061806657967322141032448")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 2563).take 470)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6462).take 97)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13201270500487 -51 7262440;19001422450604\
    7 -51 7262439;93305200792901 -51 7262380;13767477476579 -51 7262379;97414601042397 -49 7262377;\
    -17580713591383 -50 7262376;55302344282559 -48 7262375;4577760258621 -46 7262373;-25603584650\
    801 -50 7262348;87350182446787 -50 7262347;375560239585975 -51 7262345;60312337307697 -50 7262\
    344;109443104504767 -49 7262343;14027143382023 -47 7262341;9588344916065 -47 7262340;255638216\
    34383 -50 7262284;254651846311185 -50 7262283;981304431802307 -51 7262281;165674270325119 -51 \
    7262280;697252516843343 -51 7262279;296688473074313 -50 7262277;32747877104261 -47 7262276;154\
    870062576663 -49 7262274;313966562183904818370969156591 -103 7261548;-364254051435398611108996\
    463443 -103 7261547;1773658806271265651417 -76 7261483;-258082791750483697892733579329 -103 72\
    61420;290853631758363115029356336161 -103 7261419;1915426989498437198103 -76 7261417;884356836\
    710620749957 -77 7261416;290015702770972163107 -77 7261415;757228591675613608478641548867 -10\
    3 7261355;-749257317924236925059 -77 7261353;-483937186508472186193907135279 -103 7261351;-164\
    835561915497110900613946919 -102 7261349;511996618508883401830568684253 -102 7261323;-33930240\
    5211830582493 -73 7261321;-137040619857374693282049915045 -103 7261319;37156966795879647809853\
    981351 -98 7261317;-1208970311516016510305 -77 7261316;1935044386448234242533149289897 -103 72\
    61227;-2386783249144245552523 -77 7261225;-551182459383970773723993746787 -103 7261223;4862622\
    47447206909637964992803 -103 7261221;-882488696708432537601622708633 -103 7261220;-55508710941\
    452927886517742841 -103 7261217;-6123854910252300652231337225 -100 7261195;-231789927527948789\
    4789 -77 7261193;1873033532537323308497 -75 7261191;204355275784729641370801823053 -102 726118\
    9;527762762460283063455359295043 -103 7261188;-47453580021103223524674175445 -103 7261185;1475\
    007429580390787431 -76 7261184;2596323950554035396194389723357 -103 7260524;-24301692312666527\
    882562299119 -103 7260523;1521945270243334386985455616703 -102 7260459;1318703867199349014988\
    5 -77 7260457;3818090922385715251495880951797 -102 7260396;41080756241266289720081700467 -98 7\
    260395;-2028670785373783943141 -77 7260393;74341882820023109661709 -77 7260392;327343380712613\
    925383 -76 7260391;-4021640518787756323304182998035 -103 7260331;21004970225565808705577778276\
    91 -103 7260329;900229536917387711777723031571 -103 7260327;22554844649520527186985 -77 726032\
    5;676797363293513906933359940501 -101 7260299;-219460295752535952401946075585 -102 7260297;510\
    835072995748635401577657447 -103 7260295;149660935957976656780928810175 -103 7260293;169223063\
    817313509141559466663 -101 7260292;2812403745373487774820984722951 -103 7260203;19386420234838\
    93195003990354169 -103 7260201;1243390514395607843416673062477 -101 7260199;-40896317625381583\
    4104337836067 -102 7260197;1265558876204952634691692254857 -102 7260196;2515811744404889770057\
    39448825 -100 7260193;2948009282609 -51 7259435;25574245994783 -51 7259372;81211739886785 -50 \
    7259371;-10523764692073 -50 7259369;-35744688267465 -50 7259368;-229569449703 -46 7259367;4012\
    2742470453 -49 7259307;-10472007315503 -51 7259305;115549881096673 -51 7259303;21912511148785 \
    -51 7259301;37223337585221 -51 7259275;28331193528535 -50 7259271;5628483773283 -49 7259269;63\
    56196741481 -48 7259147;-1232522027107 -50 7259145;42020445919803 -50 7259143;19234741105651 -\
    51 7259141;9572984612715 -49 7259140;11142039504621 -51 7259136;44777743976521 -49 7258411;131\
    582594897627 -51 7258409;111798655847477 -50 7258348;-5319087179561 -47 7258347;35095481915358\
    1 -51 7258345;3904518895547 -46 7258344;24446284562819 -49 7258343;3569388405413 -47 7258283;-\
    29049969204455 -51 7258281;-46483729177355 -51 7258279;-163872245505081 -51 7258251;-316290694\
    8371 -49 7258249;-75300908094211 -50 7258247;-7632555499391 -51 7258245;-49970522754863 -51 72\
    58244;22018121490879 -50 7257452;-11962259891 -49 7257387;79714753557811 -52 7257385;115894372\
    77459 -51 7257324;29436187165541 -51 7257321;17030354698789 -51 7257320;-12466235041383 -51 72\
    57259;-8625402978787 -51 7257257;-2552457909963 -50 7257255;60689776595077 -52 7257253;-168537\
    10717583 -51 7257164;1017611482301 -49 7257161;93782373821 -45 7257160;6696982090855 -51 72571\
    57;23103709247229 -52 7257155;-21876591590873 -51 7257131;-2988523623431 -50 7257129;-88946138\
    99571 -50 7257127;-5721958343011 -51 7257125;-1682270199663 -49 7257122;18998410399633 -51 725\
    7121;-9954879204301 -51 7257099;19449381570973 -51 7257097;-4066204380743 -50 7257095;39448851\
    87079 -50 7257093;-7609299739187 -51 7257090;7455023968107 -51 7257089;46099286786231 -52 7257\
    088;-34800202395714209977 -71 7254380;-9444480361792029606229 -77 7254379;-8056625230720850251\
    17 -76 7254187;-10432275368562625058935 -77 7254185;2531505872209862005941 -76 7254181;-342440\
    4147971974922171 -77 7254092;2822837263988856962489 -77 7254091;35333414980679388917225 -77 72\
    54089;11212762353287304842275 -77 7254088;-7008455529025357228259 -77 7254087;-437850546954167\
    1653945 -76 7254085;3567814733830179069043 -77 7254083;-2513554774906228208583 -76 7254082;114\
    04819214656199425789 -77 7075212;-6378611957441329632785 -77 7075180;-1439402072849475261999 -\
    76 7075179;-122838788603218054383 -75 7075116;-6277437874294738905159 -77 7075115;-16767135005\
    38343565391 -75 7075052;1703725963510211614205 -76 7075051;2818151807814119876737 -76 7075020;\
    -731131289519652846337 -76 7075019;-5664534470497229803941 -76 7074988;-584939208469011370536\
    5 -75 7074987;764613985316850646335 -74 7074985;-2734657147966481497659 -76 7074983;-570218909\
    031487945809 -73 7074982;-7490713390457484430679 -77 7074981;-15703178732263468683787 -77 7074\
    956;-12148297311528724776333 -77 7074955;-2483996471313860895059 -77 7074953;-3693819198546182\
    94503 -75 7074951;10966114279767934940831 -77 7074950;-435641715062563367849 -72 7074949;-7347\
    80401789586871699 -73 7074948;-71703554388106398143 -74 7074924;-11466948763687565877487 -77 7\
    074923;2643071789346208558447 -76 7074921;624796256732016936339 -75 7074919;425579541822967301\
    2507 -77 7074918;17633619313941077757625 -77 7074917;6476716987122836546515 -76 7074916;-17042\
    395541133402215 -74 7074915;300970373144051750807 -72 7074892;171209692579157416291 -77 707489\
    1;3003277560236552849181 -77 7074889;2103697923919517152403 -77 7074887;-221034553018983662076\
    7 -75 7074886;802347989293753533271 -77 7074885;11756499167558497557327 -77 7074884;3017324650\
    415791667327 -77 7074883;-1888434031023094582275 -77 7074882;3044796640690317147281 -77 707482\
    8;-11206444451272898555007 -77 7074827;-8146615826064679695127 -77 7074821;8507361041640916801\
    19 -76 7074820;2116388406275461506665 -77 7074819;1849193351228994885745 -77 7074818;-50338994\
    114764352404757 -77 7074092;-1432796547952566412567 -77 7074089;-25842233110249571658899 -76 7\
    074028;1972585250018647332343 -76 7074027;441451918789438005787 -73 7074025;572988490505035974\
    6187 -77 7074023;-10231981627822276701437 -75 7073993;-124555944026810526569185 -77 7073991;26\
    825609146451906833829 -77 7073961;-6265006943613936122169 -75 7073959;-2724481639675228978841 \
    -76 7073958;-30630343712813070806209 -77 7073957;-8100048634319929370631 -76 7073900;-35343223\
    814602923268635 -77 7073899;-1153305363226303663571 -74 7073897;-4336972677679215212769 -75 70\
    73895;49738949056639618600377 -77 7073894;70670154565585043926333 -77 7073893;1462049106882810\
    158451 -77 7073892;-4252198757147991039879 -76 7073891;-6224125588929142224319 -77 7073865;136\
    27322625343126294779 -77 7073863;25746281398153326234911 -77 7073862;-2560527497709628831937 -\
    76 7073861;1023886634900431919909 -76 7073859;76325877668662652051 -76 7073858;6610641228989 -\
    51 7073068;17187783026391 -51 7073004;50588466112285 -51 7073003;-12533064904465 -51 7073001;-\
    2755358545855 -47 7072999;680700383825 -46 7072969;-20039412145135 -51 7072967;-1100440407697\
    1 -51 7072937;-70424274765083 -51 7072935;-21129720120157 -50 7072934;-13611256260735 -50 7072\
    933;-3246670683777 -50 7072876;-4685884627231 -49 7072875;3030115097393 -51 7072873;-355708809\
    6059 -47 7072871;-68420192594075 -51 7072870;-26913553342955 -51 7072869;-5232205693281 -51 70\
    72868;-10641663817409 -51 7072867;12527980598233 -51 7072780;2456059869027 -49 7072779;-435045\
    4695077 -49 7072777;8863120373205 -49 7072775;-17371264700839 -51 7072774;15843957522543 -51 7\
    072773;-9869369643203 -51 7072772;11590670558899 -49 7072771;-21469635036395 -51 7072769;-1491\
    368563887 -49 7072768;-30729701844619 -49 7071116;-14831562520047 -50 7071084;13244923674133 -\
    51 7071020;136586032637 -49 7071019;-118156850789745 -51 7070956;-90444177588801 -51 7070955;-\
    1991352121901 -48 7070953;-22524488520863 -51 7070951;37517388307549 -51 7070924;1833760615659\
    9 -51 7070923;32841211248449 -51 7070921;-14306372162193 -50 7070919;79281733582575 -51 707089\
    2;-1295881225703 -49 7070891;-3329278919669 -51 7070889;-70118062256663 -50 7070887;-376101282\
    74693 -51 7070886;-43210212539081 -51 7070885;136348963479467 -51 7070860;28101190997469 -51 7\
    070859;-5815627951227 -51 7070857;-33267406293299 -51 7070855;-53036754242645 -51 7070854;-108\
    064283570903 -51 7070853;-22424465171541 -50 7070852;-175701495049 -48 7070828;81707856700031 \
    -51 7070827;-1565177531723 -51 7070825;-16989951071329 -50 7070823;-86319515151775 -50 7070822;\
    -101286822858017 -49 7070821;-112323857782975 -51 7070820;-99941180449979 -51 7070819;2688919\
    9937517 -51 7070732;-1572997289015 -49 7070731;26253452250783 -51 7070729;-38563620155701 -51 \
    7070727;-2478487121621 -48 7070726;-125217906528593 -51 7070725;-24042697888407 -50 7070724;-2\
    33148278955885 -51 7070723;-6510693467729 -50 7070720;217902289668727 -51 7069996;-47254219838\
    423 -51 7069993;177823451401975 -50 7069932;-2023163402915 -50 7069929;409391084179711 -51 706\
    9897;338519641594301 -51 7069895;-65963417961793 -50 7069865;-2762170501531 -48 7069863;-20771\
    6552696189 -50 7069862;-107112891545455 -51 7069861;-265231505549589 -51 7069804;5434755773898\
    9 -49 7069803;-199647930437435 -50 7069801;248827277241177 -51 7069799;-172652989196753 -48 70\
    69798;-357258969863 -41 7069797;-139429854223215 -49 7069796;-245842481037145 -50 7069795;9296\
    480235499 -49 7060780;107640070251865 -51 7060777;21458104050275 -51 7060716;19477894553069 -5\
    1 7060713;109825390431 -47 7060681;13969363023745 -50 7060679;-26330036026599 -51 7060652;-278\
    02856069357 -50 7060649;-5902801321403 -49 7060647;22130025800253 -51 7060646;50241186887905 -\
    51 7060645;-3358115069527 -50 7060588;-59883309223423 -51 7060585;2171498216679 -50 7060583;-3\
    2767510336497 -51 7060582;-8216023530625 -49 7060581;14063257453865 -50 7060579;-465809311333\
    5 -50 7060556;-40320848496007 -51 7060553;8302979499449 -51 7060550;4966366271033 -50 7060549;\
    -33102262940551 -51 7060547;-1517371859371 -49 7060521;8317575856769 -51 7060519;-376129892300\
    3 -50 7060517;-43914804709 -46 7060515;9538069176967 -51 7060514;10568616633215 -51 7060492;-4\
    177783517273 -50 7060489;4553684803961 -50 7060487;-1220722160847 -49 7060486;2299197631371 -4\
    8 7060485;17745116845925 -51 7060483;-6640288497647 -51 7060482;-1945618577829 -49 7060481;602\
    6033213411 -51 7060480;2227984421233 -51 7059756;-19947734518335 -50 7059755;3523144105073 -5\
    1 7059692;4436061808361 -49 7059691;-18128270416715 -50 7059689;2052182146445 -47 7059687;-361\
    82904295 -49 7059657;-34685564213587 -50 7059655;1066522205575 -50 7059628;-7083202538685 -51 \
    7059627;9399721063983 -51 7059625;25881232586337 -51 7059623;25455026822637 -51 7059622;-12286\
    716507923 -50 7059621;308385193771 -49 7059564;31210483032693 -51 7059563;-14369843270287 -51 \
    7059561;25916689079345 -50 7059559;58079883833043 -51 7059558;-36017721815163 -51 7059557;-434\
    67802054729 -51 7059555;25330209934127 -51 7059532;-10951315521741 -51 7059531;1594202247025 -\
    50 7059529;-33318624501863 -51 7059527;77780124445239 -51 7059526;-35701384672279 -51 7059525;\
    -1114385429875 -47 7059523;22257531049677 -51 7059522;-20869139500697 -51 7059497;543955112054\
    3 -51 7059495;1401457427309 -48 7059493;6823032902013 -51 7059491;14298078719985 -51 7059490;1\
    26275690890189 -51 7058796;431145130964449 -51 7058732;-6086078892479 -49 7058731;925696934367\
    9 -48 7058729;99083518866293 -50 7058668;-4527254231357 -51 7058665;-13792044331031 -49 705863\
    6;-51850114459955 -51 7058635;-32572934983697 -51 7058633;47667513004319 -49 7058631;102321098\
    12615 -49 7058630;44828751454895 -50 7058604;68208811799811 -51 7058603;43618252450235 -51 705\
    8601;67724470622041 -50 7058599;10331807066119 -49 7058598;92498726733891 -51 7058597;37046156\
    85133 -51 7058540;-19204676374315 -51 7058539;134704063967139 -51 7058537;40530235051623 -51 7\
    058535;-22590188483085 -50 7058534;5695606774511 -49 7058533;-17440224554477 -49 7058531;72618\
    39078353 -48 7058508;-8961435788723 -50 7058505;9706842188915 -50 7058502;68984641031219 -51 7\
    058501;-58530878547941 -51 7058499;24114458966983 -49 7058444;130476342217629 -51 7058443;1442\
    8535933759 -51 7058441;45772168671699 -50 7058439;5124490558187 -49 7058438;220485935856841 -5\
    1 7058437;-9019729451295 -50 7058435;19055136894357 -50 7058434;27553639500523 -51 7058432;189\
    06320188889 -50 7057708;-25259083113059 -49 7057707;5454706447467 -47 7057644;1243818881819 -4\
    9 7057643;-79049635540377 -51 7057641;30364343704557 -51 7057639;12735519915769 -51 7057609;10\
    6736873204285 -51 7057607;-40560142228643 -51 7057580;27629800905305 -51 7057579;-130876200143\
    7 -46 7057577;37591338610005 -49 7057575;-13720153260233 -49 7057574;-20859584460157 -50 70575\
    73;-25665428752725 -50 7057516;33483737411559 -50 7057515;-30527126339653 -51 7057513;65846820\
    073647 -51 7057511;-57071788786645 -51 7057510;42347202250085 -51 7057509;-55189256981583 -51 \
    7057507;-30548951440655 -50 7057484;5122327334489 -48 7057483;-65199295355823 -51 7057481;3581\
    96044885 -49 7057479;-5742650380601 -47 7057478;-61153800799971 -51 7057477;-3559435661237 -4\
    9 7057475;3779630671551 -47 7057474;-876925945358831555119 -77 7056556;-415325706968987724704\
    7 -77 7056555;5307672961662347708415 -77 7056553;390237801352689649399 -75 7056549;-1540912041\
    985025930757 -74 7056492;-1658216453654277801715 -75 7056491;2356233806690512932985 -76 705648\
    9;3908837338850141438419 -77 7056487;1446638558411823714273 -77 7056485;329899043312274984966\
    3 -77 7056483;237438338797639693793 -77 7056425;-1014649710240904867681 -76 7056423;-110961506\
    359060916851 -76 7056421;-666368285795744429837 -77 7056419;-5200063323197041217665 -77 705639\
    5;-12803520623687404671255 -77 7056389;4531621247044396614149 -77 7056387;-6332813044036098911\
    55 -76 7056385;-1291874914976696260265 -75 7056384;-6288976616574086104075 -76 7009676;2311906\
    2040349168715265 -77 7009644;5958101824087004549985 -77 7009643;9404873556302140740169 -77 700\
    9580;11590328840261923850057 -77 7009579;2760465115941897498229 -77 7009516;152275702355214655\
    007 -76 7009515;-2978623943605 -50 7009513;2393494527913962673189 -77 7009452;-144175919817499\
    16311415 -77 7009451;1135470310545953367811 -76 7009449;-2915504955633300458509 -76 7009447;-1\
    273043381266399702845 -74 7009445;-810495392778098977903 -76 7009420;6622071142436040327611 -7\
    7 7009419;-187203457318106248485 -74 7009417;-50072445577058953613 -73 7009415;124609029135232\
    74487369 -77 7009413;-13630545408101219713565 -77 7009412;-7280480745525900596355 -77 7009388;\
    165234637890212647001 -76 7009387;826259265780753026147 -77 7009385;1952305866506087166371 -7\
    6 7009383;3357035697255886011199 -76 7009381;-2530523201003559709053 -76 7009380;-640354454145\
    2511806975 -77 7009379;280326580939764003071 -75 7009356;640265876711032763345 -77 7009355;-19\
    07673822427850199369 -76 7009353;-292000819466266798063 -77 7009351;-2270402729462109547291 -7\
    7 7009349;7042956335665527345527 -77 7009348;-1786877129419612460149 -74 7009347;-356377086205\
    4437445983 -77 7009346;438717070958646822939 -76 7009292;-1174544288440258486039 -76 7009291;-\
    7944254841251 -49 7009289;37374220736839 -51 7009287;-5155057081726015181 -66 7009285;-1997895\
    531036945947359 -75 7009284;272933477520477357283 -75 7009283;989741382765168005865 -76 700928\
    2;1890493902669 -48 7009280;118638035763235671679469 -77 7008556"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 3033).take 466) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.rows).drop
        473).take 466 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 473 466 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6559).take 156) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows).drop
        415).take 156 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.two 415 156 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 622
    (certificateNumeral% "108596825511296603658042848968279185782807065986497492145573116185605\
    3145775535477233023616926963075858008204084712429977294537164394410691755012804179374988\
    8266550324866379944312768737669834819481082698269240938550226216512217376895936204302548\
    8083306240143826661159585053187975661797918385345987199955019429")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 3033).take 466)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6559).take 156)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1587613863457120804107 -76 7008553;135206\
    861530997470215771 -77 7008492;37396387262616426108581 -77 7008491;88486505638916889440591 -7\
    7 7008489;798671024867329949105 -74 7008487;41571752021332144228503 -76 7008425;-6839160632021\
    3467429 -76 7008423;-784470891944423615651 -76 7008421;-12639834836753694583875 -77 7008364;-7\
    551466704398814732641 -76 7008363;95661754910435311086413 -77 7008361;39835722835837907323031 \
    -76 7008359;-719743749648603875781 -77 7008357;19882299924525866186129 -77 7008356;-5699100420\
    522028636971 -77 7008355;54209521533746657110287 -77 7008329;54837735426449921284777 -77 70083\
    27;-8233556907123201370661 -75 7008325;13860332876834781566397 -75 7008323;1197852889422143080\
    9821 -77 7008322;574960377405 -48 7007532;-13873925513365 -49 7007468;-11013912733461 -51 7007\
    467;6724878064585 -50 7007465;1931082678007 -45 7007463;-56598459501149 -51 7007401;-512046721\
    42671 -50 7007399;-915104878441 -47 7007397;12352480142453 -51 7007340;-29954883816157 -51 700\
    7339;4649881215037 -50 7007337;-18713408441815 -48 7007335;-804232792265 -44 7007333;-10920695\
    893777 -51 7007332;-16731288646855 -51 7007331;-8648923322171 -50 7007244;-87382328939331 -51 \
    7007243;-2327934313645 -51 7007241;-6843136971607 -50 7007239;-103699708230071 -51 7007237;-74\
    64590291573 -50 7007236;-19110090017005 -50 7007235;-31525455599093 -51 7007233;2093600445189 \
    -51 7007232;120866279597629 -51 7005580;-13274251065639 -46 7005548;-146592430144801 -51 70054\
    84;-194852447931987 -51 7005483;-105551449510723 -50 7005420;-48086128805093 -48 7005419;-9326\
    4357893773 -51 7005417;116161282121299 -51 7005415;125626149092529 -51 7005356;-30821382519860\
    9 -51 7005355;-5923645706145 -49 7005353;-16754989926493 -47 7005351;8396923903533 -50 7005349;\
    25570869759581 -51 7005324;-16351343385061 -50 7005323;-6012179457931 -50 7005321;-1845673446\
    56695 -50 7005319;42483732177437 -49 7005317;-4488685946427 -50 7005316;175764843507 -42 70052\
    92;-58418701289671 -48 7005291;-86897401122585 -51 7005289;-182553294279833 -51 7005287;-31638\
    158835389 -49 7005285;-37761846296523 -51 7005284;164670878899763 -51 7005283;18321782270037 -\
    48 7005196;-480051240072173 -51 7005195;-106439859126243 -50 7005193;-41074312497113 -50 70051\
    91;-102361149924069 -51 7005189;-167711962539593 -51 7005188;46341534781227 -50 7005187;-49723\
    167432095 -50 7005184;-75510242885587 -49 7004460;-35180088250335 -51 7004457;38620991168293 -\
    48 7004396;1528750518073 -50 7004393;-88755161894719 -51 7004329;-8037375795803 -48 7004327;33\
    768699605987 -51 7004325;65237877048089 -51 7004268;-11900216658681 -51 7004267;7240830635487\
    1 -51 7004265;-919091289365 -45 7004263;81205477354447 -50 7004261;53066544263267 -50 7004260;\
    12907664800837 -50 7004259;-39158830435237 -51 6995308;40340888949541 -51 6995244;128098385572\
    87 -51 6995243;-34572895392961 -49 6995241;1776184903923 -50 6995180;40587274398989 -51 699517\
    7;12756270238955 -51 6995116;-17471736271921 -51 6995115;43147336418467 -51 6995113;-298132648\
    05507 -51 6995111;-200676367151 -45 6995109;2671252061403 -51 6995052;-24294550739583 -51 6995\
    051;807604121683 -44 6995049;97137898502565 -51 6995047;-16956576942727 -49 6995045;7293353618\
    35 -47 6995043;32186747031789 -51 6995020;4750019950761 -48 6995017;-84802543671131 -51 699501\
    3;3375814537431 -48 6995011;-8266655193233 -51 6994988;19445863237979 -50 6994987;-49174058403\
    819 -51 6994985;16256550363849 -49 6994983;29319018462473 -51 6994981;-104516137619309 -51 699\
    4979;4882549878211 -51 6994978;-9597525012275 -51 6994977;-2279578817197 -51 6994956;335018903\
    7933 -49 6994955;3568735830177 -47 6994953;-1588688916353 -50 6994951;72341793369087 -51 69949\
    49;-1116280370365 -51 6994947;-13053063901167 -50 6994946;-8802972985909 -48 6994945;883208195\
    7645 -49 6994944;-22249864706545 -51 6994220;-6415710453673 -50 6994219;-62127880090317 -51 69\
    94156;-20993158137589 -51 6994155;-22227154584381 -50 6994153;-89496838103511 -51 6994151;7772\
    990016587 -51 6994092;7994518389023 -51 6994091;23850639080445 -51 6994089;89396903145009 -51 \
    6994087;-5074682584671 -48 6994085;67894589180631 -51 6994028;39025243615133 -51 6994027;-1589\
    4646013423 -51 6994025;21813424336645 -49 6994023;-10866592176217 -51 6994021;-19851012041907 \
    -51 6994019;46667337001309 -50 6993996;5314973039585 -48 6993995;-4012082248409 -49 6993993;61\
    968281616069 -50 6993991;-7918077350255 -50 6993989;-18803521235267 -51 6993987;8497693325507 \
    -50 6993986;-311131421799 -47 6993961;-1184152436177 -50 6993959;4396405927735 -49 6993957;-13\
    14807074929 -48 6993955;22517238706001 -51 6993954;10771828594143 -50 6993292;-55047284555419 \
    -50 6993260;436520982472775 -51 6993196;25311520553459 -51 6993195;-10281568496945 -51 6993193;\
    -65551243598477 -51 6993132;-14840508054677 -51 6993129;108449538515953 -51 6993068;-14021896\
    7985845 -51 6993067;37821740827747 -51 6993065;-583197131911 -47 6993063;-2926566719683 -45 69\
    93061;147689257002091 -51 6993004;45419598256731 -51 6993003;-3752067577245 -51 6993001;142901\
    387726029 -51 6992999;-23283842058033 -51 6992997;-28823083635721 -51 6992995;-19743945367663 \
    -51 6992972;-114796095773507 -51 6992969;-69836045490947 -50 6992965;59547290747779 -51 699296\
    3;64345600824999 -51 6992908;-17865409876207 -50 6992907;-137814474243931 -51 6992905;-1294925\
    6126985 -51 6992903;-41729706200597 -49 6992901;83024801355731 -51 6992899;-16559409018359 -5\
    1 6992898;-23784557122287 -49 6992896;28927860487749 -51 6992236;32224022059191 -47 6992235;12\
    7097057173707 -51 6992172;-288312842313281 -51 6992171;12270282727483 -49 6992169;-62407734481\
    69 -49 6992108;312275497287 -48 6992107;125006023683371 -51 6992105;9267291658451 -49 6992103;\
    125796216170515 -49 6992044;463111936653413 -51 6992043;69706432284463 -51 6992041;11925686932\
    4383 -50 6992039;53047823043589 -51 6992037;375560239585975 -51 6991980;34367444652795 -48 699\
    1979;-355258392758021 -51 6991977;86384891411075 -50 6991975;37109268256209 -47 6991973;958834\
    4916065 -47 6991971;693429112715301 -51 6991948;127916164263151 -49 6991947;-210929933282321 -\
    51 6991945;302688711811229 -51 6991943;660627315182379 -51 6991941;82051949437269 -49 6991939;\
    409239645840365 -51 6991938;18083106666793 -51 6991212;951176580580516106421 -77 6991148;-1598\
    5611934923477889853 -77 6991147;-10831597711575723912011 -76 6991145;8209048203869805126261 -7\
    7 6991084;-1724113398839065064467 -73 6991083;19260840901427964597433 -77 6991081;-36423664816\
    60610056061 -75 6991079;3366821976508867752975 -75 6991020;-9039369182219666322673 -77 6991019;\
    12757821157181806707193 -76 6991017;29339992214303993049 -68 6991015;5708103811328023428203 -\
    77 6991013;-2644365082634316013467 -77 6990956;-1366046652579584505327 -74 6990955;-3740307086\
    93462383643 -75 6990953;10375308136882297518793 -76 6990951;3413464800180220873255 -77 6990949;\
    1410393945317163102603 -76 6990947;234988840119 -51 6990892;133015439587915 -50 6990891;-3096\
    45256357526935519 -70 6990889;624337695662506410065 -72 6990887;-6302438901550011007195 -77 69\
    90885;1037146714751389056579 -73 6990883;-30545113175027 -51 6990881;2450461540200807595323 -7\
    5 6990860;-16279229341335109361689 -77 6990859;6786252462252341246049 -76 6990857;-26255597175\
    400383638927 -77 6990855;-4351569034393336618149 -76 6990853;-429146058400807402419 -74 699085\
    1;-2727885791675753700133 -76 6990849;-2764206903102877895701 -76 6990848;-43544427063509 -48 \
    6989164;-24965752054013 -50 6989163;48920914563477203231001 -77 6988972;-60338878179279549864\
    3 -75 6988971;1559932447215727515657 -76 6988969;-1243451931499580079375 -75 6988965;886383664\
    4251112643249 -76 6988908;29613378921619261889483 -77 6988907;-8550291560617465628751 -77 6988\
    905;3817966308741607103901 -74 6988903;19535894869020100126549 -77 6988901;-580049511952556581\
    165 -76 6988899;6816862963115961235451 -74 6988811;1746705287487084001411 -75 6988805;18399335\
    446194531968561 -77 6988803;-13023446778878963654113 -77 6988800;76309304700631 -51 6987052;13\
    491844571511 -50 6987049;20036852594019 -51 6986988;12356700549373 -49 6986985;14896167533597 \
    -51 6986921;33707009747469 -49 6986919;-97202289708327 -51 6986917;-24092627781469 -51 6986825;\
    -7672528007161 -50 6986821;9586098813503 -51 6986764;52931681463279 -51 6986763;-295314114527\
    65 -50 6986761;48293129082151 -51 6986759;-69591018827971 -51 6986757;5334054988199 -48 698675\
    4;2483146955921 -48 6986753;-40691772885689 -51 6986752;334415231818593 -51 6983849;-876708476\
    9983 -49 6983845;-30984893671903 -51 6983753;-73193580097905 -51 6983751;34622563258387 -51 69\
    83749;36462542592499 -51 6983746;1066025636893773654709 -75 6813036;4394744131324341633 -77 68\
    13035;113402304436414780245 -76 6812908;-150028573415711192423 -77 6812907;21992706091231 -52 \
    6812904;2991215539203294010809 -76 6812875;6634612835901 -51 6812871;568548964575 -47 6812870;\
    -3147581140315586313823 -77 6812811;-3179536493987982761529 -77 6812807;-32442371022338388055 \
    -77 6812806;7101022088737682739 -71 6812805;-478501059052725242943 -77 6812804;138005993866023\
    8814547 -76 6812748;3427340583770382100633 -77 6812747;1220882422963390236823 -77 6812744;3589\
    12926502172684989 -75 6812743;995972930796199247687 -75 6812742;-7092609901659528229 -72 68127\
    40;2219391666837908909997 -77 6812739;-64578408319328954537 -75 6812738;-56877006843181696354\
    5 -74 6812683;-1889695953611 -50 6812679;2405580980049 -50 6812678;-1217245045923890346165 -7\
    7 6812676;2491381954447211007247 -76 6812674;20519660330247 -51 6812672;-373776071683075266515\
    5 -77 6811884;-14491012010402711875 -74 6811883;-2637547975297615786989 -75 6811880;2508034444\
    582662165 -69 6811879;-1902886930036297017113 -76 6811847;-28278064797576154536323 -77 6811783;\
    -111957846967726810927 -73 6811782;277516517013131737403 -76 6811781;-6993720116036642366359 \
    -77 6811780;21780471210344831359927 -77 6811720;3813998367770699353155 -77 6811719;41482270536\
    94365890709 -77 6811718;2517377067904247363849 -77 6811716;1242591322844221164615 -76 6811715;\
    -645867238398438406663 -75 6811714;20103787064163 -51 6806796;1387541672369 -48 6806792;331011\
    93100405 -51 6806764;14283726914075 -51 6806760;-8587359595875 -50 6806728;12533554765955 -51 \
    6806727;-20477960220671 -49 6806664;-440871068207 -47 6806663;-8465975611213 -51 6806662;-1686\
    3739329725 -51 6806661;-5377635826429 -51 6806660;4044433185865 -50 6806600;206367120489 -51 6\
    806598;-10938884823025 -51 6806596;-486147326491 -45 6806540;4345505632027 -51 6806539;4366314\
    149573 -49 6806536;1371032978813 -50 6806535;-2964649221435 -51 6806534;-35191863824231 -51 68\
    06532;-13327784198407 -51 6806530;3612623527587 -49 6806529;-38626185545 -50 6806528;222877629\
    2057 -49 6804844;-9568505059141 -51 6804843;-1227973175499 -46 6804748;19499293659335 -51 6804\
    747;-128250434593037 -51 6804744;-909018875099 -50 6804716;2021879097123 -49 6804715;110134893\
    55187 -49 6804712;3964098819937 -49 6804684;-9069728012879 -48 6804683;-158344745376183 -51 68\
    04680;35712358967593 -50 6804679;7154417666171 -51 6804678;-114108491875081 -51 6804620;176321\
    45517521 -49 6804619;23260552336469 -51 6804616;26013481311509 -51 6804615;-481166288505 -51 6\
    804614;-9620035203219 -49 6804613;16035099350603 -51 6804612;-1455881877611 -48 6804556;192695\
    5400071 -49 6804555;20792994135525 -50 6804552;1844056708519 -49 6804551;109549431809001 -51 6\
    804550;-2365011546083 -50 6804548;10259543838119 -50 6804546;-4430846075645 -48 6804492;148720\
    90525619 -49 6804491;-94197320178323 -51 6804488;9469499846145 -49 6804487;-45370983028435 -5\
    1 6804486;10065315411373 -49 6804484;20021979670559 -50 6804482;4090940660111 -50 6804480;-596\
    11649042493 -50 6803692;65072122160377 -50 6803691;-106778253406137 -51 6803688;7558420930971 \
    -47 6803687;-4127021922331 -50 6803656;6733039378735 -49 6803655;-11653772212731 -48 6803592;8\
    805559411001 -50 6803591;-9817775453339 -51 6803590;2451614024327 -46 6803589;-450726672303 -4\
    9 6803588;-10201596126255 -50 6803528;-50372715541343 -51 6803527;-3659594102039 -49 6803526;8\
    2487155531395 -51 6803524;10311624795589 -49 6803522;1077551637335806916693 -76 6802668;-95875\
    05485870185550325 -77 6802667;5907974984573022703169 -77 6802664;-2342755334951821973959 -77 6\
    802663;135546845936293614245 -76 6802631;-26127435321666457931 -74 6802567;-359869157285319116\
    211 -77 6802566;-1905275875298996207511 -76 6802565;3358627328684450621405 -77 6802564;-141777\
    2339458504091817 -77 6802443;983793797184193067749 -74 6802439;1706260971896012214475 -77 6802\
    438;-1905432532760703625273 -76 6802436;193781442071732894315 -74 6802433;-2281924586919524427\
    851 -77 6802432;7263418335987 -49 6800748;7219174977064072431357 -77 6800620;-6526499554199217\
    92811 -77 6800619;2769008061017705072749 -74 6800616;2256166118108459491551 -77 6800615;361253\
    1559101 -47 6800587;21147889581168108970839 -77 6800583;100283425989085 -51 6800582;-434366704\
    1983155904017 -77 6800523;2593530047672001230763 -75 6800519;1641512987786889904005 -77 680051\
    8;4179636194488290292209 -77 6800517;5768983085809511635817 -77 6800516;675770436299853241254\
    3 -77 6800395;12779551924085015920071 -77 6800391;7622799575146983308185 -77 6800390;-75090818\
    24335453305357 -77 6800388;7233814470594567901227 -77 6800384;24091237370513928681 -71 6741260;\
    1000204804176031638951 -76 6741256;2058811401714781859933 -76 6741228;176461884910449233183 -\
    76 6741224;23858694007213500994813 -77 6741128;-291285398705102918309 -75 6741127;943301162764\
    0382072969 -77 6741125;-833229968894275212023 -76 6741124;418689932440482260091 -76 6741064;30\
    81246241953484000127 -77 6741060;-6116168256464396627 -74 6741004;1380314564593786124907 -77 6\
    741003;-1749081370227741035667 -77 6741000;-271440468365917590651 -77 6740999;-445890170621650\
    4131389 -76 6740996;460121531850498392335 -76 6740994;-3140747435587956743 -68 6740993;-911391\
    553171891260119 -76 6740992;40752313981393 -51 6739212;-62103799147877 -50 6739208;-3670770745\
    77 -46 6739180;-9995296437299 -51 6739176;58793778147151 -51 6739084;32428110964247 -51 673908\
    0;42083153165539 -51 6739079;19788848051013 -51 6739077;-28651245485837 -51 6739076;4241595582\
    9921 -51 6738956;1796682646967 -50 6738955;17780979376791 -50 6738952;30629975191835 -51 67389\
    51;9746250988811 -51 6738948;-3146626508543 -51 6738946;1284494865641 -47 6738944;-30409131353\
    4342323448555783019 -102 6737132;-49601162751182935768449845645 -100 6737131;-3277144478944863\
    8837817643331 -101 6737128;-68645354080879221561236450187 -103 6737127;-6021128485678054556313\
    51153611 -103 6737031;-626428126892066570589352496823 -103 6737029;-19936921695209201754331464\
    4857 -103 6737028;275859254575055117076948511271 -102 6736907;273011735673071327810505307773 -\
    101 6736903;-257834355988847272461599584817 -102 6736900;-21791140480069877142042709583 -103 6\
    736897;-321288575027296603145941860161 -102 6736896;-648914913254429970641 -75 6735084;-103639\
    81553040740204217 -77 6735083;354705791236899143345 -74 6735080;-11359901874831057333205 -77 6\
    735079;-22088194049059370910073 -77 6734987;-7569738224888144890079 -76 6734983;-1640602988146\
    563997425 -77 6734981;-1940271224302613701779 -75 6734980;-5163865699594184289945 -76 6734859;\
    -22904703341423038590495 -77 6734855;-27392739415094017217485 -77 6734852;-1255276406301700979\
    3901 -77 6734848;-1034783488385303138977 -77 4062571;-1957024007174700118801 -77 4062475;-2602\
    550623511238977311 -77 4062473;2390041310448282498143 -77 4062472;628305643875055518507 -77 40\
    62411;-3118611824628097935221 -77 4062408;-549399910560428891113 -77 4062406;-4415223573267360\
    05295 -77 4062315;27958933446369839545 -72 4062313;-2762258682576961128975 -77 4062312;2535754\
    54728147193403 -74 4062310;69859294993223556269 -76 4062283;12299181452601406233 -76 4062280;-\
    807787716384814128429 -76 4062278;-277681980653435602333 -76 4062251;-1000032180690289363427 -\
    77 4062248"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 3499).take 498) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.rows).drop
        427).take 498 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 427 498 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6715).take 203) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows).drop
        59).take 203 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.one 59 203 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 701
    (certificateNumeral% "132038365369742267671483242105642855103033337505699629474491625441256\
    5061120379294457199355788639963456830347202099614711333732678004040196855551989056729787\
    46514486199888552")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 3499).take 498)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6715).take 203)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-123242339401191643305 -76 4062246;609493\
    12802081182831 -77 4062219;-391548032206339924979 -76 4062216;-565666237109575892209 -77 40622\
    14;731435799317892311843 -76 4061547;346844553356733470529 -74 4061451;567881123674804965521 -\
    75 4061449;9527934802043350555927 -77 4061448;1432770344938326096933 -77 4061387;-371912577199\
    2995509287 -77 4061384;1957101510962504712567 -77 4061382;232626470523056807203 -74 4061291;53\
    0696541870170575131 -75 4061289;311524719010222075417 -76 4061288;478693403462365533841 -74 40\
    61286;147564002399501831839 -75 4061259;-1515615795889198150495 -77 4061256;110454338518123231\
    6221 -77 4061254;-363462298104109318011 -77 4061227;-95541334393137484963 -74 4061224;40190262\
    2255497811413 -74 4061222;426764195166042712565 -76 4060523;65568138162956772245 -76 4060267;-\
    232094581101280536729 -73 4060265;-72584417923673552209 -74 4060264;365243456552581602291 -75 \
    4060260;-1996161285449503591847 -77 4060259;1018467387446923532759 -77 4060235;862965246085407\
    16275 -73 4060232;87345981668539944083 -77 4060230;-165516471536369597961 -77 4060227;-2288302\
    04030923431981 -77 4060226;-151619254032599759567 -76 4060171;-457428977857017565915 -77 40601\
    63;1092050967818998608003 -77 4060162;97555480962778444308634137813 -103 4059499;-685908441694\
    10187267435156041 -100 4059243;104846193477759928694111106165 -100 4059241;-114223897810891110\
    9081449932425 -103 4059240;-804113158047390297228879010377 -103 4059236;-222740390576624232350\
    724759037 -103 4059235;47216262847744212437976314897 -103 4059211;1018761068057184810655774498\
    519 -102 4059208;90410606582879935268140349981 -103 4059206;-252724453972669667033211566909 -1\
    03 4059203;317219361554333942709377182825 -103 4059202;-1933385057142039618189 -76 4058475;-11\
    5047043998547033537 -77 4058219;2109198493664695827275 -76 4058217;-1600940735906654733125 -7\
    7 4058216;-380776915070841168791 -76 4058212;1859924624909488730941 -76 4058211;87431163990054\
    835 -64 4058155;2373591474616884643463 -76 4058152;380151153185235988077 -77 4058150;-48860778\
    78465284391275 -77 4058147;-19251360233450764537 -76 4058145;374110491940357825323 -77 4058123;\
    16595073466792436955 -77 4058115;485766329317016708503 -77 4058113;-5070620135282124414587135\
    311 -100 4057451;162463637171909211292257057627 -101 4057195;-28096361657953667340440774125 -9\
    9 4057193;533460871767089023941186497669 -103 4057192;1058794051871837509108898387191 -103 405\
    7188;-333056103257900123833102906837 -103 4057187;-7218973751053970159841956983 -97 4057131;29\
    3867903677870042166048982933 -103 4057128;-1389675150865405060302831055 -102 4057126;-31635108\
    5826940992280866076135 -101 4057123;8723478231258761910822538753 -99 4057121;-8857805271406889\
    50075 -76 3992939;900995956993980453743 -76 3992843;-6022896989909099117557 -77 3992683;142141\
    953534403425399 -77 3992681;265312166245402701641 -75 3992680;3236783891868503321481 -77 39926\
    76;-1602954930727279124167 -77 3992675;-1172001698151881009417 -77 3992619;2026770302443179266\
    615 -77 3992616;413538130878659236425 -74 3992611;-256324876366281441269 -75 3992609;-29638961\
    267234652879 -74 3992587;2003705530444366665173 -77 3992579;-237137490961772610117 -76 3992577;\
    -2166868011775534668803 -77 3991915;469572459916854216355 -74 3991819;-317153007476133612957 \
    -77 3991659;-17837212010958424399677 -77 3991657;8529589234795453630439 -77 3991656;-113783191\
    5406209839515 -77 3991652;-3970779757732671606111 -77 3991651;393916645323763034815 -76 399159\
    5;7426538245482487091917 -77 3991592;1034964972367994183061 -77 3991587;222919178152328381429\
    1 -76 3991585;-1443936340168555228975 -77 3140971;157792456424487849481 -73 3140875;4808286183\
    4309077757 -73 3140843;-2118440308386975832227 -76 3140811;762587317390312821307 -76 3140779;1\
    695465751812198824897 -77 3140776;785065636386524166831 -77 3140775;71791631147656163603 -74 3\
    140774;518542489890568701075 -75 3140773;-7884018010504627576997 -77 3140715;-3105781452048365\
    03137 -76 3140713;19479803508554086425 -73 3140712;-4890948315432849675 -76 3140711;7025587904\
    420471945 -73 3140710;261061044786414271327 -77 3140709;183330590835397262635 -74 3140708;1687\
    203484299988808707 -76 3140707;101804208395994916713 -76 3140651;190055999401784938665 -77 314\
    0648;-169744798534796687001 -77 3140647;70441466597609372985 -77 3140646;-80307944815900436080\
    9 -74 3140645;-1186421612954399615969 -75 3140643;41125288035384262635 -75 3140641;-5693488424\
    12501974983 -77 3140619;-257040895504470674275 -75 3140613;3992978688878556195753 -77 3140611;\
    -1231151321913917162155 -77 3140609;-2218124209609766391879 -76 3139947;781071398818367251281\
    3 -77 3139851;4630995781268610635155 -77 3139819;-3277911852784840888653 -77 3139787;994565695\
    516474528743 -77 3139755;8828428514067724217321 -77 3139752;3094916791700747007597 -77 3139751;\
    1671955785197160241961 -76 3139750;3878059837899710464123 -77 3139749;-568721980360556464503\
    1 -77 3139691;-2173915066448266701535 -76 3139689;11946491571650683359049 -77 3139688;20033595\
    8128250012359 -77 3139687;-207055349680215680805 -75 3139686;-1987438133832010262883 -76 31396\
    85;16539957550678881998171 -77 3139684;3855442627660766763807 -75 3139683;-7763000770995491656\
    5 -77 3139627;-151439763166404198173 -72 3139624;-1383368132022817552827 -76 3139623;539485219\
    113115631541 -74 3139622;-2739628130375441576765 -77 3139621;-2699109631983071462387 -76 31396\
    19;199779732095318582263 -73 3139617;-691781212632285170353 -74 3012875;-268882099167545446696\
    7 -77 3012873;11404819214656199425789 -77 3012872;-273543098882967247923 -73 3012808;211596734\
    1917266493701 -77 3012779;-2748365492024418291399 -74 3012776;-534243340585933594481 -73 30127\
    74;-1411511947898777493469 -75 3012773;3981479394742805144825 -76 3012715;-1363644130786897494\
    0451 -77 3012713;-71703554388106398143 -74 3012712;-1587335469138572038517 -75 3012710;8600608\
    678966496128165 -77 3012709;1973139612039129199631 -75 3012708;-17042395541133402215 -74 30127\
    07;-1661981002244860855639 -76 3012683;-5802533903489722452573 -75 3012680;1047099140136211675\
    2901 -77 3012678;-5550909729785257131241 -76 3012677;23127549646498964503645 -77 3012675;-3565\
    964124923487203441 -76 3012674;-12271697453249230316069 -77 3012648;-98889776129916485601 -71 \
    3012645;3929163222818350162345 -77 3012643;611833797016853198483 -75 3012642;-7494156010649724\
    384803 -77 3011947;653266252965648001147 -75 3011851;-41884615290405125659 -72 3011787;-892078\
    3320745740611217 -77 3011755;-2802218889229048060115 -77 3011752;681176948085085419935 -74 301\
    1750;-2533697281392149620409 -76 3011749;-1214689961365899352299 -77 3011691;30841426513322309\
    96941 -77 3011689;1954443340582561908027 -77 3011688;-7982165457238746820683 -77 3011686;11864\
    44593715869806825 -74 3011685;2938802065150400686071 -76 3011684;-1160262308493469570087 -77 3\
    011683;8361408443885824155737 -77 3011659;-270295201041785150937 -77 3011656;15395305057548216\
    42491 -77 3011654;5265632291075314692483 -77 3011653;-207220816910674615051 -74 3011651;-39551\
    47668636773268757 -77 3011650;-1620000685722045058791 -76 3011595;8098673014347152152233 -77 3\
    011589;-2913228260679010188521 -77 3011587;194249518606119073775 -77 3011586;19252298354415649\
    0841319797973 -103 3010923;-2152329325978465806912371541063 -102 3010827;292262540382494988369\
    5 -77 3010825;-1432796547952566412567 -77 3010824;23221230380847897848759765857 -103 3010763;-\
    18861409806212939181055 -74 3010760;725061499716892604448500639475 -102 3010731;19204496100415\
    03761505085793227 -103 3010728;608907362783066480829073429557 -101 3010726;-309960181361245896\
    1117 -75 3010725;-2994697488905298968760442557 -98 3010667;-4436088064034211463034182303779 -1\
    03 3010665;-501196404593360234529115383433 -103 3010664;3779036978804701014289596103707 -103 3\
    010662;326819028531056615432747669433 -102 3010661;-1696596246113265017406666885563 -103 30106\
    60;1118180324709801536608003842563 -103 3010659;24980480969245997484650826379 -99 3010635;-242\
    5116866390536143337013169985 -103 3010632;116024359117992824325501090333 -103 3010630;19943722\
    97153440082726081655251 -103 3010629;-73202581128281736547292100305 -99 3010627;-7847014732147\
    1468825640031127 -103 3010626;-3031528998509512982413 -76 3009899;1258584810273522816669 -77 3\
    009803;797745197999150882531 -77 3009739;-508290318861218913247 -75 3009707;216479915545106316\
    0103 -76 3009704;2289808359360683479437 -77 3009702;379106049642519884943 -74 3009701;-1107452\
    242192070261779 -74 3009643;3470823606781720794313 -77 3009641;-5034853432035949366449 -77 300\
    9640;2821559837477272803479 -77 3009638;-2479518115098282381389 -77 3009637;125476157486393962\
    147 -75 3009636;3238776608269258750541 -77 3009635;5075329630581437034335 -77 3009579;29036314\
    355787627133 -70 3009576;682255733441053484921 -77 3009574;-858671808066755794989 -76 3009573;\
    -7747619225233469275467 -77 3009571;241737718119029330637 -76 3009569;144924862022098067789 -7\
    4 3009547;-1523274426863704279185 -77 3009541;1827801291179841522773 -76 3009539;2867842771421\
    0026819 -76 3009537;105388708546297330680441707185 -100 3008875;76101875561024868845181926625\
    7 -102 3008779;1063125330973335 -52 3008777;-1041646814049768307264507561731 -103 3008715;3782\
    4859751419 -50 3008712;486980555394969 -52 3008710;1184724591913035527898711368797 -103 300868\
    3;-252989626594245947379919931299 -101 3008680;-20903925093696697680500474609 -102 3008678;738\
    3705714341757309305 -76 3008677;-345604073269896064037514934419 -103 3008619;84206190706478493\
    3149048319983 -101 3008617;167566266543477709830229666949 -103 3008616;76911590502646516756771\
    484161 -99 3008614;-1198414153102138973762397641887 -103 3008613;17122456981388722330882177251\
    31 -102 3008612;-828495482853107699808957248981 -103 3008611;677413450232913619786160810307 -1\
    03 3008555;4378359846774015199735447186791 -103 3008552;758925155979693729690779583025 -102 30\
    08550;-510445018476069799970543581919 -103 3008549;3101693954815498592222441661251 -103 300854\
    7;119501324490333253680051424769 -99 3008545;9296480235499 -49 2997547;107640070251865 -51 299\
    7545;21458104050275 -51 2997515;19477894553069 -51 2997513;109825390431 -47 2997449;1396936302\
    3745 -50 2997448;-26330036026599 -51 2997419;-27802856069357 -50 2997417;-5902801321403 -49 29\
    97416;22130025800253 -51 2997414;50241186887905 -51 2997413;-4658093113335 -50 2997355;-403208\
    48496007 -51 2997353;8302979499449 -51 2997350;4966366271033 -50 2997349;-3358115069527 -50 29\
    97323;-59883309223423 -51 2997321;2171498216679 -50 2997320;-32767510336497 -51 2997318;-82160\
    23530625 -49 2997317;-33102262940551 -51 2997315;14063257453865 -50 2997314;-1517371859371 -4\
    9 2997289;8317575856769 -51 2997288;-3761298923003 -50 2997285;9538069176967 -51 2997283;-4391\
    4804709 -46 2997282;10568616633215 -51 2997259;-4177783517273 -50 2997257;4553684803961 -50 29\
    97256;-1220722160847 -49 2997254;2299197631371 -48 2997253;-6640288497647 -51 2997251;17745116\
    845925 -51 2997250;-1945618577829 -49 2997249;6026033213411 -51 2997248;16557502931921 -51 299\
    6523;-3040908830791 -51 2996491;-14831562520047 -50 2996489;-30729701844619 -49 2996488;183376\
    06156599 -51 2996425;37517388307549 -51 2996424;3806537180501 -51 2996395;-23859270301331 -51 \
    2996393;17900993782249 -48 2996392;-28651025679319 -51 2996390;-8144595734387 -51 2996389;-234\
    66178231461 -51 2996331;49804452427201 -50 2996329;74473297236905 -51 2996328;-29342534987749 \
    -49 2996326;-235007040564651 -51 2996325;-19389999901495 -49 2996323;-5815627951227 -51 299629\
    9;-4662394961905 -51 2996297;91817266184669 -51 2996296;-20881076810185 -50 2996294;-575743573\
    62407 -50 2996293;-133013753353253 -51 2996291;-22424465171541 -50 2996290;16353927210763 -50 \
    2996265;70861079903003 -51 2996264;-15071230698655 -49 2996261;-64829105578503 -50 2996259;-27\
    37274351459 -47 2996258;339116973368029 -51 2995371;12649325263127 -49 2995369;78196578309955 \
    -51 2995365;165193465655739 -51 2995307;95233090252381 -51 2995305;13996297364875 -50 2995301;\
    3704615685133 -51 2995275;119212491401565 -51 2995273;55556417475743 -51 2995272;-314924763251\
    43 -50 2995270;-71263720919463 -51 2995269;52731700808195 -51 2995267;-17440224554477 -49 2995\
    266;4565650094487 -47 2995211;86225745342083 -51 2995205;2000211555287 -46 2995203;-7202707240\
    565 -50 2995202;-12622633283249 -51 2995200;38417585554749 -50 2994347;-2762170501531 -48 2994\
    345;-107112891545455 -51 2994341;-358920708136335 -51 2994283;182137563363411 -50 2994281;5286\
    4363236733 -50 2994280;-231670735697477 -51 2994277;-90187458866825 -49 2994275;-3709602320230\
    55 -51 2994251;-166605828151201 -51 2994249;-198901098654673 -49 2994248;-102023095506285 -49 \
    2994246;50077716336559 -49 2994245;-148328332713149 -51 2994243;-178189346445413 -51 2994242;-\
    72955850579535 -50 2992491;26243742178701 -49 2992299;5623301740239 -51 2992297;3449807125878\
    3 -50 2992293;148964932696291 -49 2992235;6718911911637 -47 2992233;351488114519783 -51 299222\
    9;138117371760741 -49 2992171;-31002374878223 -50 2992169;307013677923511 -51 2992168;24737440\
    205497 -49 2992166;47202932734575 -50 2992165;74124298490429 -49 2992163;-8840942805591 -48 29\
    92161;5124702293312682777883 -77 2947339;4592474432335193446447 -75 2947337;-20266389167405075\
    83499 -76 2947336;456428581458837330143 -77 2947243;1439700147751535565305 -76 2947240;-109486\
    90559128142059923 -77 2947237;85399501343350030399 -76 2947179;6129732545893454332207 -77 2947\
    177;-1907627110894215484547 -77 2947176;2431058032642209656711 -77 2947173;-798846572987525663\
    857 -74 2947172;-2646360230152766293503 -77 2947171;1379403731232535636879 -77 2947115;8014688\
    510577511435141 -77 2947112;-3493503255723440715097 -76 2947109;12128940728271619708209 -77 29\
    47107;-4404113650702952628811 -77 2947106;-10401490627214076876101 -77 2947105;660881352258736\
    3145371 -76 2944363;2551656345173277513337 -77 2944267;73338412997751 -52 2944265;-71497669227\
    18357845461 -77 2944171;1837726089793894000755 -77 2944168;3239576811157902603971 -76 2944165;\
    -3112277937767223380855 -77 2944107;-174380378258618950449 -75 2944105;2151727945658658947763 \
    -77 2944104;-698769036589248943425 -77 2944101;1542981559387405096645 -74 2944100;245909902072\
    1763890287 -77 2944099;2295054837106229015477 -77 2944043;256866695155588011149 -73 2944040;32\
    8356063183405647465 -76 2944037;344522474811464857405 -73 2944035;1420512761839192582119 -75 2\
    944033;-1264197840238528262801 -77 2944011;1852355610535 -50 2944008;-1394757418564987009705 -\
    76 2944005;9429886242706976157047 -77 2944003;1211248607724005681843 -77 2944001;3633791707717\
    3 -50 2944000;-3496187332135713189311 -77 2943339;28324600633914332297345 -77 2943243;66267773\
    57843377416223 -76 2943241;1587613863457120804107 -76 2943240;10996380656581841948417 -77 2943\
    147;3463272398949768175273 -77 2943144;249532392582793855221 -75 2943141;-22995184542220952634\
    57 -74 2943083;-47960717754565790124961 -77 2943081;643998949124008234117 -77 2943080;24868047\
    99422135004477 -77 2943077;2892294624458269679891 -76 2943076;-43560903743756904153 -75 294307\
    5;15388321002036628987973 -77 2943019;26178833143218236379567 -77 2943016;-6907227158743123148\
    143 -76 2943013;-219290676531693036681 -75 2943011;1554008102921216081907 -75 2943009;17546389\
    968167 -50 2932011;-57100866276205 -50 2932009;3261943634337 -51 2931979;36140468000159 -51 29\
    31977;5863226908891 -50 2931883;-16519979308971 -50 2931881;-9346635507203 -51 2931880;-503195\
    8033091 -51 2931877;16494048982335 -51 2931819;40223889355985 -51 2931817;-7788111417089 -48 2\
    931813;2671252061403 -51 2931755;-26207572022413 -51 2931753;41394264917419 -50 2931752;-79225\
    519256421 -51 2931749;11471334021181 -51 2931747;-92976638144701 -51 2931746;729335361835 -47 \
    2931745;-2133346960425 -51 2931723;-6953692832335 -50 2931721;-1151719020153 -51 2931720;10215\
    291537279 -50 2931717;-13627120710379 -51 2931715;-1362205856395 -46 2931713;2175600412483 -4\
    8 2931712;17971898603967 -51 2930987;-12821988679069 -50 2930955;-39088865021889 -50 2930953;1\
    05604724732587 -51 2930952;19831660043537 -51 2930859;-148492925588645 -51 2930857;11492583824\
    7347 -51 2930856;9131902177823 -51 2930853;38192540128579 -51 2930795;-33399434246375 -50 2930\
    793;114869470490047 -51 2930792;12926040655755 -50 2930789;18522655103299 -50 2930787;-6012179\
    457931 -50 2930731;-86518847383865 -50 2930729;-5956764592237 -49 2930728;96712438277641 -50 2\
    930725;66934987329863 -50 2930723;87238054375865 -51 2930722;-4488685946427 -50 2930721;-46162\
    049115971 -51 2927979;52002970800811 -49 2927915;-10281568496945 -51 2927913;-35777436708137 -\
    50 2927883;666128468007 -44 2927881;63776296834001 -50 2927787;-263318108459 -45 2927785;-1237\
    0645364073 -51 2927784;-25229942158373 -51 2927781;44282555109327 -51 2927723;-19025046165865\
    1 -51 2927721;-12993478723045 -49 2927717;42304714323531 -49 2927659;-13279622297499 -51 29276\
    57;68739475094489 -51 2927656;1642924516361 -47 2927653;-43974383320661 -51 2927651;-336322039\
    61053 -49 2927649;158189511352831 -51 2927627;-16632404864119 -50 2927625;-3652140355421 -51 2\
    927624;29610316800547 -50 2927621;56618259620037 -50 2927619;61152006747733 -51 2927617;750378\
    870251 -49 2927616;38620991168293 -48 2926891;-75510242885587 -49 2926859;1528750518073 -50 29\
    26857;-35180088250335 -51 2926856"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 3997).take 505) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows).drop
        413).take 505 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 413 505
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6918).take 80) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows).drop
        262).take 80 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.one 262 80 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 585
    (certificateNumeral% "468149253870374393434680059836564532241569253872530401132263028729085\
    3591858620517553897589976542440863180158876742503921398795127139867817494331858902158539\
    9957692751468808370151262980998138201468969319522759888032344811438780940928291683907979\
    3611185993402597610206631661918960907305841740427064219009024")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 3997).take 505)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6918).take 80)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-21105336506631 -51 2926763;-803737579580\
    3 -48 2926761;-8456228173511 -48 2926760;33768699605987 -51 2926757;66049071733271 -51 2926699;\
    -11900216658681 -51 2926697;43534267782915 -50 2926696;43319860363985 -51 2926693;-5969806094\
    4923 -51 2926691;-21830658517741 -51 2926635;-919091289365 -45 2926633;198726081925 -46 292663\
    2;119091094344909 -51 2926629;53066544263267 -50 2926627;85513390546597 -51 2926625;1548074483\
    50080963413 -76 2619659;982000167435440179826535436645 -104 2619656;-150028573415711192423 -7\
    7 2619595;419137608732093373093827985823 -103 2619592;3624742508669560111725245366217 -104 261\
    9591;4394744131324341633 -77 2619590;-2969218584123015454265 -77 2619531;-18712342138797874074\
    9551535549 -101 2619528;308075163699191951855731497977 -103 2619526;-3452307021161563530429156\
    18841 -103 2619525;2471408782949941608270874195397 -104 2619524;1007029835345473947799 -77 261\
    9499;28758228340712408019699466539 -102 2619496;-223606578911999723478973924931 -103 2619494;-\
    415522215749207148833216953141 -103 2619492;27905127402168381748128463595 -100 2619491;3589129\
    26502172684989 -75 2619435;-82043510817995558781248611383 -100 2619432;-6280981400660451605988\
    41814413 -102 2619431;3427340583770382100633 -77 2619430;-484108540918843110190937002679 -103 \
    2619428;560645508437199522145851151199 -103 2619427;1368912280802960261401277889 -94 2619426;-\
    64578408319328954537 -75 2619425;269403815775395025459 -76 2616683;5187585126131359086911 -77 \
    2616587;2073089134821163653371 -76 2616555;14283726914075 -51 2616552;1387541672369 -48 261655\
    1;-3853959461601172325523 -77 2616523;12533554765955 -51 2616520;-8587359595875 -50 2616519;-4\
    612462349762448624703 -77 2616459;-293758113806721636385 -77 2616456;128114376015367797787 -7\
    6 2616455;2226373508330742542535 -77 2616454;-3961755041183600285469 -77 2616453;2759299897958\
    834517693 -77 2616452;-2232084439460238661605 -77 2616427;3073935538713826511775 -77 2616424;-\
    438520347735401791033 -77 2616423;-174805370566844818623 -75 2616422;5330543773949996319081 -7\
    7 2616420;984365658151695119271 -77 2616419;-765852294797718746729 -77 2616363;-15469256919524\
    58621231 -77 2616360;-902228816869853027755 -76 2616359;54456370430212219697 -73 2616358;-9799\
    501455188276782303 -77 2616356;-352697191746439201551 -75 2616355;83854994415249518179 -75 261\
    6353;645244077428795830203 -76 2616331;1371032978813 -50 2616328;4366314149573 -49 2616327;-29\
    64649221435 -51 2616326;4766542246795143459975 -77 2616324;-1601065702002505442313 -77 2616323;\
    -912211681349821226607 -76 2616321;-38626185545 -50 2616320;-8882407806609557619751 -77 26156\
    59;1105970753584232695017 -76 2615563;-33787941336830383319 -73 2615560;457976963178032864100\
    5 -77 2615531;-1921993918947078745957 -75 2615528;-2870359299694688361441 -77 2615499;-1610868\
    0326881821846143 -77 2615496;1319278245363251658569 -77 2615495;2508034444582662165 -69 261549\
    4;-17807043920357785634729 -77 2615435;-1373151971988308321619 -74 2615432;3550211542880007269\
    521 -75 2615431;78967540727961628857 -69 2615430;-9350440229570484203587 -77 2615429;-26114759\
    2376999280521 -77 2615428;3454530021909861891691 -76 2615403;6153033392656015535085 -76 261540\
    0;2907526511531498582039 -76 2615399;2000580208621738564949 -74 2615398;315587810101049410931\
    7 -75 2615396;3880511194110931847691 -77 2615395;1361463787045504538703 -77 2615339;1472918188\
    768040630365 -76 2615336;-2259948624375227552699 -77 2615335;1041962933809408430013 -77 261533\
    4;-1095888559058884401809 -76 2615332;450097607316474426859 -74 2615331;-129396486899161023562\
    5 -77 2615329;18441024436427 -51 2614539;-1227973175499 -46 2614475;50140634563947 -51 2614472;\
    -11136318924607 -47 2614471;-128250434593037 -51 2614470;-52720246099569 -51 2614411;-1149386\
    98431 -46 2614408;-135805389017047 -51 2614406;-100510355949191 -51 2614405;-3350012482851 -5\
    1 2614404;3389598850295 -49 2614379;10996290938539 -50 2614374;-10441152283311 -49 2614372;-21\
    99623793395 -48 2614283;30533843754401 -51 2614280;-8424276684745 -47 2614278;4270184811803 -4\
    9 2614276;3556431826043 -50 2614275;8231642298699 -51 2614272;127060600143301 -52 2613512;-280\
    92031640401 -50 2613448;158362654869125 -52 2613447;-28126292583835 -50 2613384;-4360448880952\
    5 -50 2613382;-1995303885375 -51 2613381;190865228927689 -52 2613380;-8386824415799 -48 261335\
    2;-303593944333 -44 2613350;6887112248083 -47 2613348;78940617226015 -51 2613347;9002830642556\
    3 -51 2612488;-7198542239239 -51 2612424;32062985263809 -52 2612423;11834352831971 -51 2612360;\
    -3282928688531 -49 2612358;11366497094467 -50 2612357;82753958093179 -51 2612356;-18295894632\
    91 -49 2612264;6776916709615 -51 2612263;816889595271 -49 2612260;43375855002285 -52 2612258;2\
    9683649009051 -51 2612232;-799011506565 -51 2612230;23395673058511 -51 2612228;-1200079478475\
    9 -51 2612225;40185593110679 -52 2612224;-26076998859935 -51 2611467;2021879097123 -49 2611403;\
    -1571278120021 -49 2611400;-52218528185743 -51 2611399;-9568505059141 -51 2611398;10357153211\
    781 -50 2611339;-58748649907617 -51 2611336;34067010788259 -49 2611334;4071514997205 -48 26113\
    33;-15512272321317 -51 2611332;1844056708519 -49 2611243;-15720970520671 -51 2611240;919851015\
    23005 -51 2611239;1926955400071 -49 2611238;37319177988783 -51 2611236;856368531849 -50 261123\
    4;10259543838119 -50 2611233;3907297302868343188297 -77 2608395;1797974062191636281587 -77 260\
    8392;-13016872972160618013683 -77 2608363;-52442839236895252417 -74 2608360;-50123531569998931\
    35 -70 2608359;-1094790893227826930437 -77 2608328;91641839138923003305 -75 2608327;-148879198\
    38250794467335 -77 2608267;2243600738007825308239 -77 2608264;-13470093857505147840155 -77 260\
    8263;-1091842874413776307633 -76 2608262;-749496972236575183423 -75 2608261;-17576781603635618\
    367 -70 2608260;235139229850546157371 -76 2608168;-952813464658416798313 -76 2608167;-21447696\
    90991134959559 -76 2608164;-5436228966867082074295 -77 2608139;-234165958057227657305 -72 2608\
    136;-112368819503023148603 -75 2608135;972780055895280812159 -77 2608134;-88558519464472784245\
    53 -76 2608132;3132356322502684517697 -77 2608129;-99126214923336297885 -73 2608128;-596116490\
    42493 -50 2607371;-4127021922331 -50 2607336;65072122160377 -50 2607307;-106778253406137 -51 2\
    607304;6733039378735 -49 2607303;7558420930971 -47 2607302;32411069963223 -51 2607243;-1165377\
    2212731 -48 2607240;-9817775453339 -51 2607239;-14799951141221 -51 2607238;2451614024327 -46 2\
    607237;-450726672303 -49 2607236;245107069373 -51 2607147;-10201596126255 -50 2607144;-3659594\
    102039 -49 2607143;-12654455652679 -49 2607142;82487155531395 -51 2607140;10311624795589 -49 2\
    607137;699257940791322955251 -75 2606347;395560695064066631159142760333 -103 2606344;-85397256\
    8499552960911 -77 2606283;275393474127250089271296953371 -101 2606280;743095427884706464498017\
    804237 -104 2606279;-343419520189040357035 -74 2606278;-3597911237173429430257 -77 2606219;503\
    6390866128239759789093739 -97 2606216;91111243681341941243283851281 -101 2606214;1149885979973\
    74860046192574343 -102 2606213;62526111267780606090721002459 -102 2606212;13511822938756463958\
    47 -77 2606091;1768371133960218349756048675 -100 2606088;278681470578492244074792669093 -102 2\
    606086;-363705131116515144022260886091 -103 2606084;1161637561906328228549593466919 -104 26060\
    80;-1041898474838975481306799512907 -103 2487659;5673830820106825324575 -77 2487563;3912367052\
    59112649033181344721 -103 2487499;176461884910449233183 -76 2487496;1000204804176031638951 -7\
    6 2487494;1338818579238217891052009159389 -103 2487435;1415147732451629925627 -76 2487432;1581\
    75213327057160801896400173 -102 2487430;2058878315228904102172328262775 -103 2487429;-15503055\
    0651777087960797865327 -100 2487428;-60789252469958042113108050401 -103 2487403;25351186839719\
    50325699 -77 2487400;-637314582785656339391532189493 -103 2487398;3637434533208317234760231792\
    29 -103 2487396;6530460757469015795 -70 2487395;149674604684930754702106700263 -101 2487371;78\
    6579074017336717503 -77 2487368;103447282780993686405272405897 -101 2487366;-57141978701223358\
    5921538836427 -103 2487364;86702718102046195449730226421 -101 2487363;-66890099055055942537498\
    409403 -101 2487362;170027531993961118543033787301 -102 2487307;-271440468365917590651 -77 248\
    7304;-1749081370227741035667 -77 2487302;827518844390640223922840816057 -103 2487300;597089991\
    14801930538940449439 -102 2487299;-310624617978836821721571980441 -102 2487298;-91139155317189\
    1260119 -76 2487296;4671971345599373065053 -76 2486539;82719822773798599625 -76 2486536;267225\
    5880522522712003 -76 2486472;-14222573552996773941353 -76 2486408;1102859942951468059363 -73 2\
    486406;301694006740999017387 -74 2486405;2672168282271484038865 -76 2486404;130760902334608470\
    26535 -76 2486347;-433236606701454062509 -74 2486344;-841476826670291688145 -74 2486342;-37011\
    832870399625561241 -77 2486340;907149693510941070619 -75 2486339;12810661727017554330525 -77 2\
    486338;-918303127669014595301 -77 2481419;-405012984648530496799 -75 2481416;25995148504948122\
    68419 -77 2481352;3582024930354455459969 -77 2481291;-901704678102855935163 -75 2481288;285963\
    0190640246397485 -77 2481286;-6115206108027605024737 -77 2481285;5815304396283438275001 -77 24\
    81284;-858478174032323658331 -75 2481227;-6633691586410354817693 -77 2481224;11887520513170765\
    06935 -77 2481222;-205921849425937477025 -73 2481220;-481072641549718711341 -77 2481218;318218\
    0011239179417963 -77 2481192;1614393364500873776493 -76 2481188;324966308847290579 -65 2481186;\
    1525303980156430748715 -77 2481163;5853690962665183441233 -77 2481160;301575059238728214939 -\
    75 2481158;-1725840962347140696425 -76 2481156;-1267455141734576955529 -77 2481154;-3974979324\
    9006988995 -76 2481153;137383562507332580479 -74 2481152;-367077074577 -46 2480395;-9995296437\
    299 -51 2480331;40752313981393 -51 2480328;-62103799147877 -50 2480326;42083153165539 -51 2480\
    267;58793778147151 -51 2480264;32428110964247 -51 2480262;19788848051013 -51 2480261;-28651245\
    485837 -51 2480260;30601419727713 -51 2480200;1796682646967 -50 2480198;-10004255406103 -51 24\
    80196;30629975191835 -51 2480171;184602126597 -45 2480168;17780979376791 -50 2480166;987525319\
    7457 -50 2480164;-3146626508543 -51 2480162;1284494865641 -47 2480161;-18797823032910415093811\
    27739029 -103 2479371;-1663488543171244768207824334937 -103 2479368;-2693970684257644299331686\
    113417 -103 2479307;24551939577360088024628013555 -103 2479304;-78931475827791149931507078663 \
    -100 2479302;-1919120460080052315931413422543 -102 2479243;-409926904133055137373666679599 -10\
    2 2479240;886357448671716145429908230587 -103 2479238;-1224694247854891956042931361489 -103 24\
    79237;791749042931416908591538782377 -103 2479236;-5452254492396284850105 -77 2479179;-2588045\
    114408892564199256673173 -103 2479176;-481945252410097126440969211211 -102 2479174;-2066794801\
    884139116826295570071 -103 2479172;-7382622057128065466521 -77 2479170;-5377707683416218623141\
    47404841 -101 2479115;-10989518099871912908650323231 -98 2479112;-1382925837122809079591042512\
    971 -103 2479110;-15864025570755267186773220943 -101 2479108;-1070886874642000427415858813997 \
    -103 2479106;-410208668402372488356609484951 -102 2479104;92335645777675 -51 2475371;-13328273\
    89037601394895 -77 2475275;2306183101813013243863 -75 2475272;-1790682927980257104973 -75 2475\
    211;-2031411496917819455835 -75 2475208;1880638598687797088491 -76 2475206;-233315836147393071\
    53117 -77 2475147;494149926986272151453 -75 2475144;-3579279125339443130825 -75 2475142;882969\
    9485245080764969 -76 2475141;-8263709360086142108173 -77 2475140;-6324049227298225007527 -76 2\
    475019;-675823927340669783715 -74 2475016;-893240780583110221031 -74 2475014;-1876590252375279\
    550661 -74 2475012;6090258015735611821305 -77 2475008;1099922323518694420379 -77 2415883;15323\
    1251555952740777838636771 -101 2415880;-114654466172448064281 -74 2415755;-2573141828719452003\
    94646186699 -103 2415752;-6700638122195257690884791529 -100 2415749;59393490306939747563710796\
    6503 -103 2415748;1090479280677048141199 -77 2415659;-106123300807422622720005460525 -103 2415\
    656;-456036495610365925404080066545 -103 2415652;361204284552439751787287378889 -103 2415650;2\
    031026975724521507227 -76 2415649;1417530699703017567897 -77 2415627;-106948375601971534775302\
    446899 -103 2415624;-611059531959673598993933575297 -103 2415620;19493318318399948699171780882\
    3 -102 2415617;509906991793918021917417132373 -104 2415616;3832689639437293144427 -77 2411787;\
    -332329830090044630127 -75 2411784;-3459577070199821437301 -74 2411656;3546196417713000432023 \
    -77 2411653;-1236569602228677473057 -74 2411652;11676954782662671633935 -77 2411531;1620580305\
    792322755497 -77 2411528;13313102405219410294173 -77 2411524;1661288538460299796533 -77 241152\
    1;-5834225428814566834839 -77 2411520;16933037174265274487 -70 2354411;236990120833510535229 -\
    75 2354407;-172442806134091865735 -77 2354375;98654472706410698441 -73 2354279;616672394716155\
    0347 -71 2354278;-547832569552210170053 -76 2354276;1046016969713911080049 -77 2354275;7584849\
    10414316631189 -77 2354187;-21322191732165816353 -73 2354183;554375781483402855557 -77 2354182;\
    -484916175714131041097 -77 2354179;-532173630469861526985 -75 2354177;-378481085040967868937 \
    -77 2354176;269514930054862666603 -76 2352331;160018351069264904201 -77 2352327;-2983287788754\
    240212307 -77 2352326;4891838012451747619955 -77 2352235;5926065211160499478957 -76 2352230;-8\
    01276051085471241701 -76 2352228;-1263703069859270082667 -76 2352227;-252442009810468328267 -7\
    7 2352139;-1000832069128447931965 -77 2352134;2435172721470870864775 -77 2352131;2506494101977\
    5393693 -76 2352128;3789619791212587703251914228487 -104 522439;98200016743544017982653543664\
    5 -104 522438;-345326024231410365248920206075 -103 522374;-383173071502132116399666589721 -10\
    3 522373;2939026403234859729105362531781 -104 522372;-2219044045567812517868094341909 -103 522\
    279;28758228340712408019699466539 -102 522278;-191083835721978425632657838971 -101 522276;9787\
    18452349877179436897899871 -103 522274;27905127402168381748128463595 -100 522273;9002830642556\
    3 -51 515336;-7198542239239 -51 515272;32062985263809 -52 515271;11834352831971 -51 515208;-32\
    82928688531 -49 515206;11366497094467 -50 515205;82753958093179 -51 515204;-1829589463291 -49 \
    515112;6776916709615 -51 515111;816889595271 -49 515108;43375855002285 -52 515106;296836490090\
    51 -51 515080;-799011506565 -51 515078;23395673058511 -51 515076;-12000794784759 -51 515073;40\
    185593110679 -52 515072;-2562923570352469291033 -77 514248;-5558488425691358698187 -77 514247;\
    -33787941336830383319 -73 514246;5921803320691284690963 -76 514184;2062120526946830352621 -75 \
    514182;-8950518213564890051417 -77 514181;5381918825478472787049 -77 514180;-50588561812952866\
    2151 -75 514088;886571687562774468129 -73 514087;982624651681791861955 -77 514086;-11050379654\
    85597945171 -77 514084;618145890262518168549 -75 514082;-1006662257244392325805 -76 514081;-12\
    736755091164254651923 -77 511111;-261426227294281011479 -73 511109;762181695449814913093 -77 5\
    11108;-2578928493659399866669 -77 511015;-1305172305106294354385 -76 511012;-12335208319507380\
    244219 -77 510980;951341734315226838413 -76 510977;264145264523053090145 -76 510976;-436044888\
    09525 -50 510087;154372047098375 -52 510085;190865228927689 -52 510084;-47556305021147 -50 509\
    991;-8386824415799 -48 509990;27004866344263 -50 509988;284941834595331 -52 509985;40191330252\
    4792989478178042833 -103 260295;-481694857658565740298139966795 -103 260294;158720184140371188\
    733345807393 -103 260198;162360376409259128016360176917 -101 260196;-9854288491743567667932239\
    6015 -100 260195;428378076905312010048899183287 -102 260135;20430209642463398099300133351 -10\
    1 260134;2449690926794113536781978987 -95 260131;-226541770218337238895536174233 -102 260130;-\
    4372866066791244962342713787 -101 260129;144058986035206185313 -75 257255;49100099637992707475\
    9 -76 257223;-204958258472678157079 -74 257127;1492852736968750384121 -77 257126;-409694802191\
    5790230959 -76 257124;2782455999143279195457 -77 257123;1198445803501376350487 -76 257063;6110\
    28912002765858791 -75 257059;578591271806520712897 -75 257031;28256114271846730091 -72 257030;\
    -140252103527161874209 -77 257027;348909887390582676875 -77 257025;144272585838425113371 -75 2\
    57024;2069920075234936955653 -76 256199;-1249686418594660469315 -77 256198;3316383774050838325\
    53 -77 256103;1699939301166802090849 -77 256102;6877287308922685736045 -77 256100;-82068736507\
    03958753811 -77 256099;5558337599487041839 -75 256039;2610923056217644957 -74 256038;114155214\
    607189725927 -75 256035;425443615970717180925 -76 256033;-42252689973080739012371518849 -101 2\
    55175;567802983764482004298319484765 -103 255174;562634946680148418461691457007 -103 255078;43\
    6128668313529053598245740683 -104 255076;107509805354793867239564501857 -103 255075;-387340972\
    35197734507480412865 -103 254982;111159935217864858429599945039 -100 254979;581754824341037413\
    666830551261 -104 254976;64142166831472526842774548195 -101 128198;178514476084478991598006334\
    41 -100 128070;-12037275895049555733723444151 -99 128067;631461000844966181956814717479 -103 1\
    28066;-109148110786354729998725373747 -103 128006;-146136417173714340226681220883 -103 128002;\
    299333675552967557371084656981 -104 128000;-629905124469 -49 27023657823899648;-1381638985807\
    9 -51 27023657823896064;18648724168029 -51 27023657823895616;-12090640532067 -49 2702365782389\
    5553;1496325863211685591995 -76 27023657823895552;-90614344491835 -51 27023657689681920;222360\
    1488349 -50 27023657689678336;-10712181304957 -51 27023657689677888;5389123436881 -48 27023657\
    689677832;8360938330251 -51 27023657689677825;-580111059916021131771 -74 27023657689677824;355\
    0684962959 -51 27023657687584768;28460105467833 -51 27023657687581184;-31907202282741 -51 2702\
    3657687580736;47561480576819 -51 27023657687580673;4596566371985813461509 -76 2702365768758067\
    2;-22184382850619 -51 27023657685487616;46029251610019 -51 27023657685484032;-18820089071023 -\
    50 27023657685483584"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 4502).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows).drop
        406).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 406 512 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6998).take 19) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows).drop
        342).take 19 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.one 342 19 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 531
    (certificateNumeral% "351540627557280519083893739191312351821627140734102380424958708959543\
    8642867449122032030939029768421241075960996903670289019435357745606208507475902539774031\
    0399727513491485832052077863043288425430657702733488773633859829217110998937376314969131\
    5086256047736383751347208748526480137017420708763577427689472")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 4502).take 512)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 6998).take 19)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice021



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "12006537471117 -49 27023657685483528;7724\
    827850333 -49 27023657685483521;1952747535496409540343 -75 27023657685483520;-32073383410355 -\
    51 27023657555464192;-12636059733119 -51 27023657555460608;14547904605199 -51 2702365755546016\
    0;-15514020886691 -50 27023657555460097;1271191487994763936655 -78 27023657555460096;-38249355\
    591695 -50 27023657551269888;30469845591909 -50 27023657551266304;-9291033898401 -50 270236575\
    51265856;-3558469178029 -50 27023657551265800;19425077282075 -50 27023657551265793;23715331040\
    30154269013 -75 27023657551265792;-4689744007757 -49 27023657547075584;15627845552985 -50 2702\
    3657547072000;9556267208525 -51 27023657547071552;-21980861175119 -51 27023657547071489;167583\
    8642985477750367 -78 27023657547071488;5516352987397 -49 27023657421246464;-39981169379085 -5\
    1 27023657421242880;3225988665325 -50 27023657421242432;-7303166114551 -50 27023657421242376;1\
    4334124448503 -50 27023657421242369;2570977180440002170473 -76 27023657421242368;-894400658488\
    1 -50 27023657419149312;344553963169 -51 27023657419145728;28863987310809 -51 2702365741914528\
    0;1921526619013 -48 27023657419145224;-22011363064897 -51 27023657419145217;-11333876880418690\
    412451 -77 27023657419145216;17812784552359 -51 27023657417052160;-24624173959041 -51 27023657\
    417048576;33333932723425 -51 27023657417048128;648160968649 -49 27023657417048072;-35461130775\
    583 -51 27023657417048065;-6345357894678338361735 -77 27023657417048064;21338106592311 -51 270\
    23657412857856;-68286474394431 -51 27023657412854272;-16513321685231 -50 27023657412853824;751\
    325623711 -47 27023657412853768;-1719999314809 -49 27023657412853761;2592734180057996355083 -7\
    8 27023657412853760;-4004415739921 -51 27023657354137600;10006554586973 -51 27023657354134016;\
    814935373347 -48 27023657354133568;-15826542070467 -50 27023657354133505;165779137158392048736\
    9 -77 27023657354133504;-4851962684281 -51 27023657349943296;-5200498703663 -50 27023657349939\
    712;876428580925 -51 27023657349939264;-31154128037851 -51 27023657349939208;564633957779 -51 \
    27023657349939201;-1615469017708349134695 -77 27023657349939200;-3051292411045 -49 27023657345\
    748992;-1766585754013 -51 27023657345745408;-6462876897265 -51 27023657345744960;2425313140252\
    1 -51 27023657345744897;339873698144700344763 -76 27023657345744896;-4959804348825 -50 2702365\
    7287028736;-13838810195905 -51 27023657287025152;-4899603260019 -50 27023657287024704;-1974427\
    4102847 -51 27023657287024641;774968635513975662669 -76 27023657287024640;-24008648711617 -51 \
    27023657282834432;14331991710211 -51 27023657282830848;6143942684333 -50 27023657282830400;175\
    668744221 -47 27023657282830344;344212074881 -48 27023657282830337;318074300807867538753 -77 2\
    7023657282830336;-2103382804381 -49 27023657278640128;-2156306933731 -51 27023657278636544;-41\
    5987357075 -51 27023657278636096;-4857295229613 -50 27023657278636033;351365738656404638741 -7\
    6 27023657278636032;-1195312358343 -50 27023657219919872;-1640505145511 -49 27023657219916288;\
    7200061812461 -51 27023657219915840;-8265012556935 -50 27023657219915777;5207092758315242067 -\
    76 27023657219915776;-28180974889121 -51 27023657215725568;944803834847 -49 27023657215721984;\
    -859483178445 -47 27023657215721536;12507463115829 -51 27023657215721480;29293399781305 -51 27\
    023657215721473;2462211555635282308221 -77 27023657215721472;-2485872020381 -51 27023657211531\
    264;5267396301803 -49 27023657211527680;7923722728525 -50 27023657211527232;-5543845507819 -4\
    9 27023657211527169;-180557377326298461521 -78 27023657211527168;23937734211189 -51 2702365567\
    6416000;-23975692777303 -51 27023655676412416;-1934373392489 -47 27023655676411968;56115271858\
    991 -51 27023655676411905;251246953637006554227 -76 27023655676411904;-12644750717147 -49 2702\
    3655542198272;32328872514891 -49 27023655542194688;62580012513623 -50 27023655542194240;304328\
    05919425 -51 27023655542194184;-146198370146829 -51 27023655542194177;-1483152011077224117111\
    3 -76 27023655542194176;36034494765079 -50 27023655540101120;-876094356965 -50 270236555400975\
    36;-29156431882633 -49 27023655540097088;151482600851027 -51 27023655540097025;626852141931068\
    843517 -72 27023655540097024;126114137601749 -51 27023655538003968;26812463668981 -51 27023655\
    538000384;-98415298827211 -51 27023655537999936;12484324465447 -48 27023655537999880;398008859\
    01323 -50 27023655537999873;25034649486186216413901 -77 27023655537999872;9687159753763 -48 27\
    023655407980544;-22652353917029 -50 27023655407976960;-32552403461205 -51 27023655407976512;31\
    949993586429 -51 27023655407976449;-1978084479619480687689 -78 27023655407976448;-812761022848\
    97 -51 27023655403786240;60487567684947 -50 27023655403782656;49952525472795 -50 2702365540378\
    2208;-56846964172175 -51 27023655403782152;-30704045504377 -51 27023655403782145;-287585931054\
    58990661753 -78 27023655403782144;49228867994845 -51 27023655399591936;-20240162109887 -50 270\
    23655399588352;-10421568291021 -51 27023655399587904;-5592128042165 -51 27023655399587841;-267\
    9440148753449824197 -78 27023655399587840;46350102287623 -51 27023655273762816;29530481126451 \
    -50 27023655273759232;-1580164700057 -47 27023655273758784;117996449312431 -51 270236552737587\
    28;-28478759290449 -51 27023655273758721;1706807628645825217239 -75 27023655273758720;10846584\
    6876031 -51 27023655271665664;-95736508680029 -51 27023655271662080;47099580207359 -50 2702365\
    5271661632;-63966913767559 -51 27023655271661576;-24611569325505 -49 27023655271661569;-537674\
    3276763156303915 -75 27023655271661568;80796898656271 -51 27023655269568512;-44484325820729 -5\
    0 27023655269564928;95742670516749 -51 27023655269564480;-39337632625397 -49 27023655269564424;\
    -35472793401239 -51 27023655269564417;-13276776337535288885853 -76 27023655269564416;92789228\
    992767 -50 27023655265374208;-134059883578887 -51 27023655265370624;-65605815244573 -51 270236\
    55265370176;43228220125781 -51 27023655265370120;6391744374927 -47 27023655265370113;-30903333\
    251629625539629 -78 27023655265370112;2237315304893 -47 27023655206653952;3279992594223 -51 27\
    023655206650368;23826566566255 -51 27023655206649920;-13450650773211 -50 27023655206649857;292\
    4561689037203969299 -77 27023655206649856;6097348185313 -50 27023655202459648;-68917043506231 \
    -51 27023655202456064;40549369072425 -51 27023655202455616;-10503382030237 -50 270236552024555\
    60;3351336319245 -49 27023655202455553;-13364349155639372989371 -77 27023655202455552;30683708\
    098661 -51 27023655198265344;-6037587569801 -50 27023655198261760;-7623991152689 -51 270236551\
    98261312;30539235886709 -51 27023655198261249;-3051733873140773070273 -77 27023655198261248;36\
    320712014757 -51 27023655139545088;-875918133163 -51 27023655139541504;-7631131092767 -50 2702\
    3655139541056;1313024666799 -47 27023655139540993;793298562106587957693 -76 27023655139540992;\
    20636409616445 -51 27023655135350784;-37130099214191 -51 27023655135347200;16358572730951 -49 \
    27023655135346752;-621390350471 -49 27023655135346696;-8615052908443 -51 27023655135346689;-12\
    583742735364495561321 -77 27023655135346688;44451359461657 -51 27023655131156480;-116501447473\
    37 -51 27023655131152896;3628800882915 -51 27023655131152448;150157630847 -50 2702365513115238\
    5;-1540184302969664721183 -75 27023655131152384;-3909764746069 -50 27023653528932352;609406683\
    4319 -51 27023653528928320;-1055580100201 -51 27023653528928257;-241059868497938612031 -76 270\
    23653528928256;-1035088472001 -50 27023653126307840;29426289402107 -51 27023653126279168;-4327\
    8884418905 -50 27023653126275584;4485947786889 -49 27023653126275136;-77351935885341 -50 27023\
    653126275080;27928575232291 -51 27023653126275073;3819530261837181123687 -76 27023653126275072;\
    -17966919331961 -51 27023653124182016;3958778893241 -51 27023653124177984;-62698328829201 -5\
    1 27023653124177921;-4888845029890762818423 -76 27023653124177920;-779224791019 -45 2702365312\
    2084864;9567017843559 -50 27023653122080832;-8037776424177 -51 27023653122080776;-156114598407\
    9 -50 27023653122080769;-3051088414098950896125 -75 27023653122080768;-6139090176653 -49 27023\
    653115822080;-15717692832051 -51 27023653115789824;9447649250337 -50 27023653115789376;3391344\
    5405605 -51 27023653115789313;4226634833470925749419 -77 27023653115789312;-14286400960261 -5\
    1 27023653113724928;-5520161878337 -49 27023653113692672;13598016123467 -51 27023653113692224;\
    10132989356525 -51 27023653113692168;-1563815976695 -51 27023653113692161;44243965164905528368\
    71 -77 27023653113692160;11385698342807 -51 27023653059198976;-5552681738573 -51 2702365305917\
    0304;6883132522687 -51 27023653059166720;1423204007867 -51 27023653059166272;22234315720919 -5\
    0 27023653059166209;158432084232085859083 -74 27023653059166208;43523974535907 -51 27023653055\
    004672;19315036129721 -51 27023653054976000;4923677458173 -50 27023653054972416;-2630258650597\
    9 -50 27023653054971968;-3369468383983 -48 27023653054971912;16583447748521 -51 27023653054971\
    905;262735726147339509411 -76 27023653054971904;-1859040872869 -50 27023653050781696;-14202507\
    028389 -51 27023653050777664;-5892672747755 -49 27023653050777601;232105615523965298389 -75 27\
    023653050777600;32593971170887 -51 27023653046616064;13732695750461 -50 27023653046583808;-144\
    7846659183 -50 27023653046583360;-6230661810405 -51 27023653046583304;-53516919694165 -51 2702\
    3653046583297;-16964628342858065686237 -78 27023653046583296;21565348710299 -50 27023653044518\
    912;-11308008034867 -51 27023653044486656;-14329944345619 -51 27023653044486208;1895335849751\
    1 -50 27023653044486145;-4191163961758600615935 -78 27023653044486144;5651894073 -40 270236529\
    24952576;-14089511892167 -50 27023652924948544;3780544578437 -49 27023652924948481;16263566221\
    84640149713 -77 27023652924948480;-10298061278575 -50 27023652912398336;19623987446555 -50 270\
    23652912366080;4447394189307 -51 27023652912365632;-10460590363663 -49 27023652912365576;-1376\
    9814022369 -50 27023652912365569;-6180662603720870432895 -77 27023652912365568;14820435805513 \
    -50 27023652910301184;-12937184915 -47 27023652910268928;-28101787006867 -51 27023652910268480;\
    -7110928110117 -49 27023652910268417;-21681388007034701923 -77 27023652910268416;107008204567\
    1313641571 -75 27023651381448704;8190411204880730948785 -77 27023651381444672;-147071606552148\
    38480177 -77 27023651381444609;535197846746983122422160232155 -103 27023651381444608;-46675729\
    89316406860661 -77 27023650978824192;7080798393671971715431 -76 27023650978795520;841599111375\
    360841895 -75 27023650978791936;-25488310669088239060471 -77 27023650978791488;165626959405713\
    39787385 -77 27023650978791432;1834030440359134760535 -74 27023650978791425;130233565815152259\
    6055520788449 -103 27023650978791424;-3045356240459170076185 -77 27023650976698368;13077471181\
    856279948111 -77 27023650976694336;-52282750094990227542349 -77 27023650976694273;-51107302014\
    63399490726854759381 -103 27023650976694272;5732723641495240306409 -76 27023650974601216;85745\
    3185123659289925 -75 27023650974597184;-6514429154979609274485 -75 27023650974597128;-53291227\
    19722311351505 -75 27023650974597121;-2344294342420461138264904807551 -102 27023650974597120;-\
    10108834742701223104903 -77 27023650968338432;-2515251280019533871541 -77 27023650968306176;34\
    58568858817248361261 -77 27023650968305728;12491599024448852388869 -77 27023650968305665;-7877\
    2707161820556401632169873 -102 27023650968305664;-8210390738899969110933 -77 27023650966241280;\
    -2017723160723471369823 -76 27023650966209024;-3764101556021058397041 -77 27023650966208576;1\
    3002534700165527372295 -77 27023650966208520;1986090220285542480155 -77 27023650966208513;2460\
    52439312793653989322342469 -102 27023650966208512;-1069169940176441461807 -77 2702365091171532\
    8;-499998530867018792619 -75 27023650911686656;10571174841426076580781 -77 27023650911683072;-\
    20809721488753765655713 -77 27023650911682624;26718179644135690635561 -77 27023650911682561;60\
    1584037238278908735898046187 -104 27023650911682560;18319462574787048056853 -76 27023650907521\
    024;11813847756433982216635 -76 27023650907492352;-7678692345293425437617 -77 2702365090748876\
    8;-2099837839655121087841 -75 27023650907488320;-1710430764172575960667 -73 27023650907488264;\
    -16530489186099702404839 -77 27023650907488257;-191625957008463051690336981467 -99 27023650907\
    488256;15468707670147481671657 -77 27023650903298048;-6546206501488156771539 -76 2702365090329\
    4016;7563230825065173107359 -77 27023650903293953;-1328969426038576702816871965161 -103 270236\
    50903293952;-4087141328121675881587 -76 27023650899132416;7222199737845276172413 -77 270236508\
    99100160;-1721481936695311656561 -77 27023650899099712;-6389649527502641968169 -77 27023650899\
    099656;-662007713343863073845 -74 27023650899099649;-1887719147015338379307578916383 -104 2702\
    3650899099648;5152937466066492820483 -77 27023650897035264;-332855310063173714709 -77 27023650\
    897003008;-5606864043589283410361 -77 27023650897002560;-4937465693549542714407 -77 2702365089\
    7002497;6365531633543586826605818687 -99 27023650897002496;1632976811885 -49 27023649233965056;\
    -33338930318221 -51 27023649233961472;2143016866413 -49 27023649233961024;-56219297011191 -5\
    1 27023649233960961;2585131625915651300397 -76 27023649233960960;-154473532954233 -51 27023648\
    831340544;52212404203103 -51 27023648831311872;32701571804439 -51 27023648831308288;-208420979\
    08263 -49 27023648831307840;15454026963173 -48 27023648831307784;515291887575 -44 270236488313\
    07777;-938079835348638204495 -75 27023648831307776;13804314516851 -50 27023648829214720;-51178\
    86124935 -51 27023648829211136;9199837878097 -51 27023648829210688;-169348515141773 -51 270236\
    48829210625;-17525712979218623521251 -77 27023648829210624;74282300075217 -51 2702364882711756\
    8;-11695957569255 -49 27023648827113984;92341748570909 -51 27023648827113536;-14070848743413 -\
    50 27023648827113480;-53197793333681 -50 27023648827113473;-2194015789486670366217 -76 2702364\
    8827113472;1802177168447 -48 27023648820854784;23121473900289 -50 27023648820822528;-338370004\
    75405 -50 27023648820822080;2246422656367 -47 27023648820822017;12511129292500181536011 -77 27\
    023648820822016;-4263693325461 -50 27023648818757632;1027740871701 -46 27023648818725376;-1085\
    1951071483 -50 27023648818724928;3541792487729 -51 27023648818724872;2356682121043 -48 2702364\
    8818724865;3640135105031552222277 -75 27023648818724864;-27897549762525 -50 27023648697122816;\
    1469468571867 -49 27023648697094144;2069181734311 -49 27023648697090560;-62153214765787 -51 27\
    023648697090112;1399124101069 -48 27023648697090049;1729220940262981208041 -76 270236486970900\
    48;101832782018091 -51 27023648692928512;35784845259865 -51 27023648692899840;-61801584300945 \
    -51 27023648692896256;-1092738565451 -50 27023648692895808;-62156768749563 -51 270236486928957\
    52;-59383518000381 -51 27023648692895745;-7014057875770453644297 -78 27023648692895744;1900255\
    2338557 -51 27023648688705536;-3326546601201 -50 27023648688701952;-3218434807903 -49 27023648\
    688701504;-89991063691 -45 27023648688701441;-1344870702649111315951 -78 27023648688701440;-35\
    662332151241 -50 27023648684539904;101643986292029 -51 27023648684507648;35367515402509 -51 27\
    023648684507200;5439970106047 -49 27023648684507144;-11179141506765 -50 27023648684507137;5569\
    471648524187430015 -77 27023648684507136;-6555502447035 -49 27023648680345600;6000264093645 -5\
    1 27023648680313344;-2910512325727 -50 27023648680312896;10476647009719 -50 27023648680312833;\
    -633635251497141599405 -77 27023648680312832;204548799635 -49 27023648629985280;111793848927 -\
    46 27023648629981696;-3374326908805 -50 27023648629981248;921137075535 -46 27023648629981185;-\
    1142457859680711527499 -77 27023648629981184;5879405894425 -49 27023648617431040;-307526774304\
    7 -50 27023648617398784;-2628020175853 -51 27023648617398336;-8164939090031 -50 27023648617398\
    280;-4820445685715 -51 27023648617398273;121623779628976995825 -74 27023648617398272;936446657\
    3437 -50 27023648613236736;12317260746849 -51 27023648613204480;1603686770067 -49 270236486132\
    04032;-8453291349315 -51 27023648613203969;-2243152819683137584571 -77 27023648613203968;19714\
    01188814129612211 -77 27023647086481408;-66483300187355603437 -73 27023647086477824;-127377537\
    7307401359139 -75 27023647086477376;5656174736980648308325 -77 27023647086477313;3682102485333\
    97479971919510717 -103 27023647086477312;-1284492183427911627647 -77 27023646683856896;1136809\
    97244250122091 -75 27023646683828224;3874779293590608255279 -77 27023646683824640;268921262661\
    2978723919 -75 27023646683824192;-3205085712372390372883 -75 27023646683824136;-87964065700608\
    7091241 -76 27023646683824129;-3455307532471981163630942841279 -103 27023646683824128;13085759\
    75604986847027 -76 27023646681731072;-575543150002033336067 -77 27023646681727488;-61076851484\
    4304743811 -74 27023646681727040;3385190898214105053931 -75 27023646681726977;7902524768008776\
    23489950505421 -103 27023646681726976;825556171706677447593 -75 27023646679633920;184877982130\
    887175837 -75 27023646679630336;-2284585953632916795881 -76 27023646679629888;1377822419896008\
    519957 -76 27023646679629832;1565411953143873037059 -76 27023646679629825;31116958512519905544\
    5603329917 -102 27023646679629824;17227765676410923059 -71 27023646673371136;29408577843705830\
    12297 -77 27023646673338880;-4345998955801573150957 -77 27023646673338432;-4700573357171636096\
    811 -77 27023646673338369;212612321736592206924116526177 -103 27023646673338368;57604697527438\
    78397519 -76 27023646671273984;3511721492121245702675 -77 27023646671241728;-14130350952092570\
    92985 -77 27023646671241280;7715057948351856691809 -76 27023646671241224;-16205773036200439729\
    25 -77 27023646671241217;753624298837259718637948071711 -102 27023646671241216;117224758833430\
    10236109 -77 27023646549639168;-161665519598258873213 -73 27023646549610496;-40688447359896032\
    86267 -76 27023646549606912;-37372501734224594139 -77 27023646549606464;-803414613833919857788\
    1 -76 27023646549606401;2021395001703446178578610094545 -104 27023646549606400;-19981683360138\
    2091429 -75 27023646545444864;3044179429361410336369 -77 27023646545416192;8503635640830080915\
    929 -77 27023646545412608;655313813756634531649 -73 27023646545412160"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-2017309554752606974687\
    9 -77 27023646545412104;-716085339722841101015 -74 27023646545412097;-203903742224766924790867\
    8967919 -104 27023646545412096;950346638915220096063 -75 27023646541221888;-225399144837532292\
    1983 -76 27023646541218304;-786140362886111991779 -75 27023646541217856;795520341493192300028\
    5 -77 27023646541217793;-75379597999821425024186922333 -100 27023646541217792;-218773216760451\
    64573613 -77 27023646537056256;178876634820031948829 -77 27023646537024000;-187825688268007484\
    6347 -76 27023646537023552;21044097035759799515047 -77 27023646537023496;117181592584091041671\
    53 -77 27023646537023489;-527468523076459085232190731077 -103 27023646537023488;-8810100219064\
    829435819 -77 27023646532861952;760096086417972737667 -76 27023646532829696;947363109530980405\
    1 -70 27023646532829248;660206412197961463589 -76 27023646532829185;11621551112037942900148933\
    01551 -104 27023646532829184;-4107168257777 -49 27023580514516992;-1640671464261 -48 270235805\
    14484736;-3663841810229 -48 27023580514484288;-22574714275193 -51 27023580514484225;9097459719\
    6738720465 -76 27023580514484224;19325294408295 -51 27023580380299264;5879540453695 -51 270235\
    80380267008;-601558371645 -46 27023580380266560;31278494239759 -51 27023580380266504;287236913\
    86225 -51 27023580380266497;-1539912525226765795833 -77 27023580380266496;-110574668462395 -5\
    1 27023580111863808;100686411445605 -51 27023580111831552;-48454700785909 -51 2702358011183110\
    4;6244250158733 -51 27023580111831048;2211087756411 -48 27023580111831041;27779869012674960332\
    97 -75 27023580111831040;22760956978009 -50 27023580109766656;1011822533991 -50 27023580109734\
    400;19555104127229 -50 27023580109733952;-7604680311645 -51 27023580109733896;-1000999170583 -\
    48 27023580109733889;-77135730533802512481 -75 27023580109733888;15476130940465 -51 2702358010\
    7669504;-2688402577629 -49 27023580107637248;-1147013730749 -51 27023580107636800;-14563930369\
    147 -50 27023580107636744;-5168306528567 -49 27023580107636737;-5547718298246513039469 -77 270\
    23580107636736;-2286201886557 -51 27023580101378048;48379785883145 -51 27023580101345792;-6539\
    133875349 -51 27023580101345344;37797445133913 -51 27023580101345281;998484668658664943301 -7\
    6 27023580101345280;1496611667451 -51 27023580099280896;-4914873545587 -51 27023580099248640;-\
    2765628504129 -49 27023580099248192;-13860399605993 -50 27023580099248136;-11536839138393 -51 \
    27023580099248129;2786121634801956836931 -76 27023580099248128;-34169897838615 -50 27023579977\
    646080;53185915860645 -51 27023579977613824;-62890088998903 -51 27023579977613376;130119637223\
    97 -50 27023579977613313;-1877282292022110981557 -78 27023579977613312;35005664252525 -51 2702\
    3579973451776;-2533438682403 -48 27023579973419520;263222966765 -51 27023579973419072;-1294711\
    4996159 -51 27023579973419016;-2371017408149 -49 27023579973419009;-8927239359861949636293 -7\
    8 27023579973419008;12668845510941 -51 27023579965063168"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 5014).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows).drop
        406).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 406 512 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7017).take 139) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows).drop
        361).take 139 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.one 361 139 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 651
    (certificateNumeral% "702361201363271640713411499973172241156351274917787750619095093733925\
    4803459113860614547124978806042884799968262164548466612422040017171533662568771442446887\
    4624584282832094960016333965778588667570483336231284410472919589192946983477688644550565\
    60415291091162114108910706187320581898516897910241346006818826")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 5014).take 512)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7017).take 139)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice022



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "5047388854829 -48 27023579965030912;64049\
    06690047 -50 27023579965030464;-11552812488865 -51 27023579965030408;-68087975413013 -51 27023\
    579965030401;8177149080313470575749 -78 27023579965030400;6680530326235 -51 27023579960868864;\
    -2924145957695 -49 27023579960836608;-1545804585671 -49 27023579960836160;26355854543233 -51 2\
    7023579960836097;-1413044723712844573495 -76 27023579960836096;-15120390621845 -51 27023579910\
    537216;-2851012569365 -51 27023579910504960;-52215743418997 -51 27023579910504512;152590800418\
    31 -50 27023579910504449;501181042666478577039 -77 27023579910504448;8674485373515 -49 2702357\
    9897954304;25031870821065 -51 27023579897922048;1808966916715 -47 27023579897921600;-303648628\
    09819 -50 27023579897921544;-38844169285393 -51 27023579897921537;-531026475243366165609 -76 2\
    7023579897921536;13305429764489 -51 27023579893760000;-82168949605 -48 27023579893727744;-1109\
    2094844153 -51 27023579893727296;780552834463 -51 27023579893727233;-1311043500739728609419 -7\
    6 27023579893727232;-3468654210393 -49 27023578367033344;53217298320605 -51 27023578367001088;\
    -24934840303905 -51 27023578367000640;540939518237 -51 27023578367000577;172143222378235184048\
    7 -76 27023578367000576;34297950939185 -49 27023578232815616;-100731232971653 -51 270235782327\
    83360;32867732313517 -50 27023578232782912;38240237828197 -50 27023578232782856;-953443393517\
    5 -49 27023578232782849;10036563866942955827667 -77 27023578232782848;115239596413915 -51 2702\
    3577964380160;-72059668350751 -51 27023577964347904;862054688443 -46 27023577964347456;-260204\
    76073785 -50 27023577964347400;-116065109573497 -51 27023577964347393;251752285579223242905 -7\
    2 27023577964347392;11116596292067 -49 27023577962283008;-74343970805805 -51 27023577962250752;\
    -28621558650217 -51 27023577962250304;-2309244522617 -49 27023577962250248;-88215341986655 -5\
    1 27023577962250241;-24067658355965902414737 -77 27023577962250240;-88799144987353 -51 2702357\
    7960185856;-46903404349509 -50 27023577960153600;48203575973741 -49 27023577960153152;-2066148\
    6510849 -50 27023577960153096;-811233745439 -51 27023577960153089;-29179407137431369544271 -7\
    7 27023577960153088;47948106166877 -51 27023577953894400;-865569624919 -44 27023577953862144;5\
    3002203257831 -50 27023577953861696;-7244445906983 -51 27023577953861633;-12233323206416048462\
    817 -76 27023577953861632;-60882066648331 -51 27023577951797248;-57050880689069 -51 2702357795\
    1764992;18200297184013 -48 27023577951764544;-36720242792727 -48 27023577951764488;-1201295717\
    0729 -49 27023577951764481;-32769635841703728796647 -77 27023577951764480;117852364465835 -51 \
    27023577830162432;-52003683569321 -50 27023577830130176;-14654788714461 -49 27023577830129728;\
    158495390700047 -51 27023577830129665;1375471065584309033577 -78 27023577830129664;14937560124\
    6163 -51 27023577825968128;-56755254957729 -50 27023577825935872;-26867708546511 -51 270235778\
    25935424;-7399818894265 -49 27023577825935368;-494317432443 -50 27023577825935361;-46126751112\
    8031513281 -77 27023577825935360;16475399018503 -48 27023577817579520;-258605998381809 -51 270\
    23577817547264;68788158403025 -51 27023577817546816;-49072717301629 -51 27023577817546760;-104\
    323886673155 -51 27023577817546753;-75852607317409034872339 -78 27023577817546752;130500936708\
    537 -51 27023577813385216;-28769480157661 -50 27023577813352960;-981804110357 -50 270235778133\
    52512;-14324378361177 -51 27023577813352449;-8548630729614254521287 -78 27023577813352448;-353\
    8094327071 -49 27023236917133312;-11747453008291 -50 27023236917101056;-15142188047545 -51 270\
    23236917100608;-25264350623097 -50 27023236917100552;8869580153029 -49 27023236917100545;-4898\
    9252398858287243 -76 27023236917100544;24243662419 -47 27023236782915584;1730494137759 -48 270\
    23236782883328;-973325104099 -51 27023236782882880;15663132020881 -49 27023236782882824;-49907\
    067982503 -51 27023236782882817;-53651011055074371393 -71 27023236782882816;5571127500357 -49 \
    27023236715806720;-423315005751 -51 27023236715774464;-10136014180919 -50 27023236715774016;-3\
    115813863399 -49 27023236715773960;28512949140091 -51 27023236715773953;302274432707358580314\
    3 -77 27023236715773952;-9158794618405 -50 27023236648697856;7313117343661 -49 270232366486656\
    00;-53664034178723 -51 27023236648665152;-830920740239 -50 27023236648665096;222183473793 -47 \
    27023236648665089;2027157286192854202023 -77 27023236648665088;-67352546829681 -51 27023236581\
    588992;58772164898037 -51 27023236581556736;-6989746147533 -48 27023236581556288;-979632989698\
    5 -51 27023236581556232;59621098085077 -51 27023236581556225;-2444904043699354672617 -77 27023\
    236581556224;15099158683101 -51 27023236577394688;4447702288751 -51 27023236577362432;88286572\
    60517 -51 27023236577361984;19782521862537 -51 27023236577361928;-8303574643077 -51 2702323657\
    7361921;482234840143101929247 -77 27023236577361920;6458812029903 -49 27023236575297536;-13355\
    243566435 -50 27023236575265280;50989224055067 -51 27023236575264832;-5835706792699 -49 270232\
    36575264776;-2031701147711 -46 27023236575264769;-2840101289975636166753 -75 27023236575264768;\
    7010245551215 -51 27023236573200384;-3349185374847 -49 27023236573168128;1446432571383 -49 27\
    023236573167680;-16698921225843 -51 27023236573167624;-32997368860893 -51 27023236573167617;-2\
    49678124491911800503 -76 27023236573167616;46194803640183 -51 27023236571103232;5941036026685 \
    -50 27023236571070976;-53102830237267 -51 27023236571070528;-6705129028751 -49 270232365710704\
    72;15529118006449 -51 27023236571070465;7578575039420704948083 -77 27023236571070464;-13951716\
    055475 -49 27023236514480128;55704563794781 -51 27023236514447872;-26332565740305 -50 27023236\
    514447424;15749310869027 -51 27023236514447368;-6724960318647 -51 27023236514447361;4953544016\
    407755121899 -77 27023236514447360;23808218146249 -50 27023236510285824;-3339392910649 -49 270\
    23236510253568;-2123739734301 -49 27023236510253120;-3375937454069 -48 27023236510253064;-1996\
    851648237 -50 27023236510253057;546410760009130195725 -77 27023236510253056;5898466060563 -49 \
    27023236508188672;-21267741314703 -51 27023236508156416;1266779939325 -46 27023236508155968;-5\
    981167409949 -50 27023236508155912;-23830399105899 -51 27023236508155905;-79788135227520960504\
    81 -77 27023236508155904;9578746859509 -51 27023236506091520;13591780683413 -50 27023236506059\
    264;511953462467 -46 27023236506058816;-4158967321479 -48 27023236506058760;-8412846599463 -5\
    1 27023236506058753;460958491643960638965 -75 27023236506058752;-5132668160753 -51 27023236503\
    994368;39488587662807 -51 27023236503962112;-5693560720245 -49 27023236503961664;-125959809904\
    13 -51 27023236503961608;-27018616893597 -50 27023236503961601;10893358488803230817013 -77 270\
    23236503961600;2350171707783 -51 27023236501897216;5330844194967 -49 27023236501864960;3365434\
    988655 -51 27023236501864512;32082018402217 -51 27023236501864456;-9495957800799 -50 270232365\
    01864449;4290068929936997942553 -77 27023236501864448;2254490559169 -50 27023236380262400;-159\
    18072937927 -51 27023236380230144;173132455623 -44 27023236380229696;-11699922810283 -51 27023\
    236380229640;4899750173637 -49 27023236380229633;6635765179992770306853 -78 27023236380229632;\
    316122839211 -49 27023236376068096;2445058633665 -48 27023236376035840;20736024771725 -51 2702\
    3236376035392;-52989492569755 -51 27023236376035336;8093318882577 -50 27023236376035329;-26488\
    44439148662411227 -78 27023236376035328;11176666762775 -49 27023236373970944;-27132358970657 -\
    50 27023236373938688;-9596558693103 -51 27023236373938240;10909485193325 -50 27023236373938184;\
    3035044073029 -49 27023236373938177;-3592809871182227250289 -77 27023236373938176;7190630962\
    7 -45 27023236371873792;773465106399 -49 27023236371841536;-6837312344797 -50 2702323637184108\
    8;4815471340141 -50 27023236371841032;31806390464853 -51 27023236371841025;-927378445866153837\
    8467 -78 27023236371841024;2484370772063 -50 27023236369776640;12356162099455 -49 270232363697\
    44384;7512978389657 -49 27023236369743936;-32130855958643 -51 27023236369743880;3542846805011 \
    -49 27023236369743873;-13818074042766739807345 -78 27023236369743872;-15926689127011 -49 27023\
    236367679488;2150387679937 -50 27023236367647232;9470831262881 -49 27023236367646784;613414907\
    7533 -48 27023236367646728;-20191920238323 -50 27023236367646721;-2922154108568515422411 -78 2\
    7023236367646720;9784744446861 -51 27023236363485184;-4362550183679 -48 27023236363452928;2900\
    042075441 -51 27023236363452480;13695961342751 -51 27023236363452424;-37767290650147 -51 27023\
    236363452417;2386699796991039578205 -76 27023236363452416;-160940987097 -48 27023236313153536;\
    -1242749624895 -51 27023236313121280;-3117467824137 -47 27023236313120832;1676905603243 -48 27\
    023236313120776;15767050063553 -51 27023236313120769;483592511599836314949 -77 270232363131207\
    68;5680460451751 -51 27023236302667776;14292066067155 -51 27023236302635520;35438572987161 -5\
    1 27023236302635072;-15839646384121 -50 27023236302635016;-8796030943227 -49 27023236302635009;\
    -935898995584731550827 -76 27023236302635008;7197026291995 -49 27023236300570624;-27431789604\
    67 -49 27023236300538368;7052638518797 -51 27023236300537920;-35002191968629 -51 2702323630053\
    7864;-4309799789679 -49 27023236300537857;-1669463990617644904137 -77 27023236300537856;188206\
    70080393 -51 27023236296376320;-7335185805429 -49 27023236296344064;-690360317859 -48 27023236\
    296343616;-2687519033625 -50 27023236296343560;-4325989596005 -50 27023236296343553;1923484467\
    097377226117 -78 27023236296343552;8651185643395 -49 27023234769649664;-32712721969635 -50 270\
    23234769617408;-38445771327693 -50 27023234769616960;-51420082896537 -50 27023234769616904;669\
    41747897631 -51 27023234769616897;3344182441022135971713 -76 27023234769616896;-9783832706408\
    1 -51 27023234635431936;103965689929619 -51 27023234635399680;-27178254517927 -51 270232346353\
    99232;185615537270081 -51 27023234635399176;-22838479279921 -49 27023234635399169;-69789186394\
    46469930123 -76 27023234635399168;-16694685546343 -50 27023234568323072;2829619749967 -51 2702\
    3234568290816;-1652690741221 -51 27023234568290368;55702040584611 -51 27023234568290312;-16204\
    71556619 -50 27023234568290305;-10227744138025637863185 -77 27023234568290304;-15262320939269 \
    -51 27023234501214208;2889467248497 -51 27023234501181952;-132741147402731 -51 270232345011815\
    04;-46897542914631 -51 27023234501181448;111740417289327 -51 27023234501181441;106067730503778\
    347577 -72 27023234501181440;-171753741938887 -51 27023234434105344;101359572960737 -51 270232\
    34434073088;-35392113274767 -51 27023234434072640;-83687191771011 -51 27023234434072584;931557\
    95148399 -51 27023234434072577;-8302349940892554572025 -77 27023234434072576;111345089030743 -\
    51 27023234429911040;-483027643749 -48 27023234429878784;-23787535951347 -51 27023234429878336;\
    -1640362077965 -48 27023234429878280;-45714708070895 -51 27023234429878273;141618832977850860\
    79671 -77 27023234429878272;43498760227225 -51 27023234427813888;33750465449135 -51 2702323442\
    7781632;-5113720202979 -50 27023234427781184;-24894464557183 -51 27023234427781128;69265417088\
    493 -51 27023234427781121;8730150356931461972241 -76 27023234427781120;32261775348151 -51 2702\
    3234425716736;-1300144361937 -50 27023234425684480;9659957504191 -48 27023234425684032;-111308\
    542250787 -51 27023234425683976;-972751796165 -47 27023234425683969;-185432815305189181821 -7\
    5 27023234425683968;28679925206141 -50 27023234423619584;22508820901387 -50 27023234423587328;\
    -15006327607217 -51 27023234423586880;-13222053753759 -50 27023234423586824;-9277711368675 -4\
    8 27023234423586817;1104290861102752005501 -73 27023234423586816;-39650217338843 -49 270232343\
    66996480;6711676563789 -47 27023234366964224;-57510402637501 -51 27023234366963776;13968908069\
    597 -50 27023234366963720;14958394117547 -49 27023234366963713;-643677273299081946561 -73 2702\
    3234366963712;116058486448045 -51 27023234362802176;1687818845859 -51 27023234362769920;-58226\
    717672231 -51 27023234362769472;-39574021808287 -50 27023234362769416;-41817390914917 -51 2702\
    3234362769409;5190953996789402438415 -76 27023234362769408;13876543978283 -50 2702323436070502\
    4;37369992892943 -51 27023234360672768;-47050100385693 -50 27023234360672320;3592961619097 -5\
    0 27023234360672264;8286058973599 -49 27023234360672257;4381730894643200862855 -76 27023234360\
    672256;6024739884697 -51 27023234358607872;3012830113715 -47 27023234358575616;16760519769273 \
    -50 27023234358575168;-28260792000783 -49 27023234358575112;-12402340326139 -51 27023234358575\
    105;-7947034513541653442367 -77 27023234358575104;161462613638557 -51 27023234356510720;246206\
    99764203 -49 27023234356478464;-48769058385755 -50 27023234356478016;3343649788523 -51 2702323\
    4356477960;-89002808505867 -51 27023234356477953;4733622789868278291531 -75 27023234356477952;\
    11876110889259 -49 27023234354413568;3539212471025 -51 27023234354381312;24066868868369 -50 27\
    023234354380864;-13570602164509 -49 27023234354380808;-40294874022879 -51 27023234354380801;40\
    34173925992861905891 -77 27023234354380800;-4113568560951 -51 27023234232778752;2583310467591\
    1 -51 27023234232746496;-53532133155145 -51 27023234232746048;49844154614961 -51 2702323423274\
    5992;-27065867056509 -51 27023234232745985;13122557463243147995959 -78 27023234232745984;27621\
    87352645 -48 27023234228584448;27565953324969 -50 27023234228552192;611202429045 -51 270232342\
    28551744;-11814507283789 -50 27023234228551688;14468152701293 -49 27023234228551681;3553218030\
    3481819265 -77 27023234228551680;-25693183082851 -50 27023234226487296;22061922075679 -49 2702\
    3234226455040;16742563875759 -51 27023234226454592;-7199851884619 -48 27023234226454536;-32283\
    93446811 -49 27023234226454529;3920920127444539672537 -77 27023234226454528;46988552220221 -5\
    1 27023234224390144;-44934609019949 -51 27023234224357888;-4697610266909 -49 27023234224357440;\
    48353655794869 -51 27023234224357384;-29198586337179 -51 27023234224357377;-11711402869757921\
    402605 -78 27023234224357376;-2495731925309 -47 27023234222292992;33801602392427 -51 270232342\
    22260736;46964204021937 -50 27023234222260288;-43297486083623 -50 27023234222260232;-534702103\
    57109 -51 27023234222260225;-1024339174199979163035 -77 27023234222260224;8306234817165 -50 27\
    023234220195840;-57320921387269 -51 27023234220163584;-22496504393123 -51 27023234220163136;-1\
    27486446919785 -51 27023234220163080;-5838080273885 -50 27023234220163073;-2629643383852153631\
    2965 -78 27023234220163072;72123016825335 -51 27023234216001536;-34591258452193 -50 2702323421\
    5969280;-13842416339463 -51 27023234215968832;29646953402899 -51 27023234215968776;-4573013173\
    781 -50 27023234215968769;-4748125371647566455683 -78 27023234215968768;-1401636346843 -51 270\
    23103773147136;-32169916857993 -50 27023103773114880;16452082630383 -51 27023103773114432;-953\
    64064466129 -51 27023103773114376;13545787821163 -49 27023103773114369;1415988712821697836794\
    7 -77 27023103773114368;-18326456455045 -51 27023103638929408;-51321065109655 -51 270231036388\
    97152;44627007736035 -51 27023103638896704;79166728717703 -51 27023103638896648;-899044686565\
    7 -51 27023103638896641;-5268514173008632689507 -77 27023103638896640;-8777373568301 -51 27023\
    103504711680;4200355928857 -49 27023103504679424;-26552748162463 -51 27023103504678976;-520426\
    60026397 -50 27023103504678920;49108884247105 -51 27023103504678913;-3044400321180232338051 -7\
    7 27023103504678912;-3220095059693 -47 27023103437602816;-1397352442137 -46 27023103437570560;\
    11142696632097 -51 27023103437570112;14202020214045 -49 27023103437570056;-39206638258571 -50 \
    27023103437570049;-18926760384099011756403 -77 27023103437570048;41098622885651 -51 2702310343\
    3408512;-28193510377483 -51 27023103433376256;17579275147777 -51 27023103433375808;-2835465300\
    23 -50 27023103433375752;4299561805071 -51 27023103433375745;-955480151861080615497 -77 270231\
    03433375744;-46593007598053 -51 27023103429214208;-8560306407607 -50 27023103429181952;1657173\
    1979435 -50 27023103429181504;-1814182776277 -49 27023103429181448;169475017401163 -51 2702310\
    3429181441;15435818560377020423709 -77 27023103429181440;16928120341577 -49 27023103427117056;\
    -2284933884995 -51 27023103427084800;24495926053941 -49 27023103427084352;-62738457276145 -51 \
    27023103427084296;69261062600603 -49 27023103427084289;6783286758073582550703 -75 270231034270\
    84288;-115351387073195 -51 27023103370493952;17867770085029 -51 27023103370461696;762406081345\
    5 -48 27023103370461248;-5653635397917 -47 27023103370461192;51129642352899 -50 27023103370461\
    185;-584836456929679903221 -72 27023103370461184;46833679987527 -50 27023103366299648;43263732\
    482323 -51 27023103366267392;9942170883021 -51 27023103366266944;-285184079635 -48 27023103366\
    266888;-25131799137909 -51 27023103366266881;3145815603747087224499 -77 27023103366266880;-575\
    8334301817 -48 27023103362105344;-31270008398995 -50 27023103362073088;21417760218155 -49 2702\
    3103362072640;23621798204869 -49 27023103362072584;65506938555653 -50 27023103362072577;278518\
    2415398197817093 -76 27023103362072576;-385994025095 -46 27023103360008192;-153150516924011 -5\
    1 27023103359975936;111543984389739 -51 27023103359975488;-30170388700351 -49 2702310335997543\
    2;45584710076907 -50 27023103359975425;12015035292819881041629 -77 27023103359975424;318299122\
    23875 -51 27023103357911040;4648847655581 -50 27023103357878784;3151144874317 -47 270231033578\
    78336;10656794203279 -49 27023103357878280;-2557717164001 -49 27023103357878273;81983290951827\
    1891515 -73 27023103357878272;4561234393483 -51 27023103303385088;-1331185807927 -51 270231033\
    03352832;-20532425481961 -51 27023103303352384;16072840543191 -49 27023103303352328;4616009226\
    9703 -51 27023103303352321;-31250109971084132630741 -78 27023103303352320;866112342465 -49 270\
    23103299190784;-1200199154323 -48 27023103299158528;-1375136643553 -51 27023103299158080;54412\
    7887451 -48 27023103299158024;12734557845239 -50 27023103299158017;-9496876718934247741773 -7\
    8 27023103299158016;-31291004565697 -49 27023103294996480;29153982983649 -51 27023103294964224;\
    26647540276939 -50 27023103294963776;-21095655830229 -51 27023103294963720"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-9537662184033 -4\
    9 27023103294963713;6534784403412368754823 -78 27023103294963712;-1038696526757 -48 2702310329\
    2899328;-68254543267937 -51 27023103292867072;3176153810263 -49 27023103292866624;224671306704\
    7 -46 27023103292866568;42072034311907 -51 27023103292866561;22406611916349018380249 -78 27023\
    103292866560;18833657692397 -51 27023103290802176;-68630049183747 -51 27023103290769920;249581\
    36019019 -51 27023103290769472;85838629324967 -51 27023103290769416;102456946865185 -51 270231\
    03290769409;7426392688915252947719 -78 27023103290769408;-68384525756843 -51 27023103288705024;\
    1953438842991 -48 27023103288672768;30723261409743 -50 27023103288672320;3481026227329 -48 27\
    023103288672264;-1967481503553 -51 27023103288672257;-814024446312957771185 -76 27023103288672\
    256;-22306873329093 -50 27023103169167360;-4739356500713 -50 27023103169135104;41663848951843 \
    -50 27023103169134656;-25281004928175 -50 27023103169134600;16184109370399 -49 270231031691345\
    93;-726875841556744920495 -74 27023103169134592;21650629841583 -50 27023103158681600;-70613352\
    416107 -51 27023103158649344;-1174481054965 -49 27023103158648896;28973825152659 -51 270231031\
    58648840;33832317718651 -51 27023103158648833;12684062185953144084735 -77 27023103158648832;29\
    58986980137 -48 27023103156584448;-36597095785087 -51 27023103156552192;12621564614351 -49 270\
    23103156551744;197827536883 -51 27023103156551688;55903741304151 -51 27023103156551681;2769995\
    580629075804733 -75 27023103156551680;-26651677898059 -50 27023103154487296;-1123250867279 -5\
    1 27023103154455040;34353049503105 -51 27023103154454592;15447626670367 -50 27023103154454536;\
    -16073446303435 -51 27023103154454529;-336570346699943967125 -78 27023103154454528;-1564035750\
    39939 -51 27023101491445760;362420070304995 -51 27023101491413504;135537404547477 -51 27023101\
    491413000;-199511013224205 -51 27023101491412993"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 5526).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows).drop
        406).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 406 512
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7156).take 167) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows).drop
        500).take 167 := by
  have h := PrefixCheck000325.two 500 167 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.prefixPageLength
      (by decide)
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 679
    (certificateNumeral% "112465570204527364251868467293104584601649689204586609304607738502067\
    4966615916434494768083859200992293301811345532419678027135626328287142243866938631264401\
    4414996873451215264767441974137786016416944246346099490941202375563518854565958025642656\
    4536802895867484249250504902707683963803514334155749666796470432")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 5526).take 512)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7156).take 167)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice023



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-36691162702283959307529 -77 270231014914\
    12992;35976582633207 -51 27023101487251456;74536953422723 -51 27023101487222784;-2879141387594\
    9 -49 27023101487218752;-64156450932199 -51 27023101487218696;1546208305939 -48 27023101487218\
    689;2199734105343854706081 -76 27023101487218688;-101184190160397 -49 27023101353033728;132771\
    659518871 -51 27023101353005056;50729079917075 -50 27023101353001024;195137339862301 -50 27023\
    101353000968;-88548709058385 -50 27023101353000961;-29507538602624532320871 -76 27023101353000\
    960;-54534275249495 -51 27023101285924864;-87334561384669 -51 27023101285896192;-2335341555525\
    61 -50 27023101285892608;95151175852863 -51 27023101285892160;456425787632335 -51 270231012858\
    92104;116868944842577 -49 27023101285892097;57086587647180209628237 -77 27023101285892096;2421\
    60075610629 -51 27023101281730560;-379874501976233 -51 27023101281698304;461720187921089 -51 2\
    7023101281697800;932319265677857 -51 27023101281697793;7956612818936751856887 -73 270231012816\
    97792;-30859498669851 -49 27023101279633408;41613542034391 -50 27023101279601152;766730083366\
    7 -51 27023101279600648;1920794144971 -46 27023101279600641;-5557164018061442165379 -77 270231\
    01279600640;-42630307518737 -50 27023101155901440;-132083501826861 -50 27023101155872768;23301\
    4734519381 -51 27023101155869184;173862518354235 -49 27023101155868736;71100524666183 -50 2702\
    3101155868680;-16260812140169 -51 27023101155868673;32210995677415387647931 -76 27023101155868\
    672;-680628105305237 -51 27023101151707136;91707263838653 -50 27023101151678464;10431016315157\
    5 -51 27023101151674880;467322396838659 -51 27023101151674432;-18344664031735 -49 270231011516\
    74376;25147837452003 -51 27023101151674369;-28008033418655803201601 -77 27023101151674368;-605\
    116212331335 -51 27023101147512832;-264716089060417 -50 27023101147484160;6295685254749 -48 27\
    023101147480576;617179835661929 -51 27023101147480128;371034676878025 -51 27023101147480072;56\
    6205337025361 -51 27023101147480065;90683370979727456491073 -77 27023101147480064;154971718149\
    23 -50 27023101145415680;-322287820945879 -51 27023101145387008;-85809458382511 -50 2702310114\
    5383424;334499926306659 -51 27023101145382976;223686613732789 -50 27023101145382920;2226095898\
    87483 -51 27023101145382913;34326353714253254698933 -76 27023101145382912;-332551417050045 -5\
    1 27023101143318528;-44789404857735 -50 27023101143286272;365220743529153 -50 2702310114328576\
    8;205962219383407 -51 27023101143285761;40311454067317907539833 -77 27023101143285760;-2101455\
    06447643 -51 27023101141221376;-43232697456541 -49 27023101141192704;56488026851575 -51 270231\
    01141189120;148926770636515 -49 27023101141188672;-77896429062467 -51 27023101141188616;504859\
    23601519 -50 27023101141188609;36208777202677137357615 -76 27023101141188608;19291266668091 -5\
    1 27023090754027520;-1639281187729 -50 27023090753998848;66315318364243 -51 27023090753994816;\
    -35314153247865 -51 27023090753994760;-10697466023287 -50 27023090753994753;748464466180083403\
    569 -74 27023090753994752;6272106977863 -48 27023090749833216;-63427318822265 -51 270230907498\
    04544;-14235106049043 -51 27023090749800512;7200816938953 -51 27023090749800456;-5626613643030\
    9 -51 27023090749800449;6160127056537669624227 -76 27023090749800448;7128446373879 -51 2702309\
    0615615488;4322660100969 -49 27023090615586816;6968666447823 -48 27023090615582784;-2920570794\
    5713 -51 27023090615582728;10593982172981 -51 27023090615582721;-15021966053689709751 -73 2702\
    3090615582720;-25855458084037 -50 27023090552700928;-33557793003397 -51 27023090552672256;6050\
    074986239 -51 27023090552668224;16327265292995 -51 27023090552668168;-150738458956719 -51 2702\
    3090552668161;-575342819020863547017 -72 27023090552668160;-77853342628961 -51 270230905485066\
    24;-57147132795059 -51 27023090548477952;9559040413671 -51 27023090548473920;51012340129913 -5\
    1 27023090548473864;-694507705051 -46 27023090548473857;-19583061317174006365077 -77 270230905\
    48473856;17969993216771 -50 27023090544312320;-14854717965727 -51 27023090544283648;-198440499\
    84075 -51 27023090544279616;3179462715625 -47 27023090544279560;-47726534026511 -51 2702309054\
    4279553;-2425618175164343054805 -76 27023090544279552;29242464616763 -51 27023090542215168;955\
    1826941361 -50 27023090542186496;-56436543046693 -51 27023090542182464;17165167048609 -50 2702\
    3090542182408;74093642987273 -51 27023090542182401;12391555231751744287785 -77 270230905421824\
    00;19456119132367 -49 27023090418483200;-17485559804607 -50 27023090418454528;-4611952854743 -\
    49 27023090418450496;41013493839905 -50 27023090418450440;-5990711597103 -47 27023090418450433;\
    -1253915023823652709701 -75 27023090418450432;-68490839256953 -51 27023090414288896;-18427068\
    96035 -51 27023090414260224;-12998595640465 -48 27023090414256192;17670848588679 -50 270230904\
    14256136;41635955542665 -51 27023090414256129;-11730641252872209748899 -77 27023090414256128;2\
    0492134168997 -50 27023090410094592;-5069234731873 -50 27023090410065920;-36604107997437 -51 2\
    7023090410061888;1812088514303 -49 27023090410061832;-53794950794751 -51 27023090410061825;-12\
    54624634312956061155 -75 27023090410061824;-3475453195281 -51 27023090407997440;3256893146193\
    9 -51 27023090407968768;-13748341242463 -50 27023090407964736;-131197063740511 -51 27023090407\
    964680;-27595130411133 -51 27023090407964673;600520569521450062485 -75 27023090407964672;-3315\
    3425865631 -51 27023090403803136;2610899246253 -51 27023090403774464;8091716267613 -51 2702309\
    0403770432;5254399022735 -49 27023090403770376;15039812653271 -51 27023090403770369;1224250461\
    84529185825 -74 27023090403770368;9735421899249 -51 27023090347180032;7961958123395 -51 270230\
    90347151360;5457423136801 -50 27023090347147328;-7514571812663 -49 27023090347147272;-88893273\
    703 -49 27023090347147265;-625609201221092302851 -76 27023090347147264;13557930909743 -51 2702\
    3090340888576;226054014927 -45 27023090340859904;588140582493 -49 27023090340855872;5253449448\
    353 -51 27023090340855816;7327990662907 -51 27023090340855809;-1213323710886195474111 -77 2702\
    3090340855808;18992167786915 -51 27023090336694272;-2761496001851 -49 27023090336665600;-10016\
    206585843 -50 27023090336661568;10009810158801 -50 27023090336661512;-382888832869 -45 2702309\
    0336661505;-686847706717594131255 -77 27023090336661504;103360202020165 -51 27023090284265472;\
    -23745614826781 -49 27023090284236800;-57957393887 -48 27023090284232768;-30902197214097 -51 2\
    7023090284232712;35446060975585 -51 27023090284232705;-1027049592994486338443 -76 270230902842\
    32704;3435838072573 -47 27023090280071168;-42881195633199 -50 27023090280042496;-181912348816\
    9 -47 27023090280038464;-16814388542581 -51 27023090280038408;41673161533463 -50 2702309028003\
    8401;1873269832465387337121 -78 27023090280038400;28763291746459 -50 27023090275876864;-208020\
    16941637 -50 27023090275848192;-9296417599901 -50 27023090275844160;-10352560249197 -50 270230\
    90275844104;7890015843315 -49 27023090275844097;-6021273669151245555821 -78 27023090275844096;\
    -3779329087939 -49 27023090273779712;70153940435181 -51 27023090273751040;-55598129664463 -51 \
    27023090273747008;26304768933581 -50 27023090273746952;-18645172881115 -51 27023090273746945;3\
    413980829491301216417 -77 27023090273746944;-1611194354593 -47 27023090269585408;-616382027389\
    7 -50 27023090269556736;3534393454871 -51 27023090269552704;-10158286430671 -50 27023090269552\
    648;-30861965175995 -51 27023090269552641;-2793723173388174593559 -77 27023090269552640;890146\
    205445 -47 27023090267488256;6197300404959 -50 27023090267459584;12004167314921 -51 2702309026\
    7455552;4509092917353 -50 27023090267455496;2456962356153 -51 27023090267455489;-2952724668141\
    632277219 -77 27023090267455488;18075579929765 -51 27023090265391104;-4525160153199 -51 270230\
    90265362432;-21719693711731 -51 27023090265358400;9654902384743 -51 27023090265358344;-1945929\
    0111877 -51 27023090265358337;4525894326679464056843 -78 27023090265358336;-94515165115095 -5\
    1 27023086257733632;272003802967 -48 27023086257704960;251129829684359 -51 27023086257701376;-\
    62987394649495 -50 27023086257700928;178180337771719 -51 27023086257700872;-328134460932225 -5\
    0 27023086257700865;-29361943063818047227545 -76 27023086257700864;944754352285 -45 2702308625\
    3510656;92160923916345 -51 27023086253506624;-31499700262375 -49 27023086253506561;-1822994210\
    5809663500271 -77 27023086253506560;41778534525561 -50 27023086247247872;-206462733471013 -51 \
    27023086247219200;-101593323686041 -50 27023086247215616;-162597712010783 -51 2702308624721516\
    8;61241596554893 -49 27023086247215112;-158652492071853 -51 27023086247215105;-964497265038793\
    42503 -70 27023086247215104;119634903834805 -51 27023086123515904;-39826703455289 -48 27023086\
    123487232;-348043194328697 -51 27023086123483200;389860646716623 -51 27023086123483144;-101621\
    061713901 -49 27023086123483137;-35029501178418412481907 -76 27023086123483136;-7895440799072\
    7 -50 27023086119321600;73947259576773 -50 27023086119292928;-52149460989045 -48 2702308611928\
    9344;291131251608317 -51 27023086119288896;-414127477060305 -51 27023086119288840;490030499052\
    71 -51 27023086119288833;-1903353093070847400801 -77 27023086119288832;88510777401999 -51 2702\
    3086115098624;-107653714391415 -49 27023086115094592;21093234715267 -51 27023086115094529;-311\
    85681995598909591267 -76 27023086115094528;-16465519822585 -49 27023086113030144;-588973850871\
    5 -51 27023086113001472;181385754828197 -50 27023086112997888;-162104151772253 -50 27023086112\
    997440;48883422332265 -49 27023086112997384;-49792243816949 -48 27023086112997377;-43751313640\
    373207895663 -77 27023086112997376;-77096491293507 -50 27023086108835840;-15903232636347 -50 2\
    7023086108807168;-172185765207461 -50 27023086108803136;64767788974421 -50 27023086108803080;-\
    4402859327247 -51 27023086108803073;-16845279682392067080447 -77 27023086108803072;73167367077\
    1 -44 27023085989269504;18834121090587 -50 27023085989265472;29815301591287 -51 27023085989265\
    409;-276420791573380124829 -71 27023085989265408;81059577222657 -50 27023085978812416;83279055\
    088641 -51 27023085978783744;-21288283642807 -51 27023085978780160;-141299111641149 -51 270230\
    85978779712;443275319935107 -51 27023085978779656;-610116046046273 -51 27023085978779649;-1597\
    806821295873883877 -73 27023085978779648;-321614875838519 -51 27023085974618112;26717943624245\
    7 -51 27023085974589440;-38463400093503 -51 27023085974585856;-6436648508311 -48 2702308597458\
    5408;86871906754245 -50 27023085974585352;-64146012721757 -49 27023085974585345;-2831892860594\
    9194770049 -76 27023085974585344;96946349734147 -51 27023085970395136;-1637194190913 -50 27023\
    085970391104;-24830294988135 -50 27023085970391041;-7898695099684989623417 -77 270230859703910\
    40;37227976571709 -51 27023022034550784;-5135794369465 -51 27023022034522112;2519034357675 -4\
    8 27023022034518080;6354640192121 -51 27023022034518024;-24254631048433 -51 27023022034518017;\
    409299152859628994781 -77 27023022034518016;10087235616225 -49 27023022030356480;-122535772029\
    21 -49 27023022030327808;14422998354031 -51 27023022030323776;-78540946538121 -51 270230220303\
    23720;42927784695595 -50 27023022030323713;-5471537408317101818697 -77 27023022030323712;74130\
    81073329 -51 27023021833224192;-1742496257045 -51 27023021833195520;-4816886490227 -51 2702302\
    1833191488;39477320507155 -51 27023021833191432;2626858870111 -47 27023021833191425;-928903446\
    907940015421 -77 27023021833191424;5330964166647 -50 27023021829029888;-5058589400131 -49 2702\
    3021829001216;-76110311542177 -51 27023021828997184;-27013827290899 -50 27023021828997128;-193\
    519699162885 -51 27023021828997121;3613587538219939445529 -76 27023021828997120;-4360770352319\
    7 -50 27023021822738432;-4768463864701 -50 27023021822709760;-53426487693435 -51 2702302182270\
    5728;1799959697789 -47 27023021822705672;-27357285869743 -51 27023021822705665;537832672077926\
    0440647 -77 27023021822705664;12394175471817 -51 27023021631897600;-38023573474079 -51 2702302\
    1631868928;-21977870434343 -50 27023021631865344;-5998200295689 -50 27023021631864840;47737052\
    3555 -46 27023021631864833;-1757826440421265457607 -75 27023021631864832;2377000623561 -49 270\
    23021627703296;-13114837580801 -51 27023021627674624;80981830013733 -51 27023021627671040;1085\
    70845988375 -51 27023021627670592;-202670628415049 -51 27023021627670536;-9727385720593 -48 27\
    023021627670529;447453413508346031241 -75 27023021627670528;19732249380581 -51 270230216214118\
    40;56947215805553 -50 27023021621383168;-181054943009851 -51 27023021621379584;-11859964574145\
    9 -51 27023021621379136;79786727136417 -50 27023021621379080;-148560008535109 -51 270230216213\
    79073;-2680068878216817637641 -76 27023021621379072;27054984776917 -51 27023021617217536;22796\
    632821375 -51 27023021617188864;-37349524911311 -49 27023021617184832;4540989502751 -50 270230\
    21617184776;-87538533950467 -51 27023021617184769;-4994709542375008904175 -76 2702302161718476\
    8;6899006800189 -51 27023021615120384;-12160469729929 -50 27023021615091712;-3787578644845 -5\
    0 27023021615088128;8967123298901 -48 27023021615087624;-25848490735793 -50 27023021615087617;\
    -7432944714803806874403 -77 27023021615087616;11447223297591 -50 27023021564788736;-6343430268\
    63 -48 27023021564760064;2585245393887 -51 27023021564756032;2096671747867 -50 270230215647559\
    76;-464455789585 -51 27023021564755969;-1167139842602558391033 -76 27023021564755968;586023195\
    72611 -50 27023021560594432;16211028168939 -51 27023021560565760;3439709367939 -48 27023021560\
    561728;27920309267783 -50 27023021560561672;-157486016143551 -51 27023021560561665;-1404829877\
    675930419027 -78 27023021560561664;-16229931744637 -49 27023021554302976;-5243729383027 -51 27\
    023021554274304;-16029283504075 -50 27023021554270272;39916047638411 -51 27023021554270216;-18\
    203622202843 -50 27023021554270209;4998180408363477969275 -78 27023021554270208;6127047703823\
    5 -50 27023021548011520;-77127809419743 -51 27023021547982848;-12772812663455 -50 270230215479\
    79264;-42566047775951 -51 27023021547978816;-40756355625055 -51 27023021547978760;857569557272\
    83 -51 27023021547978753;-6959487702774149711679 -76 27023021547978752;23957643042183 -51 2702\
    3021545914368;-5963740491917 -50 27023021545885696;-3083040880945 -46 27023021545881664;845541\
    4261291 -51 27023021545881608;5494773474355 -49 27023021545881601;2705285466928899680131 -78 2\
    7023021545881600;137517004151051 -51 27023013444616192;-27038244614707 -48 27023013444583936;4\
    3392988937755 -48 27023013444583432;-74895066818941 -50 27023013444583425;15505160526866623821\
    39 -74 27023013444583424;3234227782385 -48 27023013440421888;7452360351961 -49 270230134403932\
    16;21677068314925 -49 27023013440389632;-1932067511479 -50 27023013440389128;-12591074204803 -\
    50 27023013440389121;617494860650038495761 -75 27023013440389120;-83663320629875 -51 270230132\
    39095296;9146352890709 -48 27023013239066624;17522784948595 -51 27023013239063040;791676529886\
    1 -51 27023013239062592;59986385984371 -51 27023013239062536;-4114550211401 -49 27023013239062\
    529;-17911939326690378569691 -77 27023013239062528;-97336935545069 -51 27023013232803840;61662\
    173503397 -50 27023013232771584;17583343095095 -51 27023013232771080;-155314974359305 -51 2702\
    3013232771073;-13751576511636549080859 -77 27023013232771072;-17341200695299 -51 2702301297485\
    4144;79722545412323 -51 27023012974825472;12836024626835 -50 27023012974821888;-7962857728699 \
    -48 27023012974821440;-14510225603343 -51 27023012974821384;-60772711208073 -51 27023012974821\
    377;3786366092642557329501 -76 27023012974821376;-35503101340337 -50 27023012970659840;1729655\
    74150569 -51 27023012970631168;-114001696685799 -50 27023012970627584;-29251470609833 -51 2702\
    3012970627136;-47990691337593 -50 27023012970627080;118867589067603 -50 27023012970627073;-271\
    26229088101614159913 -77 27023012970627072;3451335943205 -50 27023012964368384;-11148181534575\
    9 -51 27023012964339712;-22922954550337 -48 27023012964336128;150489510592343 -51 270230129643\
    35680;-36290431868421 -49 27023012964335624;1758743214337 -49 27023012964335617;-6863001842309\
    534840341 -77 27023012964335616;11026343860575 -47 27023012958076928;-26131543890431 -50 27023\
    012958044672;44314227167805 -51 27023012958044168;-9027851234453 -50 27023012958044161;2167367\
    381224752634427 -76 27023012958044160;17731017358613 -49 27023012955979776;-119027257257367 -5\
    1 27023012955951104;79316945756301 -51 27023012955947520;53034761574387 -51 27023012955947072;\
    14275951303847 -51 27023012955947016;-45905539004881 -51 27023012955947009;-524807245237360854\
    44231 -78 27023012955947008;6299782593749 -50 27022961837899776;29662767424217 -51 27022961837\
    867520;-2798730309267 -49 27022961837867072;40784596547869 -51 27022961837867009;1067719068680\
    40355305 -75 27022961837867008;-225981092921 -50 27022961831608320;9666915250147 -51 270229618\
    31579648;-8280561149733 -50 27022961831575616;15509823971989 -51 27022961831575553;81069183681\
    966313197 -77 27022961831575552;-416414099563 -49 27022961764499456;5033633905653 -51 27022961\
    764470784;-3121433631837 -48 27022961764466752;11005531300733 -50 27022961764466689;-166818269\
    865300737229 -77 27022961764466688;109980625627051 -51 27022961630281728;-15134509849691 -50 2\
    7022961630253056;-20900700562205 -49 27022961630249472;58427932808681 -51 27022961630249024;-2\
    06147691444811 -51 27022961630248968;-34865844616633 -50 27022961630248961;-173775673026311427\
    84177 -77 27022961630248960;10802563655475 -51 27022961628184576;10282452762205 -51 2702296162\
    8152320;16901984432507 -51 27022961628151872;-29133050882273 -51 27022961628151816;-2797183066\
    0359 -51 27022961628151809;-18896752490648511297 -75 27022961628151808;-17757482921427 -51 270\
    22961626087424;5208420839633 -49 27022961626055168;-3084564527529 -49 27022961626054720;-61972\
    372820737 -51 27022961626054657;561775680524610594861 -76 27022961626054656;-37982858957077 -5\
    1 27022961623990272;6718061845439 -50 27022961623958016;13475145082723 -50 27022961623957568;6\
    89864096759 -50 27022961623957512;-22051318345951 -51 27022961623957505;271004651340459841977\
    9 -77 27022961623957504;49408261816945 -51 27022961435246592"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-33253923187685 -51 2702296143521\
    7920;10823250657241 -50 27022961435214336;1349346944229 -51 27022961435213888;42271488493983 -\
    50 27022961435213825;-4393899913822539171665 -76 27022961435213824;4948208197727 -51 270229614\
    28955136;-13097297823363 -50 27022961428926464;-10330014108161 -51 27022961428922432;177056645\
    8091 -51 27022961428922369;15256845908308702125 -71 27022961428922368;1754997061761 -48 270229\
    61426857984;-1453696393225 -51 27022961426829312;-1407297874265 -50 27022961426825280;94660048\
    4359 -51 27022961426825217;-3725339859738982028281 -78 27022961426825216;-6793306165459 -50 27\
    022961422663680;15364396336647 -51 27022961422635008;5486335565177 -51 27022961422631424;20909\
    509418963 -50 27022961422630976;-78397733971275 -51 27022961422630920;-40137575174013 -50 2702\
    2961422630913;1307261350833847963447 -77 27022961422630912;22623478087227 -51 2702296141846937\
    6;-1545619614919 -51 27022961418437120;1440586247995 -50 27022961418436672;14665146011355 -50 \
    27022961418436609;-1006708965780048023319 -78 27022961418436608;7096838228101 -50 270229614163\
    72224;-32967800790295 -51 27022961416343552;-4346289636207 -49 27022961416339520;-63485592655 \
    -47 27022961416339457;228361961139529235697 -74 27022961416339456;-8415190340633 -51 270229574\
    75823616;30197511673243 -51 27022957475794944;-46097085169189 -51 27022957475791360;6907065482\
    571 -48 27022957475790849;-1792654733248147436031 -76 27022957475790848;-50063402418081 -51 27\
    022957469532160;40326224713727 -51 27022957469503488;-162978171556629 -51 27022957469499456;18\
    0264725872641 -51 27022957469499393;-1912099576723882687323 -75 27022957469499392;-57108624098\
    687 -51 27022957467435008;34118859201903 -51 27022957467406336;-61150993430569 -50 27022957467\
    402752;474722944399 -44 27022957467402241;-4666650902423889045303 -77 27022957467402240;102365\
    992609629 -51 27022957341605888;3378149715957 -50 27022957341577216;-1789830235759 -50 2702295\
    7341573184;-62042605027345 -51 27022957341573128"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 6038).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows).drop
        406).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.two 406 512 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7323).take 159) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows).drop
        155).take 159 := by
  have h := PrefixCheck000325.one 155 159 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.prefixPageLength (by
      decide)
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 671
    (certificateNumeral% "716112479171179109533937096663942132520259204733840447131974196022599\
    9798362117826593615313607783008265411311709228916760660129021212603811303127251523592477\
    9004503478605276139035336574072079110658638257352271860608904251914304414255853979239453\
    296768")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 6038).take 512)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7323).take 159)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-17871033800835 -51 27022957341573121;441\
    4686244937259154227 -77 27022957341573120;45584401496979 -49 27022957333217280;78881847983221 \
    -50 27022957333188608;-39727730354279 -51 27022957333185024;42675126546155 -51 270229573331845\
    76;-205196524182887 -50 27022957333184520;-77806911599829 -49 27022957333184513;21320080164660\
    692201787 -76 27022957333184512;-80786106699287 -51 27022957331120128;2462103455789 -51 270229\
    57331091456;-18960068542213 -51 27022957331087424;-12234150981983 -50 27022957331087361;-10812\
    57339138504077277 -75 27022957331087360;-15224271347523 -49 27022957329022976;16443850243729 -\
    51 27022957328994304;76383494298863 -51 27022957328990272;-1578698704717 -47 27022957328990216;\
    -19734621488139 -51 27022957328990209;226058625121751875089 -77 27022957328990208;10223268396\
    5 -44 27022957140279296;4579837089199 -49 27022957140250624;-3393111381601 -51 270229571402465\
    92;-1585067120899 -51 27022957140246529;-2017758593226288527789 -76 27022957140246528;36041005\
    451755 -50 27022957131890688;32007176649985 -50 27022957131862016;-18427962834993 -50 27022957\
    131858432;7807721915785 -51 27022957131857984;52850820234333 -51 27022957131857921;-1183884919\
    8263536460021 -77 27022957131857920;754830683937 -45 27022957127696384;-25579654937571 -51 270\
    22957127667712;20934075055831 -50 27022957127663680;-84227599773523 -51 27022957127663624;-795\
    71540430015 -51 27022957127663617;-5965911298139693689735 -77 27022957127663616;9023501306549\
    1 -51 27022957121404928;-5529153181791 -50 27022957121376256;4533972382175 -51 270229571213722\
    24;-3363901855431 -48 27022957121372161;-960838626616803331489 -75 27022957121372160;263236925\
    4438197164677 -75 27021868695322624;340002398294669030591 -76 27021868695293952;-1415767292356\
    477709537 -75 27021868695289920;5606273420987355357251 -76 27021868695289857;16320232909495393\
    6066700160285 -103 27021868695289856;118030181995560056091 -75 27021868693225472;-330241522598\
    0545452105 -77 27021868693196800;-796518167455138792157 -77 27021868693193216;-109417531826137\
    2630883 -76 27021868693192705;674605570547519501946067585209 -103 27021868693192704;-239718899\
    086478807339 -77 27021868559007744;8284760282321737869967 -75 27021868558979072;-9581541863137\
    19026583 -77 27021868558975488;-657520488320773864793 -73 27021868558975040;-64793730300100905\
    47321 -75 27021868558974984;-4317552663694638350129 -77 27021868558974977;-4552318307763829719\
    134543511441 -103 27021868558974976;-1292462569290129675275 -77 27021868556910592;450726607760\
    1693516241 -77 27021868556881920;-2005684711571555298273 -75 27021868556877888;125142794765450\
    92037747 -77 27021868556877825;28513706194755264305612278125 -100 27021868556877824;4649613029\
    414984539743 -77 27021868554813440;-11383556280123428192931 -77 27021868554784768;198718542544\
    207053947 -76 27021868554780736;1241225667084173839407 -76 27021868554780680;48080451749912730\
    27705 -76 27021868554780673;-163318657856106036058848361197 -102 27021868554780672;31263611346\
    26019825275 -75 27021868426887168;-93109481100770902369 -76 27021868426858496;-140320639680238\
    2122263 -75 27021868426854912;24351850138639291255 -69 27021868426854464;-52002812389815392478\
    47 -77 27021868426854401;-1798986946244258355178038929709 -104 27021868426854400;-156096932692\
    5133578005 -77 27021868424790016;-3481590615107311712045 -76 27021868424761344;-57092865923459\
    85670261 -77 27021868424757760;-812572785226474141751 -76 27021868424757249;215305312890674472\
    845455538257 -103 27021868424757248;1455802170899913698299 -75 27021868420595712;1334703434379\
    46794589 -74 27021868420567040;2739785574383750147437 -76 27021868420563456;-63196745429405801\
    3315 -75 27021868420563008;-4939735315789786863533 -77 27021868420562952;-11645300481893436554\
    793 -77 27021868420562945;2606403940376265509922139244845 -104 27021868420562944;1628514535866\
    823132255 -76 27021868418498560;335784083227686125783 -77 27021868418469888;275063013721465864\
    0257 -77 27021868418465856;31680887560019894743 -69 27021868418465793;-88877278123077881114622\
    6511337 -104 27021868418465792;-2630359625287738389033 -77 27021868416401408;-1744351923846385\
    00923 -75 27021868416372736;116505454991039640545 -75 27021868416369152;741874923469836836483 \
    -75 27021868416368641;-4529740206661626808609383529 -98 27021868416368640;38375416061641 -51 2\
    7021862319980544;-34743706872069 -51 27021862319951872;10152856900799 -48 27021862319947840;-1\
    12552317618525 -51 27021862319947777;1002828468267347671677 -74 27021862319947776;362792495768\
    5 -50 27021862252871680;15124445041867 -51 27021862252843008;-1195061871763 -47 27021862252838\
    976;2754247927329 -47 27021862252838913;-235440925771143829191 -77 27021862252838912;-20740156\
    79459 -51 27021862118653952;-66224981432971 -50 27021862118625280;112379734002261 -51 27021862\
    118621248;53907946591775 -51 27021862118621192;53609823220857 -50 27021862118621185;-269205770\
    7455566514883 -74 27021862118621184;60113774779773 -51 27021862116556800;-25037992751839 -51 2\
    7021862116528128;10025151323213 -49 27021862116524096;-74020548430605 -51 27021862116524040;-3\
    9233326050503 -51 27021862116524033;-6816311073876432244935 -77 27021862116524032;-49989344686\
    11 -50 27021862114459648;2658103810197 -49 27021862114430976;-60586861733 -41 2702186211442694\
    4;82030270051517 -51 27021862114426881;-5178161265874223685513 -77 27021862114426880;-54405644\
    389363 -51 27021862112362496;-25102105355687 -51 27021862112333824;47741829919379 -51 27021862\
    112329792;1898670497965 -46 27021862112329736;-12066283768461 -51 27021862112329729;-631566087\
    598234031061 -76 27021862112329728;1502135909809 -48 27021861984436224;2895909751099 -50 27021\
    861984407552;-1874972933389 -51 27021861984403520;37330559016797 -51 27021861984403457;-398850\
    4504840218861771 -77 27021861984403456;58779284053065 -51 27021861978144768;-11147504915043 -5\
    1 27021861978116096;4190597142543 -50 27021861978112064;8232960105815 -50 27021861978112008;-1\
    393931127219 -49 27021861978112001;508033448108863717677 -77 27021861978112000;-7221553687639 \
    -49 27021861917327360;-28361710113495 -50 27021861917298688;7473303054415 -51 2702186191729465\
    6;11801648800473 -50 27021861917294593;4942539637804547847635 -78 27021861917294592;2038606955\
    0311 -50 27021861915230208;-20704985446279 -51 27021861915201536;-9263592085301 -51 2702186191\
    5197504;-459959895 -43 27021861915197441;-6787027156121003718419 -78 27021861915197440;-769478\
    6454747 -50 27021861911035904;-2372078166343 -49 27021861911007232;12906936330031 -50 27021861\
    911003200;-1107839949943 -51 27021861911003144;-12267786163425 -50 27021861911003137;435719964\
    016450554959 -76 27021861911003136;9455108585533 -50 27021861906841600;4706439182177 -51 27021\
    861906812928;6546865702213 -51 27021861906808896;-18152953102815 -51 27021861906808833;-263709\
    2805512829873717 -78 27021861906808832;5567721538995 -51 27021861904744448;-4537542965999 -50 \
    27021861904715776;-1166089439833 -51 27021861904711744;-3626775081447 -51 27021861904711681;-1\
    75900229397727743345 -77 27021861904711680;5715782637963 -49 27021860105388032;59431239657361 \
    -50 27021860105359360;33106641814499 -51 27021860105355776;-1011248832123 -49 2702186010535526\
    5;-5237802866001701962785 -77 27021860105355264;-8127608233289 -49 27021860103290880;-38419838\
    37431 -47 27021860103262208;235726635535 -46 27021860103258624;20257963790003 -50 270218601032\
    58113;-2714414060587472939787 -76 27021860103258112;8735949449599 -48 27021859971170304;-78267\
    909102223 -51 27021859971141632;-81495231049365 -51 27021859971138048;132231110832517 -51 2702\
    1859971137544;108232774812479 -51 27021859971137537;326952697990251877089 -76 2702185997113753\
    6;3110238559769 -49 27021859969073152;-106866912806189 -51 27021859969044480;58905805008745 -5\
    1 27021859969040896;19146431517949 -50 27021859969040392;-15133147474657 -49 27021859969040385;\
    28658754958379190666021 -77 27021859969040384;-17001949015397 -50 27021859966976000;277001571\
    79355 -49 27021859966947328;-32842014880383 -51 27021859966943744;-97740171993985 -51 27021859\
    966943233;-14232206828821682745135 -77 27021859966943232;5200506267339 -49 27021859964878848;6\
    446434405495 -48 27021859964850176;5097967553793 -51 27021859964846592;-117913978495943 -51 27\
    021859964846088;-4982321852043 -47 27021859964846081;-10649258059419696174003 -77 270218599648\
    46080;-2269213929083 -49 27021859836952576;-2450654295085 -51 27021859836923904;6608436015217 \
    -50 27021859836920320;3193082302037 -48 27021859836919809;1286009500419835355515 -77 270218598\
    36919808;16636218320915 -50 27021859834855424;4787266651989 -49 27021859834826752;326850521002\
    53 -51 27021859834823168;-13473310762315 -49 27021859834822657;13984126773889479032885 -78 270\
    21859834822656;26331077971289 -50 27021859830661120;107650903244591 -51 27021859830632448;-185\
    926578112867 -51 27021859830628864;-34316053362865 -49 27021859830628360;-11544228927111 -48 2\
    7021859830628353;-61823652893256161322463 -78 27021859830628352;47774402213115 -50 27021859826\
    466816;-598201255983 -51 27021859826438144;-41762615747989 -51 27021859826434560;270378108495 \
    -46 27021859826434049;-3206811534370700734381 -77 27021859826434048;2347183575118478478871 -7\
    5 27021857821560832;-1299738656088702502103 -74 27021857821556744;686569109542604944811 -75 27\
    021857821556737;511150117059395984389613958291 -101 27021857821556736;3311973251170577382107 -\
    77 27021857819492352;-755016785293957782605 -77 27021857819463680;1291959602485562912249 -74 2\
    7021857819459648;573540708100846927181 -77 27021857819459585;171561141817616958976609873287 -1\
    01 27021857819459584;-2176779684170861930315 -75 27021857817395200;2963002478687292926707 -77 \
    27021857817366528;-4265651802111962854193 -75 27021857817362496;4017910025046633911561 -76 270\
    21857817362440;1190911863426952045007 -76 27021857817362433;438459821215188538399950576897 -10\
    3 27021857817362432;6577205367389118462163 -76 27021857616068608;-207522903746078918561 -75 27\
    021857616039936;42367378880272388235 -76 27021857616035904;4706495509400676784815 -77 27021857\
    616035848;958297011399780968439 -76 27021857616035841;1217875939601464065409257232427 -103 270\
    21857616035840;1515646334323607749289 -76 27021857609748480;-363309658563859490119 -75 2702185\
    7609744385;-233368273466202045467411305957 -103 27021857609744384;411041056471921158293 -75 27\
    021729106788352;-17039120197381564909 -75 27021729106759680;3035004897680662548943 -77 2702172\
    9106756096;3509473856613815140059 -77 27021729106755585;-13779627055420366092984343767 -98 270\
    21729106755584;4453427968899917473829 -77 27021728905461760;1436169737448646144717 -76 2702172\
    8905433088;-2986378541414762169331 -76 27021728905429504;14411551674008546412633 -77 270217289\
    05429056;-2278125030741266231931 -76 27021728905428993;-779917715345930478803916269931 -103 27\
    021728905428992;13386447697442274605065 -77 27021728901267456;4495193154067957208211 -77 27021\
    728901238784;1028995034588546487487 -77 27021728901235200;-5513228042233498317117 -77 27021728\
    901234696;-621796050650529610347 -74 27021728901234689;174648596979495105491166220533 -103 270\
    21728901234688;831754483740599298243 -76 27021728899170304;-2054416527720528254919 -76 2702172\
    8899141632;-1325496210509864314583 -77 27021728899138048;-434772936237218766487 -75 2702172889\
    9137600;-1172658257311860203 -77 27021728899137537;473686448611323885451880526615 -103 2702172\
    8899137536;3831882619787061594071 -77 27021728771244032;245489851279793440387 -75 270217287712\
    15360;167919378953910057411 -75 27021728771211776;-226374324254446754739 -75 27021728771211265;\
    88897400260949854610209987469 -102 27021728771211264;2214027639531555358553 -77 2702172876495\
    2576;-1990784186784936243571 -77 27021728764923904;137792166586741463557 -73 27021728764920320;\
    -2519932900810698047849 -76 27021728764919872;1404689932633662989761 -75 27021728764919809;-1\
    034183085077445882611451338443 -103 27021728764919808;881719822172965070407 -76 27021728760758\
    272;-2854380787555601986559 -77 27021728760729600;-486132778591279734317 -76 27021728760726016;\
    -476950849260477445079 -76 27021728760725505;-76592352062664317203824408133 -102 270217287607\
    25504;30642803303651 -51 22518060690710528;-966816998237 -46 22518060690706944;17910948856925 \
    -51 22518060690706496;-1040967018493 -50 22518060690706433;203198344898390476635 -74 225180606\
    90706432;49222244916579 -51 22518060690703360;1209971014839 -50 22518060690702912;388645609621\
    71 -51 22518060690702849;-2208750549441076138953 -76 22518060690702848;1330122620419 -45 22518\
    060690702464;-78294116490321 -51 22518060690702401;-237286313360392131381 -76 2251806069070240\
    0;-86392001136055 -50 22518060690702345;2203834628231 -44 22518060690702338;-85428913153640923\
    62039 -77 22518060690702337;1110281834748173735907764088129 -104 22518060690702336;-1363417153\
    5369 -51 22518060556492800;72242044488045 -51 22518060556489216;74962755975 -46 22518060556488\
    768;162601683843619 -51 22518060556488712;4364441535859 -48 22518060556488705;-126583908595368\
    87767211 -76 22518060556488704;-32019727354365 -51 22518060556485632;-60688889419193 -50 22518\
    060556485184;-69021153835439 -51 22518060556485128;46816231557299 -51 22518060556485121;130277\
    0478721640471907 -75 22518060556485120;-43971865591941 -50 22518060556484736;131451061024991 -\
    51 22518060556484680;183302748481905 -51 22518060556484673;6511521904263750173163 -77 22518060\
    556484672;-127503490746369 -50 22518060556484624;2698292121083 -47 22518060556484617;-63587903\
    5962207159759 -73 22518060556484616;-63778933300527 -51 22518060556484610;43550634788109265989\
    9 -74 22518060556484609;-1608946314419137577546556490779 -103 22518060556484608;5559257280008\
    7 -51 22518060554395648;-31599571406731 -51 22518060554392064;9720091128109 -51 22518060554391\
    616;-44751276552487 -50 22518060554391553;-1199457612768166073595 -76 22518060554391552;742530\
    0313089 -50 22518060554388480;-15571099419523 -51 22518060554388032;-5350934679 -50 2251806055\
    4387969;10911199182070881541029 -77 22518060554387968;-8111262588833 -51 22518060554387584;-50\
    35775596791 -46 22518060554387521;-4736092141523578194177 -75 22518060554387520;308329368773 -\
    49 22518060554387465;133576734511321 -51 22518060554387458;3918509907752249563299 -75 22518060\
    554387457;1315096925034839953014180021213 -103 22518060554387456;275848584632075 -52 225180605\
    52298496;-5011296955087 -48 22518060552294912;-9940507802539 -51 22518060552294464;-4466612849\
    633 -47 22518060552294408;-35601907723541 -51 22518060552294401;2295960233863536606639 -77 225\
    18060552294400;147659210776549 -52 22518060552291328;-15617444072329 -51 22518060552290880;647\
    78858097207 -51 22518060552290824;896038825461 -48 22518060552290817;9999494622777623829411 -7\
    7 22518060552290816;202507488858065 -52 22518060552290432;-31446989991821 -50 2251806055229037\
    6;-48557145341297 -50 22518060552290369;-2350617099592250098701 -75 22518060552290368;56226914\
    8708111 -52 22518060552290320;31837978767905 -50 22518060552290313;5266760237799798168249 -75 \
    22518060552290312;7615624462539 -47 22518060552290306;3338946995180519085363 -77 2251806055229\
    0305;4353703885398247363949634454149 -104 22518060552290304;33418052102055 -51 225180604222750\
    72;2235268506537 -49 22518060422271488;-35822589703443 -51 22518060422271040;23616988187323 -4\
    9 22518060422270977;-684600390813892259195 -77 22518060422270976;-6011424649105 -50 2251806042\
    2267904;2420863534955 -51 22518060422267456;2023648395745 -48 22518060422267393;-9591842606645\
    590995935 -77 22518060422267392;-2862865285465 -51 22518060422267008;-4108695694879 -50 225180\
    60422266945;2752119393232892446579 -77 22518060422266944;14291514405439 -48 22518060422266889;\
    -75276613235079 -50 22518060422266882;-3050442101485387774745 -77 22518060422266881;2885698059\
    05535306589536574293 -104 22518060422266880;10149416136927 -48 22518060418080768;-719543453592\
    1 -47 22518060418077184;30770629095449 -50 22518060418076736;-192303793317899 -51 225180604180\
    76680;-97642382493053 -51 22518060418076673;-58152419395969045780363 -78 22518060418076672;866\
    6666399605 -49 22518060418073600;-76477575934421 -51 22518060418073152;83048961656785 -51 2251\
    8060418073096;32376939562791 -51 22518060418073089;10695297267471276782359 -76 225180604180730\
    88;-13209834372351 -51 22518060418072704;64536052298603 -51 22518060418072648;-22675173187623 \
    -51 22518060418072641;996876848200916353477 -78 22518060418072640;-17011739392397 -50 22518060\
    418072592;19763152283779 -51 22518060418072585;11469964761887045387979 -78 22518060418072584;-\
    10533721016831 -51 22518060418072578;-1268953125374674850731 -78 22518060418072577;10811472808\
    83363416345836665543 -104 22518060418072576;18642920909681 -49 22518060413886464;-450921239380\
    91 -51 22518060413882880;-786483614605 -49 22518060413882432;2130501039037 -50 225180604138823\
    69;-1394258701455709898623 -75 22518060413882368;16150713507117 -49 22518060413879296;22162519\
    625163 -50 22518060413878848;-16049085826031 -50 22518060413878785;144511437112949963167 -75 2\
    2518060413878784;2287921298997 -48 22518060413878400;-23508572050125 -51 22518060413878337;361\
    190727864405468855 -77 22518060413878336;-27643717595615 -51 22518060413878281;45839021747549 \
    -50 22518060413878274;-1345497679691733590403 -76 22518060413878273;89798443490801254654257134\
    4177 -104 22518060413878272"
theorem prefixPageLength : rows.length = 412 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 6550).take 412) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.rows).drop
        406).take 412 := by
  have h := PrefixCheck000325.two 406 412 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.prefixPageLength
      (by decide)
  exact PrefixCheck000325.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7482).take 10) =
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.rows).drop
        314).take 10 := by
  have h := PrefixCheck000325.one 314 10 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.prefixPageLength (by
      decide)
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 422
    (certificateNumeral% "349595995181239787143724390402063707203852536097597911515115923414642\
    0970076468724219679458013027593422387493368929200448491435444076115213669309259183261620\
    7845593816657638601176650534295682083924957069146426114490394581998296494699529238688563\
    20")
    ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 6550).take 412)
      ((EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7482).take 10)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice024
end
end
end

/- EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.source ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.source
/-- The successive input slice sizes used by this coefficient collection stage. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (346,
    511,
    (certificateNumeral% "945524339716477581782892061155892810363907439062135203979813481564488\
    9575432630563012249630673632395195778036311867174830834087961429619777672178095633251308\
    2063857356559755019731537499108710880922819680251413864117249880396772549900633826771520\
    751730338671360331418943120189189908042808696891023737761387861")
    ), (389, 174,
    (certificateNumeral% "191124884665839292634235077078738480369857757737340616879077877763213\
    282451196065419153544858179985910426")
    ), (477, 85,
    (certificateNumeral% "182736830984038770607171029561395193843871514751136418621226324999657\
    5629808509165483361730306971574817755554019160184845028640809358413952347566886243290295\
    6381567510715064355699130528151661559715152027706212493144969842969626238397015268372586\
    81457184614759139252055534351086793131124345680625735303168")
    ), (410, 342,
    (certificateNumeral% "119816949662454160842335021500621802398027091874049767462146501871059\
    0827338384741029128352945204959743930617402689148246143325977667013754945676795821005862\
    1337654862458579883630950627957689415995947463366306785738720538925430487467977752159650\
    9642717680311352373412387326883262114795063196177318876991717376")
    ), (429, 230,
    (certificateNumeral% "643617379342515174669489854888814573251260620920859981947857261786315\
    6770411380577540077926874783943289805101765092050554608285739173541288322644372013033702\
    01478990572182")
    ), (512, 0, 0), (470, 97,
    (certificateNumeral% "290833152196925421321121158795111780919498110445133061041647265896030\
    5740070217433998817466726839491560485184357223197126939949555110313740320018079842774402\
    6138141773318018509686738940984078031620236192719895192986326811163706522930042497093643\
    622366581296750496526889761870238560817061806657967322141032448")
    ), (466, 156,
    (certificateNumeral% "108596825511296603658042848968279185782807065986497492145573116185605\
    3145775535477233023616926963075858008204084712429977294537164394410691755012804179374988\
    8266550324866379944312768737669834819481082698269240938550226216512217376895936204302548\
    8083306240143826661159585053187975661797918385345987199955019429")
    ), (498, 203,
    (certificateNumeral% "132038365369742267671483242105642855103033337505699629474491625441256\
    5061120379294457199355788639963456830347202099614711333732678004040196855551989056729787\
    46514486199888552")
    ), (505, 80,
    (certificateNumeral% "468149253870374393434680059836564532241569253872530401132263028729085\
    3591858620517553897589976542440863180158876742503921398795127139867817494331858902158539\
    9957692751468808370151262980998138201468969319522759888032344811438780940928291683907979\
    3611185993402597610206631661918960907305841740427064219009024")
    ), (512, 19,
    (certificateNumeral% "351540627557280519083893739191312351821627140734102380424958708959543\
    8642867449122032030939029768421241075960996903670289019435357745606208507475902539774031\
    0399727513491485832052077863043288425430657702733488773633859829217110998937376314969131\
    5086256047736383751347208748526480137017420708763577427689472")
    ), (512, 139,
    (certificateNumeral% "702361201363271640713411499973172241156351274917787750619095093733925\
    4803459113860614547124978806042884799968262164548466612422040017171533662568771442446887\
    4624584282832094960016333965778588667570483336231284410472919589192946983477688644550565\
    60415291091162114108910706187320581898516897910241346006818826")
    ), (512, 167,
    (certificateNumeral% "112465570204527364251868467293104584601649689204586609304607738502067\
    4966615916434494768083859200992293301811345532419678027135626328287142243866938631264401\
    4414996873451215264767441974137786016416944246346099490941202375563518854565958025642656\
    4536802895867484249250504902707683963803514334155749666796470432")
    ), (512, 159,
    (certificateNumeral% "716112479171179109533937096663942132520259204733840447131974196022599\
    9798362117826593615313607783008265411311709228916760660129021212603811303127251523592477\
    9004503478605276139035336574072079110658638257352271860608904251914304414255853979239453\
    296768")
    ), (412, 10,
    (certificateNumeral% "349595995181239787143724390402063707203852536097597911515115923414642\
    0970076468724219679458013027593422387493368929200448491435444076115213669309259183261620\
    7845593816657638601176650534295682083924957069146426114490394581998296494699529238688563\
    20"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice024.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows.drop 6962 =
    [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000Slice013.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows.drop 7492
    = [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001Slice014.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice018.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice019.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice020.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice021.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice022.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice023.checked,
    EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000Slice024.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.checked.append
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.keysMatch).trans
    (ReplayPlan000325.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0000.rows
      EN.Certificate.ReplayResidualRows.Block313UpperMerge05Part0001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block313UpperMerge06Part0000
end
end
