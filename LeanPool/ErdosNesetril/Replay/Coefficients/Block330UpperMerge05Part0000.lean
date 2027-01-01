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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block330UpperMerge04Part0000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block330UpperMerge05Part0001Slice016

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block330UpperMerge05Part0000Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0003Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0003Slice000.prefixPageLength

theorem checked : ReplayPlan326337.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0003Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0003Slice001.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 512).take 512)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0003Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0003Slice002.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 1024).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 1024).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 1536).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 1536).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 2048).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 2048).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 2560).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 2560).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 3072).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 3072).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 3584).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 3584).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 4096).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 4096).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "25547139430707 -51 40626341;-71255623\
    58311 -49 40626316;101140016342759 -51 40626315;-44459929161593 -50 40626313;-139899840365\
    39 -51 40626311;-16020939105883 -51 40626310;-14270316331383 -50 40626309;2212803573053 -4\
    8 40626308;27464262597561 -50 40626283;-11569451510981 -50 40626281;34534858203761 -51 406\
    26279;71958477571 -45 40626278;-39892502893 -47 40626277;-69849580819197 -51 40626276;-221\
    31219898141 -50 40626220;16392308574809 -50 40626219;-39920766515233 -50 40626217;17467956\
    94577 -49 40626215;-16092671259011 -51 40626214;-17075179578383 -51 40626213;-774905699151\
    89 -51 40626212;14040698555367 -51 40626211;-794349602881 -50 40626209;-35311305556337 -5\
    0 40625551;-6631979318157 -49 40625548;-6823521567157 -51 40625516;-61366627837151 -50 406\
    25452;-7137888428419 -51 40625451;-154109112285597 -51 40625359;-120880379962569 -51 40625\
    356;-4871553063425 -51 40625355;-60800421332449 -51 40625353;4859425226471 -50 40625351;-3\
    39588581059 -49 40625350;-56057162644419 -51 40625324;15035864596091 -51 40625323;-1195775\
    98587 -44 40625321;-37785541369347 -50 40625318;-45878236321543 -51 40625317;-155778855091\
    75 -50 40625292;-7867712783649 -50 40625291;6456381680117 -51 40625286;-3522245386339 -50 \
    40625285;-34414890073985 -49 40625260;9301898254125 -51 40625259;101860380221 -51 40625257\
    \x3b41202758769543 -50 40625254;-37192620762099 -50 40625253;-25325026786013 -51 40625252;\
    -8665158372997 -51 40625251;-30932295709227 -51 40625164;187977846341 -49 40625163;-110239\
    85090637 -49 40625161;-1388379698689 -45 40625158;-14164426177699 -50 40625157;-3198314019\
    11 -44 40625156;-89165753300971 -51 40625155;-39013551559957 -51 40625152;-18687525626067 \
    -49 40622479;-79547239720371 -51 40622476;65347070959227 -51 40622444;-230368454141937 -5\
    1 40622380;-13513835020077 -51 40622379;-124001041368607 -51 40622377;-73685968228189 -49 \
    40622287;3709353372879 -47 40622284;-83913925678759 -51 40622283;-333483944097099 -51 4062\
    2281;-38829266381663 -50 40622279;-3156152922671 -49 40622278;-20094242633869 -47 40622252\
    \x3b-26047295029943 -51 40622251;-7492767559721 -46 40622249;-110917833432395 -50 40622246\
    \x3b-119332397075 -48 40622245;-3789954283365 -51 40622220;-2424547931969 -47 40622219;-44\
    16436895369 -47 40622217;-250203818113183 -51 40622214;-12004182527625 -50 40622213;415479\
    65097013 -51 40622212;-112303244059915 -50 40622127;63547532427459 -51 40622124;-556405118\
    18589 -51 40622123;-162966723853667 -50 40622121;-106883657796183 -51 40622119;-1034816982\
    50911 -51 40622118;-39696384762187 -51 40622117;-53892207345471 -51 40622116;-134152550999\
    621 -51 40622114;-19494591358041 -50 40622113;-14336493848225 -51 40618383;-1926780352481\
    7 -51 40618380;411460530844617 -51 40618348;-54683821140591 -50 40618287;-172816454159639 \
    -51 40618284;136708743422627 -51 40618283;-113320242921 -45 40618281;-79545157295753 -50 4\
    0618220;-12131981414543 -50 40618217;-13752786587405 -50 40618191;106813456669587 -50 4061\
    8188;-68594116101747 -51 40618187;41079147842299 -51 40618185;-47369189004671 -51 40618183\
    \x3b7315419759851 -47 40618182;-44660398861551 -51 40618159;-172190595042893 -51 40618156;\
    188414461611189 -51 40618155;3159558232773 -49 40618153;85351266786325 -51 40618151;876299\
    69577067 -51 40618150;37186247502855 -50 40618149;-15931495635835 -51 40618127;73748546812\
    075 -51 40618124;4918730538457 -49 40618123;87333534567507 -50 40618121;29619896291753 -5\
    1 40618119;78812207069883 -50 40618118;124125196393313 -50 40618117;46116697409527 -50 406\
    18116;-46391425522145 -51 40618031;-7419578009599 -50 40618028;-2316957285981 -47 40618027\
    \x3b102494017890569 -51 40618025;13747684955081 -51 40618023;106680405807389 -51 40618022;\
    -42266250750073 -50 40618021;13310945471159 -49 40618020;59048830489977 -51 40618017;-6657\
    1814716939 -51 40611311;-181974473304147 -51 40611183;-80262122397585 -50 40610991;4335529\
    5722723 -50 40610988;-29103110209397 -51 40610987;-18859008493247 -51 40610985;27477775955\
    327 -50 40610981;-99136447029477 -51 40610927;-3537195960441 -51 40610924;-8781498731853 -\
    48 40610923;89644925888109 -51 40610921;-25546841037411 -51 40610919;1887705845067 -48 406\
    10917;6150853867887 -50 40610915;-9682954856419 -48 40610863;-70134236899985 -50 40610857;\
    37378829321595 -51 40610855;-11187435552395 -50 40610853;-13622149169653 -51 40610851;-409\
    07936301595 -50 40610831;-22365997377567 -51 40610827;-10233255609997 -50 40610821;-777688\
    64186411 -51 40610819;-19430282720279 -50 40610817;-25069567440777 -50 40610816;6461026478\
    1841 -51 40499564;11912296728957 -50 40499499;103938754145809 -51 40499497;55751660578005 \
    -51 40499403;-43733033967009 -51 40499401;320694772155 -43 40499398;701813033235 -51 40499\
    371;821949384027 -51 40499369;2436200492093 -48 40499366;105825391230269 -52 40499365;9073\
    0186791491 -51 40499339;-78746682994945 -51 40499337;42601744206749 -50 40499334;124838950\
    08933 -50 40499333;164677340787431 -52 40499332;26385961778163 -51 40499276;-1905352358613\
    9 -50 40499273;23083579798339 -49 40499270;580778307023 -46 40499269;41806534466243 -51 40\
    499268;131319050560847 -52 40499267;12556648605773 -49 40499243;-7787272070711 -51 4049924\
    1;10928782936081 -49 40499238;4317482095551 -49 40499237;21161838418603 -50 40499236;39284\
    928976951 -51 40499234;70426509391035 -52 40499233;-10670347636299 -51 40498543;7787043916\
    409 -48 40498540;-52929214893879 -50 40498539;12036641232331 -50 40498479;-6657147188147 -\
    50 40498475;1058619765319 -50 40498383;-2160673836581 -47 40498379;-6151222203959 -48 4049\
    8377;-413524762137 -48 40498374;-728195780827 -49 40498351;-70494046469373 -50 40498347;-5\
    0640067290099 -51 40498345;-14916851572941 -50 40498342;16065379158005 -49 40498341;-10588\
    031293689 -51 40498319;14951162383677 -51 40498315;-26517729213227 -51 40498310;2343208859\
    983 -49 40498309;20227239793885 -51 40498255;7764061072407 -50 40498252;-87275641336589 -5\
    1 40498251;-7040476567463 -49 40498249;-60908097508907 -51 40498246;6008058034913 -51 4049\
    8245;-21470935825289 -51 40498244;-38126676363171 -50 40498243;-5389955455617 -51 40498242\
    \x3b-340578286983 -48 40498191;-181953317443387 -51 40498187;-16794727337043 -51 40498185;\
    -27726711723679 -49 40498182;-58197641688877 -51 40498181;-37477071996627 -51 40498180;-33\
    346774628307 -51 40498178;-6936638849567 -48 40498176;7234833900911 -50 40491407;731035860\
    25381 -51 40491404;237080814332723 -51 40491372;-25635042852711 -49 40491311;-180094726370\
    7 -48 40491308;31550397989499 -51 40491307;-26140401479985 -48 40491305;-15276540261041 -4\
    9 40491215;-24866520200185 -50 40491212;7314172444877 -49 40491211;-101097995796519 -51 40\
    491209;23900796801811 -51 40491206;12494686882751 -51 40491183;-221990731835339 -51 404911\
    80;-2576087329749 -49 40491179;3928644075109 -46 40491177;220636437714375 -51 40491174;118\
    50936526045 -51 40491173;-2005259445697 -51 40491151;182056917341351 -51 40491148;-9599041\
    7571607 -51 40491147;-15550341766583 -50 40491145;-42710221706967 -51 40491142;53896394570\
    133 -50 40491141;14014228452609 -50 40491140;18298981621553 -50 40491084;17080890770971 -5\
    1 40491081;-84184527813067 -51 40491078;77793515487425 -51 40491077;-1950556914229 -50 404\
    91076;-76624375219131 -51 40491055;120990718178355 -51 40491052;-5330287930645 -47 4049105\
    1;41933343425823 -51 40491049;-11818784241491 -48 40491046;-117369618085781 -51 40491045;8\
    155210649739 -50 40491044;-75845202145669 -50 40491042;28451687867471 -51 40491041;3765089\
    052713 -49 40490351;7433055506591 -51 40490348;-20388235634471 -51 40490347;-116230891564\
    9 -48 40490287;24280198648435 -50 40490284;-78313885149337 -51 40490283;-287417058567907 -\
    51 40490191;-42723117586817 -51 40490188;-14925140023487 -47 40490187;-27455194766233 -51 \
    40490185;5296148757687 -49 40490182;-61509800070247 -50 40490159;4845892581101 -48 4049015\
    6;-196789537619 -43 40490155;-8561257688897 -49 40490153;-46250478172849 -51 40490150;-476\
    00654921153 -51 40490149;-59301921343447 -51 40490127;-3565779097651 -48 40490124;-4388423\
    890679 -49 40490123;-48602734715453 -51 40490118;-31169477641199 -51 40490117;-23813223372\
    893 -48 40490063;31225211949571 -50 40490060;-106486364408667 -50 40490059;-2606792436187\
    3 -51 40490057;11622623354285 -51 40490054;-77358002340185 -51 40490053;-14634545769263 -4\
    9 40490052;-36213083093399 -51 40490050;-18382024087521 -49 40489999;22722767064359 -51 40\
    489996;-82835498070845 -51 40489995;-14986976503841 -49 40489993;-72254803023167 -50 40489\
    990;-6641821763461 -47 40489989;10887190588825 -51 40489988;-135191967417661 -51 40489986;\
    -17591454056567 -51 40489984;-455409114599 -46 40487279;792965587529977 -51 40487276;45933\
    619029225 -50 40487275;11327768232807 -51 40487215;112105580422897 -50 40487211;6332330864\
    57545 -52 40487209;-23296773042655 -50 40487119;-319328198542833 -51 40487115;119217064766\
    443 -51 40487113;413998436547673 -52 40487110;13537900586799 -50 40487087;45462945361187 -\
    48 40487083;-8899817891309 -48 40487081;14122635645189 -51 40487078;624325091016891 -52 40\
    487077;20972219620621 -51 40487055;270483316388625 -51 40487051;78503324861817 -49 4048704\
    9;42336078720335 -49 40487046;-56934446695939 -51 40487045;249476190319697 -51 40487044;-5\
    342702194971 -51 40486959;-59608819593921 -51 40486955;107165072619539 -50 40486953;201291\
    19684765 -51 40486950;-12010853217917 -51 40486949;418022626153211 -51 40486948;2760033865\
    68677 -51 40486945;5298031907361 -49 40482159;-47352319750627 -50 40482156;33855668153595 \
    -50 40482155;44302535717209 -50 40482095;-36901455785479 -51 40482091;-23039363100143 -50 \
    40482089;16947614987691 -51 40481999;58408988896157 -51 40481995;-14684334937577 -49 40481\
    993;-105334654744985 -51 40481990;-17988454615811 -49 40481967;-305770774444337 -51 404819\
    63;-159872810655805 -51 40481961;48335020410679 -49 40481958;112602603487963 -50 40481957;\
    -30833413028445 -51 40481871;-245803083836075 -51 40481868;4384922493061 -47 40481867;-300\
    85397312563 -51 40481865;48266473369773 -50 40481862;2017834908031 -44 40481861;-202911639\
    677743 -51 40481859;-2808089941339 -51 40481858;-1347367510819 -51 40481807;-1174133022456\
    05 -50 40481803;110605620050495 -51 40481801;-311549176817837 -51 40481798;66830583033583 \
    -49 40481797;-175744204734389 -51 40481794;-48823024637611 -50 40481792;6911383838941 -51 \
    40473964;-9398267945483 -51 40473963;-27771468172917 -49 40473775;35586176698383 -50 40473\
    772;-250915828266659 -51 40473771;-301446682763607 -51 40473769;13328148923889 -51 4047376\
    5;212221874493575 -51 40473679;-8098409334989 -49 40473676;77511799707233 -51 40473675;315\
    718823213801 -51 40473673;15853162739897 -50 40473670;-52443093338761 -50 40473669;2429835\
    9311901 -49 40473666;304409262634245 -51 40473612;66255696582107 -51 40473611;-18492301880\
    1035 -50 40473605;-24702337767601 -51 40473602;73838682377829 -50 40473600;-23867622494044\
    9627885 -75 16711020;5916251430219125888927 -77 16711019;-3728501770148745917899 -76 16710\
    987;-1233808043973372245877 -77 16710986;2726439506915996534063 -77 16710892;-309940408475\
    484981087 -75 16710891;3761272098243839262297 -77 16710890;-4712722617841879069519 -77 167\
    10888;-346225909459195325817 -75 16710887;-364150009429600849047 -75 16710827;213775966914\
    4293357477 -77 16710826;329191678099296944523 -77 16710823;-5525194271341046164571 -77 167\
    10732;1425499068525337386783 -76 16710731;1622297093041794683081 -76 16710730;423600628233\
    825910255 -76 16710728;3062514750251797390645 -77 16710727;-1775102412374096085135 -77 167\
    10699;-1091021985724644117041 -77 16710698;1094155808478294038415 -76 16710695;-9917200116\
    82159213301 -76 16710667;-1082359357628824133027 -77 16710666;-350534720607987934645 -77 1\
    6710663;-11320824128283483668209 -77 16709996;4954349480553097841391 -76 16709995;-2775146\
    8952582513223165 -77 16709963;2161894973351056890293 -76 16709962;-4457375925417677377369 \
    -75 16709868;2408187954936479480529 -76 16709867;987784181614946450707 -73 16709866;-34428\
    166175577677971 -71 16709864;4965432577935309803143 -76 16709863;1232932589984568006293 -7\
    4 16709803;3890152717554337072691 -77 16709802;-1210609332298284717803 -76 16709799;973430\
    547942592552617 -73 16709708;-678404984632658479179 -77 16709707;5232446412488928459785 -7\
    7 16709706;2274911352469249767685 -77 16709704;-621776468232297040593 -76 16709703;-643433\
    4485865294730405 -77 16709675;1318103225327661541025 -76 16709674;72236241584091760163 -7\
    5 16709671;5542329822783241506599 -77 16708972;1300003226320559081129 -74 16708971;1602125\
    2148331277313091 -77 16708779;-3788365253617155680651 -77 16708778;2768071921255097078799 \
    -77 16708773;33661322318288098858059 -77 16708684;4668165837686986928559 -77 16708683;5867\
    219629902594359579 -77 16708682;-405713813835339342425 -77 16708680;-353133470278479345038\
    1 -76 16708679;-673310038082959358165 -73 16708677;-3037334086369135304955 -76 16708675;-4\
    80714144730158638003 -77 16708674;876642768529600926079 -76 16708619;-63857701598768933938\
    3 -75 16708613;-1561010663454395342629 -77 16708610;-1782624894723763535492422224229 -102 \
    16707948;1247423868463723516028858286503 -103 16707947;4199423581923732138487560656791 -10\
    3 16707755;-23558279904614149412813749767 -101 16707754;-15966194496530496140569395561 -9\
    9 16707749;151065178075423745553236807017 -103 16707660;398979189263887925305862258679 -10\
    1 16707659;235395015506404184364796477697 -102 16707658;833530905811636386918327707483 -10\
    2 16707656;70693123411459964168545857331 -101 16707655;31809486248087810858615275367 -101 \
    16707653;-101948247543186341742946644197 -102 16707651;56237757436284617915051117883 -100 \
    16707650;2649856174763869088179 -76 16250285;-581579039912817179957 -75 16250221;-50918718\
    47927856537753 -75 16250220;15620460707817443939119 -77 16250219;9147560472317268647243 -7\
    7 16250189;-2501440420551659580215 -77 16250187;41216456023370648935 -75 16250093;-3818403\
    837481829893325 -76 16250092;2927537567342017183871 -76 16250091;-6924897927952272512923 -\
    77 16250061;1550518368835886327515 -74 16250059;-3750766557034996920975 -76 16250029;-2218\
    8706757514001191611 -77 16250027;797599201298960270417 -77 16250026;914471847949351695803 \
    -75 16250023;189153901465008813153 -74 16250022;-1073205758992706013261 -76 16250021;80848\
    760288130751063 -73 16249997;-12507611973939277046727 -77 16249995;-54333075611616961419 -\
    76 16249994;-220593948720281424005 -75 16249991;-570064207695049748655 -77 16249990;416589\
    5778852219936817 -77 16249989;1415660277333379132983 -77 16249988;1217204071251718592311 -\
    74 16249933;-4581566160371848154707 -75 16249932;-10939182985943601871413 -77 16249931;-26\
    98347301629841700773 -77 16249930;-897252912038865629157 -77 16249928;10779159549467940571\
    47 -77 16249927;-222909849957567811003 -74 16249926;496599791947394299067 -73 16249925;-24\
    13508301786733515221 -76 16249924;-4353263838900964233545 -77 16249923;-140619370209512113\
    8655 -76 16249922;-2423043072030016957863 -77 16249869;-109209467198452020281 -75 16249867\
    \x3b63666450867032870043 -77 16249861;-968951069710997880491 -76 16249860;-122019009891155\
    7726293 -76 16249858;12389056380419128395583 -77 16249165;16178334228151729377051 -77 1624\
    9162;53647144063568222256207 -77 16249069;21171713539523218361321 -77 16249068;97908827038\
    22768279861 -77 16249067;-1410378350700588531291 -75 16249066;-16434731601729829383139 -7\
    7 16249064;14804314715186413512157 -76 16249063;-2724463763342959045287 -76 16249034;16343\
    121024201526497795 -76 16249031;738384219414787399991 -77 16248973;1269925775207572704207 \
    -73 16248971;-964407985149458980615 -73 16248970;-2121208355104351766751 -73 16248967;-460\
    4107004458566926159 -76 16248966;1929394263702395773861 -75 16248965;233623064877732341971\
    17 -77 16248964;31599478808395672439617 -77 16248906;-49486318591342865477 -68 16248904;-6\
    18999761186104241895 -74 16248903;7489773847129625875883 -76 16248902;30453277715966669838\
    485 -77 16248900;13169219892603575293 -73 16248899;5339386845609938819375 -76 16248898;125\
    48632547369 -49 16186701;-52018089664897 -51 16186698;-69805444668915 -51 16186605"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 4608).take 440) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows.drop 0).take
        440 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 440 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 579
    (certificateNumeral% "720232368796380482784758220850158729070337506741221060475353435202442\
    7328859206404804467130264986400790181104939842930562102733575736041571049321369906113840\
    4986555243446578007904462042528555744465444380375548417972359331701694568819790061157335\
    20768930949958775970873461230001028923183579675986262054229")
    (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.take 139)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 4608).take 440)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-45321159943719 -50 16186604;-8313617\
    1865329 -51 16186603;-122745726734709 -49 16186602;-120101732573939 -51 16186600;-49141884\
    584017 -50 16186599;-4152961065593 -49 16186509;15386370437 -39 16186507;211571497015521 -\
    51 16186506;37742017305563 -51 16186503;14612119612509 -51 16186442;1573558482957 -47 1618\
    6440;30181793236889 -49 16186439;-48498033221165 -51 16186381;-58531112335881 -51 16186379\
    \x3b8946716961457 -50 16186378;-58943387280469 -51 16186375;4402785794205865536397 -76 161\
    84749;2483779282599795932129 -76 16184685;-14244060118365126050557 -77 16184684;1129697794\
    0509148532363 -76 16184683;63419246262101629147659 -77 16184653;42644442653049732346393 -7\
    7 16184651;-23869881702631 -49 16184650;64904086959139970999507 -77 16184557;-522847835278\
    0926189205 -76 16184556;18168438806340218130383 -77 16184555;-5337837450237 -44 16184554;-\
    149915919801827 -51 16184552;-15584640923813 -50 16184551;3910921122064334616897 -76 16184\
    493;-4232223805212363427295 -77 16184491;3670195678400462528753 -77 16184490;1732114757489\
    5537569249 -77 16184487;4280487744954741889269 -76 16184485;43512665378634075127 -73 16184\
    461;3846236435670995624735 -77 16184459;16195050696887489846439 -77 16184458;9560804076671\
    532031769 -77 16184455;-4094666997608472031263 -76 16184453;3094784353425737435501 -76 161\
    84452;11598025140373988464339 -77 16184397;-11121459152811076235079 -77 16184396;114468962\
    8900104861451 -74 16184395;6991101221080035840113 -76 16184394;20662804585180517750657 -7\
    7 16184392;2136384047038088821095 -76 16184391;-977187482395906079475 -77 16184389;-123528\
    37733317225045 -76 16184388;-899646922155866060083 -74 16184387;6115841734164022972203 -7\
    7 16184386;495107744628430937607 -76 16184333;194830680279660085141 -76 16184331;398399378\
    08765 -50 16184330;25569093766043 -51 16184327;-1131692906632954344693 -76 16184325;-18816\
    1063961016146897 -73 16184324;1436113466925676286921 -77 16184322;885360793229647318727081\
    3446975 -102 16183629;6752127465053655021637 -76 16183626;9430790936061952679622712294677 \
    -102 16183533;287871713684649819665105428945 -100 16183532;-19916712518714200699600206753\
    9 -101 16183531;-2258745878770067899919863474009 -103 16183530;152930108257546149592053568\
    655 -103 16183528;4059625823476741850935746249127 -103 16183527;34190059642685415398676842\
    1369 -101 16183437;999899458824140917113547400675 -101 16183435;38314735211513504590875486\
    51271 -103 16183434;494049931802707055605771358503 -103 16183431;-709596022577564527847325\
    142587 -102 16183429;-58531343486671388565168636265 -99 16183428;3776990159086294281541429\
    604179 -103 16183370;1133384999680130217115605653371 -103 16183368;11887301042144608801765\
    1188605 -101 16183367;60794851723508976334748266885 -98 16183364;-146583624728535388256232\
    079115 -100 16183363;91533726740599879978887515451 -100 16183362;367045079372711 -51 16178\
    509;-101473806994527 -51 16178506;-114035987260731 -50 16178445;-51154033931933 -50 161784\
    44;-592378837362685 -51 16178442;-59970911414153 -49 16178440;8604335564281 -51 16178413;-\
    115655768102331 -49 16178412;-155887253496517 -51 16178411;-513509534973877 -50 16178410;-\
    536378833595917 -51 16178408;-236014107108323 -51 16178407;58269257944807 -50 16178317;-19\
    301533982743 -50 16178316;-20228885381093 -50 16178315;-333956500780553 -51 16178314;-9949\
    500489467 -51 16178312;-53880363084829 -51 16178311;-317647607730411 -51 16178250;-1288443\
    02919759 -51 16178248;-145048875369339 -51 16178247;-19526028511739 -50 16178189;-12468299\
    150707 -49 16178188;-77027896941167 -51 16178187;-90194388374253 -50 16178186;-23421077555\
    677 -49 16178184;7565875900871 -50 16178183;-600485386517013 -51 16176525;-23327633072079\
    5 -50 16176524;-74021622197961 -48 16176492;-88008463993841 -50 16176491;-212684671203861 \
    -49 16176301;677414305967479 -51 16176300;-1014023076246027 -51 16176299;-109772459772437 \
    -51 16176298;-249831509241147 -51 16176293;-324722249622703 -51 16176269;19725334772251 -4\
    9 16176268;-219844526142439 -51 16176267;-998545444507403 -51 16176266;-273389086524617 -5\
    1 16176264;-128484774299749 -49 16176261;-125270514945719 -51 16176260;-367204735125679 -5\
    0 16176205;433057798406903 -51 16176204;-296250493174059 -51 16176203;-434377379565279 -5\
    0 16176202;-33259092503693 -48 16176200;-228755796152029 -51 16176199;-634023109571743 -5\
    0 16176197;-326356374080119 -50 16176196;-189921902145611 -51 16176194;-68509000304677 -4\
    8 16176140;-105468268880531 -51 16176139;-199190255115605 -50 16176133;-215108431918953 -5\
    1 16176132;-99738648870005 -51 16176130;-309972733329871 -51 16175245;-3389778095342229 -5\
    1 16175242;-545262319312449 -50 16175240;-354968359489357 -50 16175237;223076038309783 -5\
    1 16175236;-2873434851889855 -51 16175178;-1188706882377841 -51 16175176;-109062824644226\
    9 -51 16175175;-1551738826642645 -51 16175172;-127328366408217 -49 16175170;-6402575657460\
    268211521 -77 15725932;400982105709891072657 -73 15725931;2439249583985145650843 -77 15725\
    804;-927653409765131883617 -76 15725803;5871573431617813223099 -76 15725771;-7323742206362\
    353066249 -77 15725739;1006593252546073447949 -75 15725735;4878006910617203866083 -77 1572\
    5734;195722422213330223587 -77 15725733;1537794710191400113093 -75 15725644;-4171265226944\
    41379109 -76 15725643;2534551117556801731343 -76 15725640;-153821483705771760039 -74 15725\
    639;-1287683854272642438773 -76 15725638;5595998006670077386411 -77 15725637;-945323124478\
    294431753 -75 15725635;-542410299133511585201 -75 15725634;2782669062776298299701 -77 1572\
    5579;276987061632338824991 -77 15725573;212397895395397491153 -76 15725570;-27852326852788\
    835407485 -76 15724780;1107559553851701428571 -74 15724779;-5732614776008547962979 -75 157\
    24776;2157400631581677012423 -75 15724775;-1102659484349415932001 -75 15724743;36444225732\
    27868255159 -77 15724711;-188879742261254916339 -77 15724710;-7466084317486707011051 -77 1\
    5724709;10528747149219450854611 -77 15724616;6509916432358171052175 -76 15724615;343381466\
    824176525673 -73 15724614;-1421183508815986595305 -77 15724613;-756970710885995749029 -77 \
    15724611;-6459577883665177184645 -76 15724610;-52018089664897 -51 15709613;-77186216308394\
    7 -51 15709549;-49582385261373 -49 15709548;-125849958701705 -51 15709547;-4152961065593 -\
    49 15709485;15386370437 -39 15709483;48738732018771 -51 15709421;17254182890201 -50 157094\
    20;41882125424323 -51 15709419;17252363130307 -51 15709389;-90763125684575 -51 15709387;71\
    775876664509 -49 15709357;-41720264550187 -51 15709355;211571497015521 -51 15709353;-11623\
    3213689095 -51 15709351;-162314799335519 -51 15709350;-34492397672591 -50 15709349;-216948\
    933235695 -51 15709261;-211183884715413 -51 15709260;-227869490510741 -51 15709259;3774201\
    7305563 -51 15709257;53390141289119 -51 15709256;36299822682093 -50 15709255;2586325990044\
    1 -49 15709254;-28415294548391 -47 15709253;-40037349897839 -50 15709251;-82218315420693 -\
    50 15709250;-38815681555627 -50 15709197;-21054482629943 -49 15709195;-57995659117491 -50 \
    15709189;101349148643 -46 15709186;48638766507443 -51 15708461;-23869881702631 -49 1570845\
    7;-70889864082309 -49 15708397;910166773789 -45 15708396;176910989694673 -51 15708395;-467\
    565691230023 -51 15708393;-135289378646143 -51 15708392;-18357848931013 -50 15708391;11637\
    1476431389 -51 15708361;25281156799157 -51 15708359;-30796970498439 -50 15708329;649933145\
    65307 -51 15708327;-13417625683827 -50 15708326;11828054362141 -51 15708325;-4831988330249\
    15 -50 15708233;-99162112880299 -49 15708232;-88779817620253 -49 15708231;-3616423531079 -\
    51 15708230;-193532407768107 -50 15708229;-131719991440105 -50 15708227;-30886688860725 -4\
    9 15708226;-543505993575798655995 -73 15660396;333841601750249594345 -73 15660395;51815483\
    21355397137721 -76 15660268;-8339177966956108740423 -77 15660267;4172666132621180869873 -7\
    6 15660203;2754141848617798583137 -76 15660199;1884665577707061041559 -76 15660197;-235429\
    1043479901033279 -77 15660108;485947621524970885363 -77 15660107;42786866181880837589 -71 \
    15660104;-1172646852119757004871 -76 15660103;385573244188858152321 -77 15660101;-94415725\
    4353378547331 -77 15660099;154907527248687647029 -77 15660098;3392502302293304570353 -77 1\
    5660043;-178029140854345746447 -76 15660037;705545641640374007397 -76 15660034;-1808491280\
    133386536900601875619 -102 15659244;10701360334702051127806760289 -97 15659243;24704935105\
    6172922712596348899 -100 15659240;672466370847890033645274334519 -102 15659239;15613516609\
    11945542654190231703 -103 15659175;-859462830273680437643202119891 -103 15659173;189290492\
    484892538058975366923 -101 15659080;-621197640910464602003813622805 -102 15659079;-5598585\
    53317704538285720822985 -102 15659077;448830985375662444879318896309 -102 15659075;-199962\
    694477152235487476131471 -101 15659074;-37676379652415 -51 15644077;-346151964892149 -51 1\
    5644013;-20040893129957 -50 15644012;-40487958754349 -51 15644011;-1188425695253 -50 15643\
    949;27393100078857 -49 15643947;26313476903221 -51 15643885;118854421896061 -51 15643884;3\
    9361006014131 -49 15643883;582281199834879 -51 15643821;268401618411821 -50 15643819;34910\
    14067859 -45 15643817;36508202910833 -49 15643815;17210255648847 -51 15643813;306794455284\
    585 -51 15643725;-22271145677513 -49 15643724;49489805214509 -50 15643723;17068004242951 -\
    48 15643721;187682151338065 -51 15643720;56308420837087 -50 15643719;-82024731274005 -48 1\
    5643717;-85515722193177 -50 15643715;-34029288938003 -50 15643714;-3674573965473 -50 15643\
    661;16890908140505 -51 15643659;8219278933267 -48 15643653;21366109175675 -50 15643650;-10\
    309732974536181819447 -77 15642925;3242896002652320588699 -76 15642921;-225478364433973903\
    5057 -71 15642861;-7839714449414383836549 -77 15642860;-10622441300579678700461 -77 156428\
    59;58508950603948346405953 -77 15642857;1340525246124320048397 -77 15642856;47081361691840\
    52235951 -75 15642855;187218591716143479625671 -77 15642793;17877738363661587040077 -77 15\
    642791;17759489670219088683977 -77 15642789;-17006370349312919223257 -77 15642697;24323206\
    6002781552227 -73 15642696;-37012012845218508380057 -77 15642695;-8027884098283649475169 -\
    75 15642693;-16349759620547390361783 -77 15642691;-1968630341641105770915 -77 15642690;-50\
    87784690427113825339 -77 8322412;-719812701468128550037 -77 8322411;230569177502949681575 \
    -72 8322347;3141353528919518847121 -77 8322346;-1312244954707600577721 -77 8322345;1313201\
    950614785060153 -77 8322284;-4234959352993346972527 -77 8322283;1153839918308206904675 -7\
    7 8322281;1096475793062830241325 -76 8322280;2548010230532420341943 -77 8322279;2982420068\
    624281025855 -77 8322187;-1085206917341492091475 -75 8322186;615515545280760653175 -76 832\
    2185;-356964682288635164021 -74 8322183;1491580838350715129987 -77 8322124;196984676234033\
    366973 -76 8322123;-485770502195214147313 -77 8322121;-1152147298774618729285 -77 8322120;\
    -455041725518459922649 -77 8322119;-334839140449100279105 -76 8322091;30951144566040521201\
    97 -77 8322089;-1183871103398817322619 -76 8322087;923764121056713514259 -77 8322059;25951\
    70673166606976575 -77 8322057;-291941115807391872687 -76 8322055;-3191117372421667780547 -\
    77 8321388;-83336369849467787771 -75 8321387;35919350030725961726861 -77 8321323;-19464375\
    8867412441785 -76 8321322;4400632833311194753327 -77 8321321;-8236896955662535289007 -77 8\
    321260;5040967831455508100893 -76 8321259;-10321284270473394466611 -77 8321257;-1157776785\
    692659735299 -75 8321256;830206382688042812933 -77 8321255;-218837248821345934889 -73 8321\
    163;-6851906750696999111087 -77 8321162;215669003129078833727 -73 8321161;1901007919861951\
    308261 -76 8321159;614954579166667435497 -75 8321100;-1343153373535982704867 -75 8321099;-\
    4766947031089136455375 -77 8321097;3810184665827086452847 -76 8321096;18246112234042951216\
    67 -75 8321095;1046643200031559552203 -74 8321067;7103637892665272222043 -77 8321065;63831\
    30557846135939809 -77 8321063;-1467301327911452980657 -74 8320364;-1058011263182297202436\
    7 -77 8320363;-17927936793863928730507 -76 8320139;-33817507829750557328851 -77 8320138;13\
    295617793314708458543 -77 8320137;285122403331879957549 -75 8320133;-146976701227453323869\
    3 -77 8320132;-28073708890950239119443 -77 8320076;-22959140380229606728765 -77 8320075;-1\
    167605345757916311425 -72 8320073;-2490696181762507246409 -76 8320072;-7455954805954759676\
    679 -77 8320071;303605559488455642313 -76 8320068;-224869390831485851073 -77 8320067;-1136\
    353760936825733419 -77 8320066;-1590568442024699004243 -76 8320011;-124907072513664230825\
    1 -77 8320004;-3275662749983938657849 -77 8320002;95859929596091052701073703485 -102 83193\
    40;1267697766321468624173316087201 -103 8319339;-1146114336931567078056801862007 -103 8319\
    115;-781559226141974937015603318311 -100 8319114;777868163019836225626176234395 -102 83191\
    13;-1901313039560203357743976347815 -103 8319109;1936890584152648435534613458325 -103 8319\
    108;1021983375357937696866925663773 -103 8319052;-2104236771187062412097497075445 -103 831\
    9051;-1248018541165204151272347537625 -101 8319049;-133243999477224763857014869077 -101 83\
    19048;-567461804798781835035748215587 -103 8319047;-1087392949910113044873281540037 -103 8\
    319044;-526243822015455567780986755027 -103 8319043;168982288993270105868277821187 -102 83\
    19042;8708518450104842320903 -77 8124716;-1946747579529131026339 -77 8124715;-783933287346\
    0511636599 -77 8124714;7307308216609405001389 -76 8124713;-7775589035874849472179 -77 8124\
    652;46938703088021243659 -71 8124651;1689430868422144960527 -75 8124649;606513079849894878\
    137 -73 8124647;2387438910144389161535 -76 8124617;12626363974451914308071 -76 8124615;198\
    3597715117756545229 -76 8124556;-2626829963387643145687 -77 8124555;-666534341676946894014\
    3 -77 8124554;-2727915890905798361545 -75 8124553;-6232952014504982668929 -77 8124551;-276\
    561850544198443807 -72 8124550;1153777268106809717183 -76 8124549;-526883147630794286345 -\
    75 8124548;2010573143963494427027 -76 8124524;206646602856908708525 -76 8124523;-213351739\
    7650323835957 -74 8124521;-13950054212948081433151 -77 8124519;1867805979171604814645 -76 \
    8124518;-183757561960265668279 -72 8124516;-3305101189831671573139 -77 8124515;-1314319836\
    2038207690973 -77 8124492;-992299397652501666749 -76 8124491;-3155186587250640242299 -76 8\
    124489;-9699421352041661947065 -77 8124487;-7199985918452369514619 -77 8124486;-1506117928\
    550832673891 -75 8124484;3824171365997460131775 -77 8124483;-713741883176730487021 -76 812\
    4482;41688140767923190809 -76 8124457;1281499266491946993269 -77 8124455;27766484987690181\
    0045 -75 8124452;767415452421380390231 -76 8124451;-1015599063830395445449 -77 8124450;-43\
    94993220027527532399 -77 8123788;-642540741875276794505 -76 8123756;-15119184550689196362\
    3 -72 8123755;-747299761339445861127 -75 8123692;-4285149884284428282243 -77 8123691;-2562\
    650467718651216999 -76 8123628;689536412158524162019 -75 8123627;286331581506880791773 -7\
    6 8123596;-1433636696089432277743 -76 8123595;2753835396138583897149 -75 8123532;123807809\
    22112247890293 -76 8123531;-99067482888442301689 -75 8123530;-388115592714765177215 -76 81\
    23529;1534241940601778553245 -77 8123527;31060787585213461809 -77 8123526;7343663955600216\
    715465 -77 8123525;505221173534095684305 -76 8123524;91303624797065714763 -75 8123500;-685\
    206057059028377417 -76 8123499;357654381392928576229 -77 8123497;-988171518591714831981 -7\
    7 8123495;4752712107312276349443 -76 8123494;-1935418354289552791253 -77 8123492;345608943\
    8203345977239 -77 8123491;1929648445760655342027 -76 8123468;5015441338705363964885 -76 81\
    23467;127650154267615843389 -73 8123465;453434397795371957567 -74 8123463;5017922169545226\
    79231 -77 8123462;10707740210490770306935 -77 8123460;-13377256717769498031 -70 8123459;-9\
    8584502849175129449 -74 8123458;2801420321277198888421 -77 8123404;83735518236054130051 -7\
    7 8123403;-30137364574744443079 -74 8123396;-433238236418290164879 -74 8123395;33562844248\
    28463232671 -77 8123394;5340556288463878420023 -77 8122764;-15222263923920690378761 -77 81\
    22732;-5916375455440400255621 -77 8122731;570636656577616003765693034673 -102 8122668;1248\
    991741577098189513 -75 8122667;-179774775430257054216693390909 -101 8122666;84738617567804\
    646231784145439 -99 8122665;-456395904386951755024995711965 -100 8122604;-3097048188091111\
    955795 -75 8122603;1046519160485876556405982255299 -103 8122601;4924982617316657835383 -7\
    5 8122599;-8301488224953876868573 -76 8122572;-4458918154796347881477 -76 8122571;51034273\
    620710713383214615347 -100 8122569;-390944907672094895719083242599 -103 8122567;6061340081\
    73563487648459930253 -102 8122508;20002970889421619951145 -77 8122507;88317887041988860517\
    1545314207 -103 8122506;-23427177015321219207370234003 -103 8122505;1178450968837978795954\
    598665937 -103 8122503;875671408878330654639727046641 -102 8122502;21109707246190996715446\
    9057365 -102 8122501;-1643130298169594396918111051087 -103 8122500;56758314447826844329928\
    9859987 -102 8122476;22810468579086064078193 -77 8122475;1234914364084272535551107606055 -\
    103 8122473;298166227246885520004050179533 -101 8122471;-117825112691010760598228021193 -1\
    02 8122470;212560863758235032205001095701 -101 8122468;2016627662291458285068278047735 -10\
    3 8122467;-228386901628135691684393498315 -100 8122444;-11216549571975098284731 -77 812244\
    3;-2187167118458307429765713870887 -103 8122441;2028479845649396938757 -75 8122439;-117393\
    4768671418924851489895171 -103 8122438;1274877846546469143388124371835 -103 8122436;525297\
    084670959241170024492143 -103 8122435;4685367283021759018709 -77 8122434;-21403367867657 -\
    49 8120460;114441599173101 -51 8120459;35133666820615 -51 8120458;-6982732463505 -49 81204\
    57;-92891104316361 -51 8120453;-32826911504109 -48 8120452;185533311979059 -51 8120428;-24\
    686790163263 -49 8120427;-3556592624987 -48 8120425;-88253636452967 -50 8120423;-415022014\
    403237 -51 8120420;-15486784949655 -51 8120419;6396535571623 -47 8120361;312768230720715 -\
    51 8120359;110841174404735 -51 8120356;-37815683964681 -49 8120355;8064145491577029691523 \
    -76 8059180"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5048).take 102) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows).drop
        440).take 102 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 440 102 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 614
    (certificateNumeral% "898846567431413437017775666390848556998773753024738740549610008540413\
    5795034400270432632874230745718596436008420768522019887028705823558187188020983777224177\
    7984484969060032264281158316297193396276152041117918836397044093097181692312075354947798\
    260291561896305541422477063478049838757631758191312832204636160")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 139).take 512)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5048).take 102)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1308942494182471998697 -75 8059179;-1\
    3045644016754790584973 -77 8059178;15628783118668599333181 -77 8059177;3308470388903645052\
    677 -77 8059116;-197270848555832741573 -77 8059115;-5183463861541726747397 -75 8059113;408\
    1147000488350659559 -76 8059111;-1185281572515736080703 -77 8059020;111630871352466547326\
    7 -77 8059019;-860844999029473090811 -75 8059018;9912196794074699289157 -76 8059017;-23020\
    680211187246297245 -77 8059015;-1313482318646473331253 -76 8059013;1010941004345198732879 \
    -76 8059012;2287639441122114394387 -76 8058988;-65947339417846005667 -73 8058987;500454412\
    3171733351955 -77 8058985;-4041192762331731570285 -75 8058983;14061133216298469855083 -77 \
    8058980;-2802062069460182658619 -76 8058979;-6528783053272898376473 -77 8058956;-318462482\
    707063737283 -74 8058955;-17281764779774947458707 -77 8058953;-4696141527891446602435 -77 \
    8058951;2204830982700265166897 -76 8058948;311286685191553203029 -76 8058947;3298277939447\
    090805103 -76 8058946;23623152482698307246211 -77 8058921;-10403734963380883487927 -76 805\
    8919;-7303116531256304282489 -77 8058916;2454009628682773178055 -76 8058915;-1036010472658\
    19957749 -76 8058914;1876221451291495384545 -77 8058252;-7840201846110532514121 -77 805822\
    0;2081385949237555735585 -76 8058219;-7450038217363075533107 -77 8058156;-3686516534857963\
    01993 -74 8058155;-3611258597126179657989 -77 8058092;-12693665824151378097 -75 8058091;18\
    98223897368922565209 -74 8057996;29571687395327749991 -76 8057995;1311422187866046745325 -\
    76 8057994;-7802208060707531201477 -77 8057993;-3345445438344631658075 -77 8057991;6220227\
    351391746699685 -77 8057989;-5438573554767261485741 -77 8057988;2839940150111756855107 -7\
    5 8057964;-180492957459359230489 -76 8057963;2086666076997374553901 -77 8057961;2650432161\
    73341107721 -77 8057959;4691475423349171592681 -77 8057956;1103996027407792525417 -76 8057\
    955;1403716010853609523169 -74 8057932;434639615231360938491 -73 8057931;-6621917657320861\
    42393 -77 8057929;-1245351339424322598007 -77 8057927;1327405529487830801779 -77 8057924;-\
    1636114072543990455807 -75 8057923;-5683525034221849729751 -77 8057922;-450761713317901426\
    7489 -77 8057868;1278198373500478440419 -77 8057867;407915846228974077643 -75 8057860;-189\
    0156266991947640029 -76 8057859;1698179918678932789341 -77 8057858;962583742298498944743 -\
    75 8057228;-2033426538548509357285 -74 8057196;413655353172043520789 -75 8057195;841882832\
    12062048463015 -77 8057132;15817154617549496192933 -77 8057131;-11855818522293653604127 -7\
    6 8057130;4804206425281599646683 -76 8057129;18046731487918777709581 -77 8057068;-27671462\
    335933877613697 -76 8057067;4498389988005857643245 -74 8057065;5679874713990905312841 -75 \
    8057063;-1895139682327240430865 -77 8056972;-26375498288203623691065 -77 8056971;-33079363\
    495665871413925 -77 8056970;-30174645611093764753277 -77 8056969;2391510148941972281625 -7\
    7 8056967;-2199600648668569162401 -76 8056965;-2214421924854060751523 -75 8056964;40139607\
    89568363448437 -77 8056940;15762639909684821038725 -76 8056939;20892777228823658393431 -7\
    7 8056937;9834501402497776841267 -77 8056935;-14703004371394682081363 -77 8056932;21740247\
    05796809805171 -75 8056931;-1942904556182104405043 -72 8056908;-20472446638723149434579 -7\
    6 8056907;-21635919174856156609783 -77 8056905;-27321143031747753752985 -77 8056903;232987\
    6320396648858853 -73 8056900;914958955125892585161 -75 8056899;4849299407910136205869 -76 \
    8056898;-6936676263149 -50 8055084;-29125306193140026006137 -76 8055083;268085652341450620\
    14519 -77 8055082;-295555219924907418341 -72 8055081;-11594504424467 -51 8055020;848777652\
    6413068774847 -76 8055019;22459906379382638744321 -76 8055017;-4798017505082654855935 -76 \
    8055015;-22968087183745 -51 8054924;2832342108774512024965 -75 8054923;9882758323782236443\
    399 -76 8054922;-9763024417196012029977 -77 8054921;-4428339265816941559967 -75 8054919;-8\
    52305787844211852679 -76 8054917;36189091223468596832301 -77 8054916;-3442196421509 -51 80\
    54892;-46972228850830597886651 -76 8054891;96788891117209973127 -71 8054889;30680749520568\
    98070835 -75 8054887;55964066687210694150573 -77 8054884;71728269240569 -49 8054883;-37959\
    818458114476244811 -77 8054825;-21958610282174442088009 -76 8054823;804634727671307299123 \
    -74 8054820;20885240821123302893369 -77 8054819;35075219839735 -48 8052876;19228012456998\
    7 -51 8052875;149145567368147 -50 8052874;-78677384061595 -51 8052873;-17398505868281 -51 \
    8052869;190477858674115 -51 8052868;236588097910015 -51 8052844;440577911880919 -50 805284\
    3;-100092559030761 -51 8052841;-267865156192597 -50 8052839;-173223170478935 -50 8052836;-\
    16632439166345 -51 8052835;-3548148690556395942047 -76 7992684;-12344407257719792061135 -7\
    6 7992683;12203808291847702924781 -77 7992619;-13879210604801028212635 -77 7992523;-902093\
    9943250732159689 -76 7992459;6323723499519657094281 -77 7992458;-1227636548158082910945 -7\
    7 7992457;-4719249010064038950033 -77 7992454;606180264884215082171 -74 7992453;-874571917\
    844816751743 -76 7992452;-5482213561152222245325 -77 7992396;-2688452668638924647369 -76 7\
    992395;16670082935514080284919 -77 7992393;3599785006496043591407 -76 7992390;224215278990\
    2714566967 -77 7992388;640191391965850424731 -74 7992387;-2015643366610068690421 -76 79923\
    86;-566204600103030830545 -75 7992331;-375836273366453427739 -75 7992324;43854425786146247\
    7007 -76 7992322;3577970912784717437753219386489 -103 7991595;-234690862384301366224044135\
    7553 -103 7991594;400230182149392244868526229051 -102 7991593;5853722094067097030159412675\
    1 -98 7991497;3153128392448283448066254625041 -103 7991372;-231590746631446220740895148286\
    5 -103 7991371;-80205188693174834734284086701 -103 7991369;163972207396958224741583048223 \
    -101 7991366;-2394057790042345883488424188711 -103 7991364;-89421122195664183678658630480\
    5 -102 7991363;-215573338563658636056287105963 -103 7991362;18323803501013631660273 -77 79\
    27148;1095537999173083195 -64 7927147;-665540747291644988881 -77 7927083;63448824054389478\
    27399 -76 7926923;252882167153297804747 -73 7926922;-530193047688798914805 -76 7926921;560\
    3380676907354369179 -75 7926917;-296593013659719187081 -75 7926916;1068922126022302756457 \
    -75 7926860;3356017195373812836293 -75 7926859;2137498441108751155409 -77 7926857;16381664\
    941896167700841 -77 7926852;8651629834525409128971 -77 7926851;714165854559931682635 -73 7\
    926850;5384616314311765008291 -77 7926795;23616132243230882679371 -77 7926788;185242657906\
    64979054333 -77 7926786;-3620642601006726326717 -76 7926059;-14618840913795311893667 -77 7\
    926058;-3623758854481202649995 -76 7926057;-40213894126192614933981 -77 7925836;-181284967\
    80304457713861 -77 7925835;-10516644163046131316579 -76 7925833;-4354693829346336541675 -7\
    5 7925828;5077330159932612276865 -76 7925827;-9422475470043610279795 -77 7925826;555340754\
    3807036715443 -77 7338283;815499703404704961385 -73 7338281;345451760678982677539 -76 7338\
    220;99629817804077649687 -76 7338219;-3176351119967534154099 -76 7338217;-3656031251800348\
    169547 -75 7338216;5014204385947169787449 -75 7338215;976604481895 -48 7338187;26534015879\
    042660204841 -77 7338185;23559374143521278344471 -77 7338183;34533860620761 -51 7338182;38\
    8825295251409303155 -74 7338155;-1637530735456115300729 -76 7338153;-846367022088284702303\
    5 -75 7338151;412192870173450654121 -76 7338150;627674861826588477413 -74 7338149;35535863\
    27229131422127 -77 7338123;-9692629050125512261383 -77 7338121;-7603996292940209876349 -7\
    6 7338119;1162957067631651573933 -77 7338118;4992520865021704049267 -77 7338117;1306490087\
    694191678207 -76 7338116;326276858964570555605 -77 7338060;-2951480782805397712137 -77 733\
    8059;53908811948959314267 -73 7338057;-6894763999659963502615 -77 7338056;-944369703645151\
    024071 -77 7338055;-6714619729871902222867 -76 7338054;940099571177720471437 -75 7338053;4\
    28328178745552994115 -76 7338052;-535104306764007613863 -77 7338051;-105843678942287741693\
    3 -77 7338050;-527284452823 -51 7338027;158926264886867588845 -76 7338025;3410804114772238\
    838449 -75 7338023;13012232517411 -51 7338022;100064663528354908509 -76 7338021;3230509534\
    29806193533 -75 7338020;-1176026685372068099325 -75 7338018;23184198162195 -52 7338017;-12\
    687377428405340395763 -77 7337324;-6716661639946327121761 -77 7337323;29824200686242810258\
    55 -77 7337259;1866665834449176608955 -76 7337196;515790966792151413575 -76 7337195;-51677\
    01149004650551967 -77 7337163;4082259900524437741449 -76 7337131;-1085206917341492091475 -\
    75 7337129;-387718078194593621381 -73 7337127;-1977703818083901103451 -77 7337126;38702673\
    65422611735783 -77 7337125;2368118429744644257021 -75 7337099;615515545280760653175 -76 73\
    37097;902542429149028341133 -74 7337095;-677278565262976182409 -75 7337094;211453157689413\
    9809015 -77 7337093;-1312244954707600577721 -77 7337092;-1143794112125854089733 -75 733703\
    6;-12185832928582474256647 -77 7337035;-356964682288635164021 -74 7337033;1857507247019240\
    410485 -77 7337032;-1282754310541055123775 -77 7337031;4220053614328458296477 -77 7337030;\
    366818205827658611031 -76 7337029;2204210028713330024885 -76 7337028;101992614115132614069\
    3 -76 7337027;2362687179249798288939 -77 7337026;-2262064049191139010425 -77 7336971;-5410\
    79460113172986685 -76 7336965;1757779951671118603129 -76 7336964;-21799371291524912747 -7\
    7 7336962;-109079557805816137841 -71 7336300;1702218943728284021789 -76 7336299;-346226220\
    73757080460281 -76 7336235;4553328459293527413393 -76 7336233;-7241164552426598660145 -77 \
    7336172;9584689176880685739533 -75 7336171;-58281713897969486563735 -77 7336169;-555987695\
    5344718501219 -75 7336168;16262964312635586626425 -77 7336167;337908540855144544735 -72 73\
    36139;-13218785127873808508839 -77 7336137;3886756145531352067583 -77 7336135;242182375228\
    42740667461 -77 7336107;-14004580178652379537739 -77 7336105;-17479217801883448562691 -77 \
    7336103;3950474324373571739491 -76 7336102;-865035486765738227825 -73 7336101;200102603252\
    04015187049 -77 7336075;7220840626365771508997 -77 7336073;18471160721848304612873 -77 733\
    6071;47561324395143430737 -76 7336070;4831392170263877749853 -77 7336069;36003283094678439\
    17309 -76 7336068;-29226141237650869814401 -77 7336012;20347434111588518013853 -77 7336011\
    \x3b5880490092627036072557 -77 7336009;14629916479291972272155 -77 7336008;389963478237978\
    6926861 -75 7336007;6460626425984853217499 -76 7336006;-31718317161384062728453 -77 733600\
    5;7809196419503462477255 -75 7336004;-5023904052127672836573 -77 7336003;-3315459885817748\
    897077 -76 7336002;-7076632271371 -51 7330156;-5317777513663 -50 7330092;-108137495759523 \
    -51 7330091;-405748776254129 -51 7330089;58269257944807 -50 7330060;-188587170300413 -51 7\
    330059;-506486725379449 -50 7330057;-101473806994527 -51 7330056;-44708019391907 -49 73300\
    28;-55578141335537 -50 7330027;-444934251455483 -51 7330025;-854925540477515 -51 7330024;-\
    238237068373363 -51 7330023;67327114377711 -51 7329996;26545939825 -44 7329995;17405042231\
    1 -48 7329993;119872245793695 -49 7329992;-206757674572571 -51 7329991;38426897862509 -51 \
    7329990;-203240049690363 -50 7329964;-323201189702313 -51 7329963;-47454861154721 -49 7329\
    961;458311394832223 -50 7329960;-26121117760193 -51 7329959;-9083184248109 -48 7329958;-12\
    3996594355099 -50 7329957;18178285190243 -51 7329932;-64862477906951 -50 7329931;-29714004\
    7810541 -51 7329929;-58502228104027 -50 7329928;-432818414856043 -51 7329927;7929959286453\
    3 -50 7329926;-65138466879953 -48 7329925;-98598339899711 -49 7329924;-32996909314523 -51 \
    7329868;-12576486099349 -48 7329867;-462133001950449 -51 7329865;-131090664266783 -51 7329\
    864;-305645748213585 -51 7329863;1047453305375 -51 7329862;-929165282936421 -51 7329861;-4\
    41640988740615 -51 7329860;-37155455570443 -48 7329858;12597624922777 -50 7329836;-1679849\
    0189707 -51 7329835;-102125619651341 -51 7329833;-58238256034669 -49 7329832;-675352161948\
    67 -50 7329831;-2760086418041 -51 7329830;-174772686159423 -50 7329829;24671094952487 -50 \
    7329828;4608170801535 -50 7329826;9557604218709 -51 7329825;35816547013509 -51 7328044;-26\
    9108544137149 -51 7328043;5883815154181 -50 7328041;-109772459772437 -51 7328012;-56473218\
    825695 -51 7328011;-103204819786427 -50 7328009;-249831509241147 -51 7328008;-31536467776\
    5 -46 7327980;123258929068005 -51 7327979;-419399772360143 -51 7327977;-129604686945161 -5\
    0 7327976;167377238543 -45 7327975;25256183246131 -51 7327945;895239454583433 -51 7327944;\
    8052312199457 -48 7327943;-304375714633977 -51 7327916;-63109811850395 -49 7327915;-127868\
    184547531 -50 7327913;76580129297497 -51 7327912;417403377811479 -51 7327911;-209067136829\
    47 -47 7327910;-228194500021277 -51 7327909;-110951320052267 -51 7327884;-154469311169651 \
    -51 7327883;-21288635310059 -48 7327881;-6884836049655 -51 7327880;-11594824168347 -48 732\
    7879;-4183838915857 -51 7327878;-606187020347109 -51 7327877;15102526982399 -51 7327876;-5\
    5411654711375 -51 7327820;-112241852520303 -51 7327819;-124118772716645 -50 7327817;-48702\
    2255476995 -51 7327816;-167907989516445 -51 7327815;4974596867355 -50 7327814;-11040321129\
    9191 -49 7327813;-342508601925847 -50 7327812;-24983429965437 -51 7327810;20243661476927 -\
    48 7326060;-22180577958949 -50 7325995;14254634654253 -49 7325993;-6696759324243 -51 73259\
    32;14176245732757 -50 7325929;22179454929459 -50 7325928;76793878226151 -51 7325899;-84767\
    47851367 -51 7325897;-41508903021147 -51 7325895;92850685404389 -52 7325894;4334887913777 \
    -48 7325867;1900764987037 -47 7325865;-6145788121085 -50 7325863;7163634955991 -49 7325862\
    \x3b93846759436317 -52 7325861;52363524927469 -51 7325835;33281099838971 -51 7325833;-1165\
    5737427661 -49 7325831;52516271496343 -51 7325830;1040707728617 -45 7325829;23108941498485\
    3 -52 7325828;47718187377481 -51 7325739;19739186603045 -51 7325737;2759089290693 -48 7325\
    735;-1981727622553 -50 7325734;648641655389 -48 7325733;-4677383157711 -49 7325732;3394117\
    1784211 -51 7325729;-82106601282833 -51 7321771;14806811029285 -47 7321769;-3449239767259\
    1 -50 7321765;62721571342209 -51 7321676;-6245402159047 -51 7321675;-188863753116967 -51 7\
    321673;-120541564827975 -51 7321672;-36183329661353 -49 7321671;-735523968919367 -51 73216\
    69;-158302508267231 -51 7321667;-192002820375057 -51 7321666;-23931016153201 -48 7321641;7\
    7766221417873 -51 7321639;-116632389027589 -51 7321637;-14288282823765 -50 7321634;6923928\
    93420224841131 -76 7272747;7966776700585982021961 -77 7272745;19796654211977348810355 -77 \
    7272684;-125695398052278232281 -71 7272683;14196636827586158815443 -77 7272681;16437740554\
    238669180491 -77 7272680;9668092779436945766869 -76 7272679;7482169248244975307131 -77 727\
    2619;-1536942841537428239 -72 7272617;14455589243801540354747 -77 7272615;1396491242808427\
    933665 -75 7272613;1475865594010712359883 -76 7272587;-15741393455533205287285 -77 7272585\
    \x3b4626753806982241973275 -77 7272583;-13618021829920534885 -75 7272581;-1378615324188079\
    835837 -76 7272580;-1239702409631947996625 -76 7272524;3404603675535377600479 -77 7272523;\
    -1947149718868311379631 -77 7272521;158938950953682980501 -70 7272520;23078301743513579858\
    51 -75 7272519;18800139235543361829095 -77 7272517;3840743630972062455825 -76 7272516;-669\
    581192771935834627 -75 7272515;2036046730837397040029 -76 7272514;-5172808692068752379065 \
    -77 7272489;10555851311001007193281 -77 7272487;-6342150220746945854319 -77 7272485;-22504\
    23826132066807081 -77 7272484;715814697430359253895 -73 7272482;-681303412623091985433 -7\
    3 7271788;-4294225571394079086739 -76 7271787;-22286504755969754832793 -77 7271723;-245462\
    2243711150697683 -75 7271660;-12098144819664696027407 -77 7271659;-2884457642045458083289\
    7 -77 7271595;-33817507829750557328851 -77 7271593;-17585475910113851945035 -76 7271591;56\
    8539701815438153515 -77 7271589;1737463754950290216101 -74 7271563;1329561779331470845854\
    3 -77 7271561;3863075293107281409209 -76 7271559;-1549349920582992128461 -76 7271557;-1469\
    767012274533238693 -77 7271556;-13907742157320032533457 -77 7271500;-270681955030089348344\
    5 -76 7271499;-7983084428406989925397 -76 7271497;-2611390528511441979017 -76 7271496;-360\
    587863819403617021 -73 7271495;-4573674492032152979063 -76 7271493;9518993449573851017363 \
    -77 7271492;3100364332521819037309 -77 7271491;-922698906250893123277 -77 7271490;-1297478\
    055501905159461 -77 7271435;-2468742039983242736935 -76 7271429;438140558257887793799 -75 \
    7271428;185084142282382548319 -77 7271426;-56070591923491783157844797215 -101 7270764;1807\
    64112357735388547039698737 -101 7270763;-1902818669335155805292320979615 -100 7270699;1571\
    3920271149286232407 -77 7270697;1475448823615763818500422071131 -103 7270636;1667033871876\
    987687929942619769 -103 7270635;-680621507943593130896232357425 -103 7270633;-219912880599\
    3911303347230401207 -103 7270632;410104212817667011094840149303 -102 7270631;-311348301645\
    7338553941484874987 -103 7270571;-11096728237525133766468435945719 -103 7270569;-617276362\
    9346500371807906525745 -103 7270567;-35297104890563298702228267947 -100 7270565;6427177579\
    288222390337526825 -97 7270539;1561999066492144793909110514587 -102 7270537;29469943300886\
    48634357081446165 -102 7270535;-229074226824628285447143001817 -103 7270533;34051798703585\
    88857477708656021 -103 7270532;-1779004893744666241442413384913 -102 7270476;-338056308717\
    718993901086540159 -102 7270475;-2007738230077334844073788124729 -102 7270473;-24472365966\
    84156519530016771197 -103 7270472;318714734560901165771740022019 -103 7270471;-59117633059\
    599735213835031891 -99 7270469;3338402447210660614067189693267 -103 7270468;-2046386327914\
    247942792092674161 -103 7270467;11035964894279021463981464237 -103 7270466"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 651).take 471) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.rows).drop
        139).take 471 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 139 471
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5150).take 201) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows.drop 30).take
        201 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 30 201 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 672
    (certificateNumeral% "119846208655974614116777443140486120966495042244513485908347829158829\
    5901432404200040857813957315137139071699299585794758335033688913061640360007918485233146\
    8297639695406496953713337105941922923081775859871704994536442949647108506383334625414281\
    3008012981326170001180999295380052864691458467743445755527441066")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 651).take 471)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5150).take 201)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-391785408147 -46 7265676;28043480094\
    377 -51 7265644;-28220343758301 -51 7265580;117719091327 -46 7265579;-35658888333027 -50 7\
    265548;3396001112903 -48 7265547;-6364183092861 -51 7265545;4967420200079 -50 7265544;2688\
    1546439041 -51 7265516;793353097401 -51 7265513;-40244924771921 -51 7265512;-1409146661439\
    1 -51 7265452;3002309915577 -50 7265451;1050016873143 -48 7265449;-7294477544407 -50 72654\
    48;19704264523067 -51 7265447;13111244525381 -51 7265445;-11953344882291 -50 7265420;25270\
    349636149 -51 7265419;-5316086407929 -51 7265416;-3020917426409 -47 7265415;2083747345701\
    9 -51 7265413;7677376901723 -50 7265356;5923423496351 -49 7265353;-9499150584343 -51 72653\
    52;-893675721249 -48 7265349;-6853181243383 -50 7265348;13099587386987 -51 7265324;9841520\
    980085 -51 7265323;2543550903219 -50 7265321;-1547216950733 -51 7265320;-10390925343813 -5\
    1 7265319;9620054039551 -51 7265317;-17511795839649 -51 7265316;18039536603219 -51 7265314\
    \x3b-5855861811371 -50 7265313;10261995309285 -51 7265292;-14876215390953 -51 7265291;6634\
    210990395 -50 7265289;2625079615665 -51 7265288;-3473670929845 -50 7265287;32242401311427 \
    -51 7265285;60883731597 -49 7265284;-3803287183213 -50 7265282;-3573418783549 -51 7265281;\
    7077906595 -46 7265280;13409228152619 -49 7264556;26804546259201 -49 7264555;1765024366999\
    1 -47 7264553;-92892776592293 -50 7264524;69040188359203 -50 7264523;89710791309625 -49 72\
    64521;-233184198395951 -50 7264520;-70625587380185 -51 7264492;265431246252859 -51 7264491\
    \x3b-422166625548011 -51 7264489;556669659060751 -51 7264488;9202867534009 -47 7264487;-64\
    647624470057 -47 7264428;-316710155376131 -50 7264427;-557693952936575 -51 7264425;3845618\
    67934363 -49 7264424;-24723340835171 -46 7264423;-27121367666693 -49 7264421;-273389086524\
    617 -51 7264396;-56529223687707 -51 7264395;9646794568199 -49 7264393;661428751612051 -51 \
    7264392;428418893834609 -51 7264391;-297202829957459 -51 7264389;68651951375163 -51 726438\
    8;-25516699061973 -49 7264332;-68873535161627 -50 7264331;63964730595901 -51 7264329;45771\
    9400395605 -51 7264328;-5745456951519 -50 7264327;-1193481170283997 -51 7264325;-521609402\
    616093 -51 7264324;-38564987139183 -51 7264322;-3948504026911 -49 7264297;-15450736258885 \
    -48 7264296;55421842562509 -51 7264295;-118225450546005 -50 7264293;-69190480224165 -50 72\
    64292;-41794183285001 -49 7264290;-145726918046911 -50 7262572;-74024083652761 -51 7262571\
    \x3b-109314951617201 -49 7262508;-55568061636447 -50 7262507;83765757987761 -50 7262505;-1\
    0547907731825 -50 7262476;-145779220324845 -49 7262475;-318641583003057 -51 7262473;-37636\
    597479883 -50 7262472;-22194624727507 -47 7262444;69691119973659 -49 7262443;-271279307167\
    333 -50 7262441;-11885656176803 -48 7262440;139696648508083 -50 7262439;-641240150166097 -\
    49 7262380;-578696823277211 -50 7262379;-3332647187809 -46 7262377;-144154681886113 -51 72\
    62376;-1022299674530163 -51 7262375;-13028034605277 -48 7262373;-519690126088509 -51 72623\
    48;-178297936456673 -50 7262347;-401336032065025 -51 7262345;-98238262445439 -51 7262344;-\
    351375258136347 -51 7262343;-522139016226245 -51 7262341;15783613503125 -48 7262340;-12905\
    5115279333 -48 7262284;-622917746084469 -50 7262283;-27083120058029 -48 7262281;6600408360\
    53591 -50 7262280;-63067748276571 -49 7262279;-365454885463029 -50 7262277;-82451291690187\
    5 -51 7262276;-125345038554873 -50 7262274;-1716354079498293712299 -74 7261548;79979780498\
    8861581175 -73 7261547;-205497690561995825421 -77 7261483;-7202858021444322739045 -77 7261\
    420;121513958128876435039 -76 7261419;1060769067650231438821 -76 7261417;-2363927001161760\
    62557 -72 7261416;8677471710950616730619 -77 7261415;-2091642007661868607287 -75 7261355;-\
    410860726394433129747 -77 7261353;-2681975997646948451387 -77 7261351;-5891861533066941537\
    619 -77 7261349;-6616542859444913333611 -77 7261323;163428993012127394799 -76 7261319;2123\
    329145962596396447 -76 7261317;-8360306920709975360039 -77 7261227;2170328361804286760821 \
    -76 7261225;6936763353956972229483 -77 7261223;-4136204911211768598857 -77 7261221;2365195\
    41379168454375 -76 7261220;4645097128501628377939 -77 7261217;2018167035314972460643 -76 7\
    261195;-124448251149364944331 -76 7261193;-3142471813059638786625 -76 7261191;156891495246\
    9110790745 -76 7261189;-5151462437241502201637 -77 7261188;-834812911069006668541 -75 7261\
    185;-2503598798011511803219 -76 7261184;-44189853164085 -51 7256363;11828054362141 -51 725\
    6361;-33251675097131 -51 7256300;-59878175859033 -50 7256299;-777677923230207 -51 7256297;\
    -49240290125581 -49 7256296;-112055386571729 -50 7256295;-80652674559347 -48 7256235;-6376\
    079883665 -46 7256233;-522805312460871 -50 7256231;17210255648847 -51 7256229;-28650658291\
    031 -50 7256140;82652963671753 -51 7256139;-277371854409735 -51 7256137;-310592585975043 -\
    51 7256136;-389484191970989 -51 7256135;-440520347791727 -51 7256133;-78202451615335 -50 7\
    256131;-36802496945203 -50 7256130;5960017765771 -51 7256105;22069573436565 -50 7256103;10\
    2445832279995 -51 7256101;2652767586529 -47 7256098;-226516637712111747891157 -77 7254187;\
    -21637696327623984244669 -76 7254185;17759489670219088683977 -77 7254181;-3190464375536159\
    3728003 -76 7254092;-31885730724611444992209 -76 7254091;-52085110671474945472437 -76 7254\
    089;24807437549864426604933 -77 7254088;-6576698219294231737349 -76 7254087;-1179231039608\
    762687501 -76 7254085;-1139388789179748977821 -75 7254083;-9068990040014752973 -69 7254082\
    \x3b-17074085148327053049413 -77 7075212;5245985941845829393817 -77 7075180;-1431207384282\
    076955085 -74 7075179;-1209134939779943422727 -75 7075116;-8327640857345963518339 -77 7075\
    115;-3281601826626175813301 -77 7075052;-432721485515615591819 -77 7075051;10387170497683 \
    -51 7075049;-2092674074802448665953 -74 7075020;-12606512970861047623381 -77 7075019;-3417\
    882495889 -51 7075017;-75706707947 -47 7075015;4694274013259 -48 7075014;38058005736561817\
    06719 -76 7074988;14152203528190083423309 -76 7074987;-350542396393985756409 -75 7074985;2\
    42296396563226320791 -73 7074983;922742345364385603709 -77 7074982;1412365511392480000639 \
    -76 7074981;20415665795860666054815 -77 7074956;9819321342988569771779 -76 7074955;-388115\
    592714765177215 -76 7074953;87865212627632489539 -75 7074951;-5843502961652417179405 -75 7\
    074950;6467147898498305105847 -76 7074949;505221173534095684305 -76 7074948;-1219492083052\
    255284473 -76 7074924;-3325457455881104187621 -77 7074923;-2811050923069918539035 -77 7074\
    921;-20350118177634826629 -74 7074919;8397591047547511147543 -77 7074918;29778860071042427\
    69549 -77 7074917;4235839562718352551505 -77 7074916;-4186600381740040194473 -76 7074915;1\
    2068845968655642765555 -77 7074892;5307902403971508410919 -76 7074891;7969869516081137772\
    5 -73 7074889;2296429234240260981395 -76 7074887;4889660326266823233997 -77 7074886;110719\
    41028570432040335 -77 7074885;6595429091040343468389 -77 7074884;-1550270760467198512395 -\
    77 7074883;-731676205233023862265 -76 7074882;-1640951407464143963177 -75 7074828;-6269708\
    66557127930811 -74 7074827;-155833255379 -48 7074825;-9123446709001 -51 7074823;-117011215\
    85 -48 7074822;-8083300820685516639607 -77 7074821;51634990695818787247 -74 7074820;-11502\
    88450809796347345 -76 7074819;2742663408155212190793 -77 7074818;-11629623943575 -51 70748\
    16;-22695905929208806018605 -77 7074092;6035844741374549939969 -76 7074089;-64044469299251\
    09668305 -76 7074028;-6285265682882231023165 -76 7074027;-4551843809135063794767 -76 70740\
    25;1656518376305392644921 -76 7074023;-8112261411246311955499 -76 7073993;-872919131513175\
    099057 -75 7073991;-2247970966242509870529 -77 7073961;1525371454752891971099 -72 7073959;\
    408300253232243224521 -72 7073958;-907954112737762298437 -77 7073957;-10166687037050577999\
    599 -76 7073900;1764780817476315279083 -76 7073899;7233590572077536012785 -76 7073897;1200\
    242725647048703891 -76 7073895;-4528237321380698486213 -74 7073894;5467341330395111427989 \
    -76 7073893;-631172433775441235843 -76 7073892;30797612642776619997859 -77 7073891;-290166\
    1339715147348469 -77 7073865;13479656916129921874835 -77 7073863;3156477312612567280953 -7\
    7 7073862;2658509177512531708489 -74 7073861;654811799575093569695 -76 7073859;78295373539\
    4007696707 -73 7073858;-8714567623175 -50 7071116;43893121746109 -51 7071084;-758251997578\
    93 -51 7071020;-12832467813273 -51 7071019;-103306168823401 -51 7070956;20822431822315 -5\
    0 7070953;-38034313539201 -49 7070924;6477682206251 -50 7070923;11433063331829 -51 7070921\
    \x3b17125408272029 -49 7070919;6000748158357 -49 7070918;-7041759758643 -50 7070892;448103\
    4735765 -49 7070891;-17512019811665 -51 7070889;-36438482405281 -50 7070887;1118958516792\
    3 -51 7070886;25547139430707 -51 7070885;-11569451510981 -50 7070860;34534858203761 -51 70\
    70859;27464262597561 -50 7070855;71958477571 -45 7070854;-39892502893 -47 7070853;-4445992\
    9161593 -50 7070828;-13989984036539 -51 7070827;-7125562358311 -49 7070825;10114001634275\
    9 -51 7070823;-16020939105883 -51 7070822;-14270316331383 -50 7070821;-69849580819197 -51 \
    7070820;2212803573053 -48 7070819;-39920766515233 -50 7070732;1746795694577 -49 7070731;-2\
    2131219898141 -50 7070729;16392308574809 -50 7070727;-16092671259011 -51 7070726;-17075179\
    578383 -51 7070725;14040698555367 -51 7070724;-77490569915189 -51 7070723;-794349602881 -5\
    0 7070720;-101922756576403 -51 7058828;-182467097408741 -51 7058796;-29821827195637 -51 70\
    58732;-53831621251225 -50 7058731;-14610665967305 -49 7058729;-14768780566635 -50 7058668;\
    6397953213469 -47 7058665;-49514901892223 -50 7058636;-5222824585651 -49 7058635;174421545\
    27839 -49 7058633;-60863661702777 -50 7058631;-225736931135 -46 7058630;29339331267983 -5\
    1 7058604;-61210475116293 -51 7058603;-2995599016967 -49 7058601;40559335964319 -50 705859\
    9;98744779248109 -51 7058598;-119332397075 -48 7058597;9318609573949 -51 7058540;-23292644\
    299339 -51 7058539;-93242434414191 -51 7058537;-15231869763925 -50 7058535;-3088723809935\
    3 -49 7058534;11934687063693 -47 7058533;34282422006583 -51 7058531;-104999257365631 -51 7\
    058508;-1894414554753 -46 7058505;1319331954487 -47 7058502;4645036473917 -51 7058501;1250\
    212880173 -50 7058499;-33370916838555 -49 7058444;6354327704691 -51 7058443;7399614323731\
    5 -51 7058441;-3152283598611 -48 7058439;-143290540284365 -51 7058438;45599647733953 -49 7\
    058437;15240839683359 -49 7058435;-2348989096623 -48 7058434;-745793408813 -45 7058432;-99\
    0450607033422072387 -77 7009676;-42602751264075246050931 -77 7009644;39153511890180876297 \
    -74 7009643;-7450038217363075533107 -77 7009580;-368651653485796301993 -74 7009579;-168670\
    9079043233821699 -76 7009516;-3665451172266877956859 -77 7009515;3648270336635048266487 -7\
    5 7009452;920535682133558053625 -72 7009451;1311422187866046745325 -76 7009449;80412547345\
    44726915073 -76 7009447;10336707857985311865415 -77 7009445;-29061826985212254402477 -77 7\
    009420;-34769846211069023169595 -77 7009419;-7802208060707531201477 -77 7009417;-314598558\
    0276735860415 -74 7009415;-5932073269788825951905 -75 7009413;-5438573554767261485741 -77 \
    7009412;4045857472671991283923 -76 7009388;3368877377764327359049 -77 7009387;208666607699\
    7374553901 -77 7009385;2025480605287210302549 -76 7009383;168742601567966865603 -72 700938\
    1;-14526948496332366550593 -77 7009380;3680314567566408829543 -77 7009379;1177724741929594\
    5306379 -77 7009356;1467452935869875319655 -76 7009355;-662191765732086142393 -77 7009353;\
    -2885347018339780881555 -77 7009351;-507459231216324525205 -76 7009349;-146248689407975865\
    02201 -77 7009348;-1439816996678636575657 -74 7009347;327279716604654467707 -77 7009346;-2\
    956731108078502513415 -75 7009292;4856996984227530735415 -77 7009291;143540667622041447616\
    93 -77 7009285;-12357535410325256272779 -77 7009284;-3250942722774695556445 -75 7009283;49\
    1265385080501335969 -75 7009282;-121185839434596729601965 -77 7008556;8744453276943508471\
    5 -74 7008553;-61443958614813495140615 -76 7008492;-6000009491735611761147 -74 7008491;422\
    3977593548215628939 -75 7008489;226036755641334870959 -74 7008487;22089778362765015255119 \
    -77 7008425;41219466303045522048485 -77 7008423;-4802401244644454254821 -77 7008421;-44287\
    583284464409610987 -77 7008364;10771277972251266390333 -77 7008363;-1200586840145864337601\
    7 -76 7008361;-3470111537264084445181 -74 7008359;30809023167969881779429 -77 7008357;-707\
    22579435379656053 -72 7008356;9846806537560331666353 -77 7008355;-10527711859813247148845 \
    -77 7008329;-718545073519901212277 -74 7008327;49204910006973146328101 -77 7008325;-341175\
    3000732032752459 -75 7008323;7995455252328102000707 -76 7008322;8468151495411 -48 7007532;\
    21975959339417 -50 7007468;-2724996399787 -51 7007467;31166980421243 -49 7007465;330325486\
    50465 -49 7007463;-3955148068531 -50 7007401;154795259021147 -51 7007399;5242591236971 -5\
    0 7007397;16632554080313 -49 7007339;76399915517719 -51 7007337;-26035591941361 -50 700733\
    5;-19267746512955 -50 7007333;-11215731373303 -49 7007332;68092414654515 -51 7007244;18562\
    8574918485 -51 7007243;33050847279165 -50 7007241;64761545293003 -51 7007239;-502943741977\
    1 -50 7007237;-19448480695663 -50 7007236;-359196186501 -48 7007235;-27916877492975 -51 70\
    07233;-23449242368353 -51 7007232;-173126493451909 -51 6992268;-194068749451235 -51 699223\
    6;-35919408469769 -50 6992235;-49032585607413 -51 6992172;-22117484752545 -49 6992171;2619\
    6431477309 -49 6992108;18607376251227 -50 6992107;-57568355422287 -51 6992105;-20121002353\
    179 -50 6992103;-166013571736455 -50 6992044;29358324898433 -50 6992043;27891712489483 -5\
    1 6992041;-25267843865175 -51 6992039;-23515881873681 -51 6991980;-90902847112611 -50 6991\
    979;-5695341814825 -48 6991977;-35098435244447 -50 6991975;-65003053309989 -51 6991973;881\
    05887064361 -51 6991971;-128645022996509 -50 6991948;-411732619007345 -51 6991947;94171552\
    047289 -50 6991945;-173068333638271 -51 6991943;-1666791641497 -45 6991941;-29721199319052\
    3 -51 6991939;50805863878743 -51 6991938;36351689386923 -50 6991212;3612749134881 -51 6991\
    211;321495484944089 -51 6991148;-68259007418501 -51 6991147;37186247502855 -50 6991145;-20\
    11829908681 -49 6991084;-19466121049007 -50 6991083;171924014523807 -51 6991081;1119295202\
    5719 -46 6991079;-213489537781209 -51 6991020;-138285810897717 -49 6991019;-35410647396748\
    5 -51 6991017;-32877082772575 -51 6991015;61432940011743 -50 6991013;84651092043773 -50 69\
    90955;92244827550741 -49 6990953;-5668482749687 -50 6990951;377175944988507 -51 6990949;73\
    180465425125 -51 6990892;-172871903743075 -51 6990891;337431436982019 -51 6990889;-1173177\
    08228751 -50 6990887;-1815475032163 -51 6990885;-187654885639557 -51 6990883;-310784487364\
    5 -50 6990881;131954328041749 -51 6990860;-51978243858423 -51 6990859;33460316654621 -51 6\
    990857;-86828101365175 -50 6990855;-13613395637419 -51 6990853;-16462816232333 -49 6990851\
    \x3b7409992542567 -50 6990849;49436072224833 -49 6990848;-949949092247278321303 -74 681303\
    6;-1499212234619549642931 -75 6813035;2241750830547638087923 -77 6812908;15940314527905902\
    3301 -75 6812907;-4498022868106449993757 -77 6812875;5129389919966531350291 -76 6812811;15\
    02620684273942934281 -77 6812807;-1945483133934964488321 -75 6812806;-51341097601268951905\
    3 -76 6812805;3870267365422611735783 -77 6812804;-5888378399118201419085 -77 6812748;-9938\
    59196948640910515 -74 6812747;1504827272896929569885 -76 6812744;-413856292511297600563 -7\
    6 6812743;6587795821126092941715 -77 6812742;3988216550773770367157 -77 6812740;-956870648\
    8938012579 -73 6812739;-46330762820655513251 -75 6812738;-796457042561963131171 -75 681268\
    3;-161769690050715743687 -77 6812676;562082860323258832627 -77 6812674;5914744824957491795\
    141 -76 6811884;7801766902748291840915 -76 6811883;-3789974327150565041277 -77 6811880;186\
    8891683427219597331 -76 6811879;304990963389018626737 -74 6811847;15335114029038179303479 \
    -76 6811783;-2300629271449874938519 -77 6811782;8344761275583442196189 -77 6811781;-440550\
    598009829856181 -74 6811780;-5002603168117644088977 -76 6811720;-12309177618130083686575 -\
    77 6811719"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 1122).take 269) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.rows.drop 98).take
        269 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 98 269 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5351).take 331) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows).drop
        231).take 331 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 231 331
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 600
    (certificateNumeral% "324843800379999969345112746262506277029207561919889151010902797528504\
    1946578089881770371424484710216419894736818580781280305811784612332568274337679186956865\
    0382915920186035427350240847966748084573064846580912643574657232460202874505493968443520\
    85677143051498754064226933426397187742717269")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 1122).take 269)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5351).take 331)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-437495325138473069 -77 6811718;82883\
    19460767089612853 -77 6811716;3131242898329887680647 -77 6811715;1250667803574210089341 -7\
    5 6811714;104694502665269009791 -74 6741260;1991661489034813850889 -77 6741256;-1400836706\
    20692573195 -77 6741228;884518920766385286145 -77 6741224;-343874387273539118967 -75 67411\
    28;-3023799513286899478423 -76 6741127;-2119594727246752043559 -76 6741125;568539701815438\
    153515 -77 6741124;1883658828547492849025 -77 6741064;-1935851121798291990423 -77 6741060;\
    4487561429406296368449 -77 6741004;-1885849167952105197 -70 6741003;456283753919673844832\
    3 -77 6741000;1686548984844301804343 -77 6740999;-235566653467366225389 -77 6740996;432593\
    361533290150771 -74 6740994;1662616861676652444191 -76 6740993;106827427342966305071 -76 6\
    740992;268616453838963737739262463725 -101 6737132;-481461696184998254433688506491 -102 67\
    37131;123218858870786639361526252891 -102 6737128;-924010969601459737762939412701 -103 673\
    7127;179446323488117191967793301845 -103 6737031;69263716665238465048830818715 -102 673702\
    9;243103288772238797624028212091 -103 6737028;1049806651060647416920125359341 -103 6736907\
    \x3b292187814511857769174890703845 -102 6736903;689534156108736991288018746331 -102 673690\
    0;64910984965014743403560399893 -101 6736897;-31225298669955282022037301533 -103 6736896;-\
    1792447668813504903623 -75 4061451;20657489251828964564809 -77 4061449;2328726020922767956\
    605 -75 4061448;177916049485028849585 -70 4061384;-6039797800850322032381 -77 4061291;1153\
    503736638296341865 -75 4061289;-3051310932058321365797 -75 4061288;-575415525577726970146\
    7 -76 4061286;375320323321420466635 -76 4061284;-3523192867856556278363 -77 4061283;268065\
    3377886160970557 -76 4061259;-2196239265716042230761 -75 4061256;1131358760898495007025 -7\
    7 4061254;-10406290968497730712745 -77 4061251;-1196248857909815896247 -76 4061250;2801645\
    58185912498409 -74 4061224;2061403976157167536827 -76 4061219;24300318521681486087 -73 406\
    1218;-887133778774592002205035294641 -101 4059243;1354621731770081817550421766729 -103 405\
    9241;1677646720731278837740771092333 -103 4059240;124907612842493614319789435005 -101 4059\
    236;-1402946311121278108423317125983 -103 4059235;504224871378906668894611146643 -102 4059\
    211;728198733476881486343714075933 -102 4059208;-8212201723074546873864794057 -102 4059206\
    \x3b-242317135638544808331556417923 -101 4059203;-254470293549755255187058973705 -103 4059\
    202;1679327287992028164223 -76 3995915;-23128092694230739395647 -77 3995913;42947924921505\
    82753827 -77 3995912;-1335793837871177783511 -77 3995755;-9515431876425920400769 -77 39957\
    53;9484341572688787665549 -76 3995752;732477552020718998033 -75 3995748;-10419216745402693\
    51311 -75 3995747;190405158451178927061 -76 3995691;-315017912896515547709 -77 3995688;558\
    0401722175319195317 -77 3995683;1154274251670174421991 -75 3995682;-1139702770757475201697\
    7 -77 3995681;2551279211180495601309 -74 3991819;8832418363851326574847 -77 3991817;129497\
    4962880265213745 -76 3991816;-21582114066690269963811 -77 3991659;54673337921414163481781 \
    -77 3991657;-4255146991797876315901 -77 3991656;2991546373700362057473 -76 3991652;-176618\
    7653238776911081 -77 3991651;121342225639046155543 -73 3991595;5974468000393645149141 -77 \
    3991592;-2185007987872659095171 -76 3991587;-545351537726268485631 -74 3991585;19025307405\
    89928209839 -76 3143947;-526247426768253149440430571381 -102 3143945;532807858582346407823\
    3637979685 -104 3143944;128410403446151191663 -73 3143883;1054351477964996154171337068943 \
    -102 3143880;4959854044883963976234882699439 -104 3143879;3410275963107605496821 -75 31438\
    78;115969602803612851929 -75 3143851;-73432168270632464413196849963 -99 3143848;-110408650\
    444148286196801247577 -100 3143846;1621723845218313911993384719717 -104 3143845;-254484091\
    182802508749 -76 3143787;-2069737483798869925761648043195 -103 3143785;-252301134234917330\
    414648909953 -102 3143784;-994236140977481282524914147097 -102 3143782;-206946317126429756\
    019443115451 -102 3143781;-102749894278541037904582729567 -102 3143780;1287372325570666717\
    748577199643 -103 3143779;-1720908913159223631825 -77 3143723;-39395128684451669607395219\
    5 -93 3143720;113846500926110701260392931473 -101 3143719;-110116658256268265853 -77 31437\
    18;28257320321387023483822341799 -100 3143717;180983834695425066646330808391 -103 3143715;\
    256736099119242042248278253515 -104 3143714;1111204407111168923871 -77 3143713;-3731508979\
    3293461586375 -77 3139851;-50098212872798514697555 -77 3139849;-2527643967617402891061 -7\
    7 3139848;185533311979059 -51 3139819;-77482953443795447863951 -77 3139816;-1548678494965\
    5 -51 3139815;9623679982678239333601 -76 3139787;-6666004400559118785645 -76 3139784;16477\
    894677995575190357 -75 3139783;7633361786308878576733 -77 3139782;-4748656882121968839907 \
    -77 3139755;-5663436554074732213603 -76 3139752;-8140180228649547580401 -76 3139751;130492\
    96290046092839261 -77 3139750;-4307654018251169757071 -75 3139749;-1622634674329829609679\
    1 -77 3139691;-2938514553009516664359 -74 3139689;553814917724916042159 -72 3139688;458684\
    01790421799902965 -77 3139687;34615561710766572255315 -76 3139686;-952013070332256205455 -\
    75 3139685;-498487945824671037027 -72 3139684;-15915661608061767544163 -77 3139683;2892992\
    027358151155209 -75 3139627;-1250180987196406493989 -74 3139624;7941800895528914773459 -7\
    7 3139623;785371166070075749279 -74 3139622;-13340586464116690017315 -77 3139621;304291734\
    86039654027 -69 3139619;455358398709973404839 -77 3139617;-22968087183745 -51 3137803;-102\
    15028499649 -49 3137801;850677567419447 -52 3137800;-3442196421509 -51 3137739;42332002894\
    083 -48 3137736;1221793832532157 -50 3137735;71728269240569 -49 3137734;-11594504424467 -5\
    1 3137707;-464207331793241 -51 3137704;-1796090868358997 -51 3137702;988108904146093 -52 3\
    137701;-6936676263149 -50 3137643;-10626634952195 -51 3137641;185466505538621 -51 3137640;\
    396435362510871 -50 3137638;-428870928092371 -51 3137637;47226690091395 -51 3137636;709135\
    51900581 -48 3137635;-168593002153215 -51 3127467;545491489574161 -51 3127465;-26520463651\
    1103 -51 3127461;-99496358973275 -51 3127403;-42979453592399 -49 3127401;-53827778905499 -\
    49 3127400;-234767911914609 -49 3127397;-466409231030477 -51 3127395;-66719296096527 -51 3\
    127339;-445955670676861 -51 3127337;-327769304884879 -51 3127336;-14366762975303 -49 31273\
    35;-37439623679267 -49 3127334;-524289992906933 -51 3127333;-354870176751395 -51 3127331;-\
    139488104692425 -51 3127330;-37433325728573 -48 3127329;5755537911988676785489 -75 3012875\
    \x3b630309134398258404831679321079 -101 3012873;-2259499903768729769176719048611 -103 3012\
    872;294672491610301874439 -77 3012811;-2343435174477992975809477842933 -102 3012808;699735\
    9965434949012109 -76 3012806;4148804525264517617569 -76 3012779;-4986542215557183302563939\
    14925 -103 3012776;-215273169002035149085274019491 -102 3012774;-1986767542162524886626938\
    30811 -101 3012773;14404049868631235405739 -77 3012715;998227286380796984405541314705 -10\
    2 3012713;-156660869621735320423144975993 -102 3012712;689191285194315724973408274317 -10\
    2 3012710;47043029173858732503039569021 -97 3012709;-131749640253435573631141750559 -101 3\
    012708;-410974915852828782806663232809 -102 3012707;-1227636548158082910945 -77 3012683;57\
    541146079648015479784626559 -98 3012680;-479235881464198915889438015845 -100 3012678;20684\
    1887052659918304738719497 -103 3012677;206032935008566094831682829363 -103 3012675;-874571\
    917844816751743 -76 3012674;5749897379774891610221 -77 3012651;-86984072116302462806457104\
    051 -101 3012648;8745373075880461058041 -77 3012646;-129719396701215193371779703937 -102 3\
    012645;20071907657415825356076759023 -100 3012643;223206195254178830066454364033 -102 3012\
    642;3917185934426106433029 -77 3012641;103938754145809 -51 3011947;11912296728957 -50 3011\
    851;64610264781841 -51 3011849;-43733033967009 -51 3011787;55751660578005 -51 3011784;3206\
    94772155 -43 3011782;821949384027 -51 3011755;701813033235 -51 3011752;2436200492093 -48 3\
    011750;105825391230269 -52 3011749;-19053523586139 -50 3011691;26385961778163 -51 3011689;\
    23083579798339 -49 3011686;580778307023 -46 3011685;131319050560847 -52 3011684;-787466829\
    94945 -51 3011659;90730186791491 -51 3011656;42601744206749 -50 3011654;12483895008933 -5\
    0 3011653;41806534466243 -51 3011651;164677340787431 -52 3011650;-7787272070711 -51 301159\
    5;12556648605773 -49 3011592;10928782936081 -49 3011590;4317482095551 -49 3011589;39284928\
    976951 -51 3011587;21161838418603 -50 3011586;70426509391035 -52 3011584;-3311615117628660\
    38651402810247 -103 3010827;-594102591608791084744030016753 -103 3010825;61882838162298213\
    5593122514491 -102 3010824;8487776526413068774847 -76 3010763;2091748461103037035601258602\
    55 -98 3010760;-4798017505082654855935 -76 3010758;-336479502176110383910246834537 -102 30\
    10731;-250823754653578731249215802473 -101 3010728;8682484009587626500148247950889 -103 30\
    10726;20019196874831746049175 -77 3010725;3658776478219966418582969259553 -103 3010667;-48\
    9367928869865739429171323933 -103 3010665;-1613694607614533629894735632589 -103 3010664;-1\
    53759881427113132164168127733 -103 3010662;388100826059989967729118981377 -99 3010661;7232\
    37324035797011292558388165 -102 3010660;1249503351911652339861897471095 -102 3010659;-3794\
    04007393226917804861755465 -101 3010635;-934458798467043392032963658005 -102 3010632;-7346\
    72813501378608666039956759 -100 3010630;-568536533850847689788508870261 -101 3010629;-2824\
    307330030553023063959874359 -103 3010627;686456789192633848303381275495 -103 3010626;-5883\
    261024284070157325 -76 3008875;-21551680807700076937007 -77 3008779;-612821438846661844029\
    95 -77 3008777;-12870468359961714099249 -77 3008776;2853953037066963574343 -75 3008715;-10\
    998265680238197676803 -77 3008712;-2062390301051076967881 -75 3008710;20071901013507945264\
    551 -77 3008683;-50502726010262018621921 -77 3008680;26320930113098396512175 -77 3008678;6\
    22091260509444867077 -74 3008677;-13217573672180710190849 -76 3008619;-7313241140149649801\
    9329 -77 3008617;-2173353971096514155557 -77 3008616;-2388740999133304845643 -75 3008614;6\
    6111155162631942073461 -77 3008613;-17536535447627756818955 -76 3008612;984276842258958456\
    3471 -76 3008611;-9118830236138818453195 -77 3008555;-485115603833274943409 -71 3008552;-2\
    510388680581313174891 -74 3008550;28984056840884461446805 -77 3008549;-2992726939579436090\
    571 -76 3008547;12200564607804274774565 -77 3008545;35075219839735 -48 3006731;98755049947\
    195 -51 3006729;31934828253257 -51 3006728;236588097910015 -51 3006667;-11176261253423 -4\
    8 3006664;-16632439166345 -51 3006662;440577911880919 -50 3006635;90256604788847 -49 30066\
    32;-267865156192597 -50 3006630;192280124569987 -51 3006571;149145567368147 -50 3006569;-7\
    8677384061595 -51 3006568;-461118978186149 -51 3006566;-128518125465243 -50 3006565;-29038\
    388953869 -49 3006564;79271515210429 -50 3006563;383323934438615 -51 2996523;-228194500021\
    277 -51 2996521;27171764332313 -50 2996491;88285382852101 -49 2996489;297690690351943 -51 \
    2996488;190714592647831 -51 2996427;45857260448697 -50 2996425;-30729284928089 -47 2996424\
    \x3b298279378566389 -51 2996422;168769559864121 -51 2996395;826461975015203 -51 2996393;-1\
    8215818804763 -51 2996392;-319557740667815 -51 2996390;-27121367666693 -49 2996389;-404079\
    56010801 -49 2996331;380427956038461 -51 2996329;7214792230441 -51 2996328;32940028716357\
    3 -51 2996326;10326627668683 -51 2996325;51422524157311 -49 2996323;21171599905673 -51 299\
    6297;24404619255005 -50 2996296;85419652588875 -50 2996294;1057169063722633 -51 2996293;50\
    991827358377 -50 2996291;53566913724195 -49 2996267;85117581250677 -49 2996265;10396640118\
    9347 -50 2996264;79326390839301 -51 2996262;-184644325030833 -51 2996261;-144148213407999 \
    -50 2996259;-3019586674343 -51 2996258;40517264568295 -49 2996257;-183213458803135 -51 299\
    5563;27646469953761 -51 2995371;-2260149105333 -45 2995369;11850936526045 -51 2995365;1384\
    1439176147 -48 2995307;-30205491656701 -50 2995305;144774156532277 -50 2995301;-3944424191\
    0597 -51 2995275;53042480705969 -49 2995273;-58603400838595 -51 2995272;14374524695465 -5\
    0 2995270;2738039343531 -48 2995269;60456587852877 -51 2995267;52492847968547 -50 2995266;\
    65931794793449 -51 2995211;-33656618848737 -51 2995205;-9182356518365 -48 2995203;-1225165\
    46373881 -51 2995202;3693187208813 -50 2995200;-13848639019703 -49 2992491;17790095770059 \
    -49 2992299;1256958660431249 -51 2992297;-13028034605277 -48 2992293;130601329061471 -51 2\
    992235;92556048667093 -50 2992233;351902295985253 -51 2992232;105062017359447 -49 2992229;\
    115490666788663 -51 2992227;-356439331196507 -51 2992171;448120551509145 -49 2992169;87844\
    7252903405 -51 2992168;311167474620205 -50 2992166;526676164630043 -50 2992165;76463938791\
    841 -48 2992163;29227337878763 -46 2992161;-665540747291644988881 -77 2947339;987766243810\
    679399751090187203 -103 2947337;5864338017681699018989941227953 -104 2947336;2528821671532\
    97804747 -73 2947243;331271727724209280476893508409 -101 2947240;2806179916805301502089211\
    655861 -104 2947237;2137498441108751155409 -77 2947179;58607137179674056642193883353 -102 \
    2947177;1416481775236147416704888724519 -103 2947176;1155910522020972417952929277961 -103 \
    2947173;889153984286510671158761173539 -103 2947172;4746042129221175115549840300403 -104 2\
    947171;-530193047688798914805 -76 2947115;299469363194773284672894097375 -101 2947112;2003\
    889842464708610418491262511 -103 2947109;947875761306664370620997181037 -103 2947107;16796\
    84675247461807662010364775 -103 2947106;-296593013659719187081 -75 2947105;-36206426010067\
    26326717 -76 2943243;-14618840913795311893667 -77 2943241;-3623758854481202649995 -76 2943\
    240;-18079663878025223920987 -76 2943147;-19024790891924933342741 -77 2943144;232416098319\
    4432595749 -76 2943083;-4054566370142167092007 -77 2943081;-15190356285821413443221 -76 29\
    43080;-531018499814844037237 -72 2943077;-82479150178548741447 -74 2943076;-14733130904037\
    00868875 -77 2943075;12252215791338369172581 -77 2943019;-6656819400556194481915 -77 29430\
    16;5407246760646807242653 -76 2943013;-106545830827584243779 -75 2943011;-9936452974549886\
    76365 -74 2943009;-168131848127549783527 -77 2619659;-5259306849139584735083 -76 2619656;-\
    3190867134149712239895 -77 2619595;-17462919539112403468823 -77 2619592;-34103817778059460\
    71287 -77 2619591;-826440002254509100593 -74 2619590;3574819091311360657631 -77 2619531;19\
    032513303702084536169 -77 2619528;2625382926524057047399 -76 2619526;739424213867218100598\
    9 -77 2619525;722380216835333225087 -76 2619524;1749115950904970043973 -77 2619499;1214485\
    773958636190321 -76 2619496;2437115196782282691295 -76 2619494;7640996700461373825971 -77 \
    2619492;-9540837646418582524649 -77 2619491;482691643058773151127 -76 2619435;-57597627744\
    2845839947 -75 2619432;-481383003173350248781 -77 2619431;146230532633072223017 -75 261943\
    0;717879847075904123611 -76 2619428;154601867570814280523 -77 2619427;-2364284204384679734\
    19 -76 2619426;-337338193836323344469 -76 2619425;1411375972771805109163 -77 2615563;67311\
    33194285221459915 -77 2615560;94613406853782456537 -75 2615528;5143474537527706267945 -76 \
    2615499;6118576305650562789227 -77 2615496;2713079891769997683363 -76 2615495;922941220805\
    1185545463 -77 2615494;263970591601743275863 -72 2615435;6431621429424904260005 -76 261543\
    2;-1243403985754116165847 -74 2615431;20470068837738159830155 -77 2615430;8572417159365076\
    533525 -77 2615429;-907954112737762298437 -77 2615428;4536787536391167607867 -77 2615403;-\
    25389900106715918491 -77 2615400;-1085986977548040709023 -75 2615399;13959364947689051879\
    3 -73 2615398;18284357791235551095089 -77 2615396;15548226196632933539701 -77 2615395;3557\
    137210805044804685 -76 2615339;791023099536049246149 -76 2615336;1742278726078156447841 -7\
    7 2615335;117898952625017997517 -74 2615334;6497935841136948994881 -77 2615332;-1132884282\
    9911328201691 -77 2615331;8589801018631622161067 -77 2615329;-716668014581229364233 -75 24\
    87659;237840439039712014591 -77 2487563;-17381274708982356768405 -76 2487499;-361467650897\
    0272444471 -77 2487496;-1924771901676832230397 -76 2487494;-29654536817623441858201 -77 24\
    87435;-5739929734779801395099 -77 2487432;-5371847757585820953577 -77 2487430;-29948520430\
    547050507305 -77 2487429;10336707857985311865415 -77 2487428;-7319307299134995786171 -77 2\
    487403;894699652681763073749 -75 2487398;182433983481496089171 -76 2487396;-16340228275515\
    22426291 -76 2487371;3785917994401079497377 -77 2487368;3729863292683045820027 -77 2487366\
    \x3b-6909330334753299221989 -76 2487364;-4611729178557443472861 -76 2487363;14723225127508\
    23778709 -77 2487362;547519332467069121027 -77 2487307;-409998919728864570887 -75 2487304;\
    -2009663985981012188273 -76 2487302;-8483596466359033177195 -76 2487300;266881621643072554\
    535 -77 2487299;-1243519920813282695507 -75 2487298;3005402375413252098729 -76 2487296;469\
    9983398299444936815 -75 2479467;3913065689764541837303 -75 2479371;624325091016891 -52 247\
    9368;10823528862995222470229 -75 2479307;3518922109336624262713 -77 2479304;55213985677452\
    24379465 -75 2479302;69707274787267731750215 -77 2479243;3984183536527452361669 -77 247924\
    0;24444186381693959770687 -77 2479238;47090591723925005381293 -77 2479237;-480240124464445\
    4254821 -77 2479236;4614010576136075997795 -76 2479179;15569698837590292152975 -76 2479176\
    \x3b17045345914544861706921 -76 2479174;23887049672695272851357 -77 2479172;17447482457864\
    03750727 -74 2479170;34489347186918309683327 -77 2479115;-3209375326889690595867 -77 24791\
    12;20280635437028633069983 -76 2479110;-5399539887375440407801 -77 2479108;170664501207578\
    21009579 -76 2479106;29898692162583392523275 -77 2479104;3862685882755204305231034538263 -\
    104 1046727;3576806307813010247394879047205 -104 1046726;10641384248763317806106689617 -10\
    0 1046694;1506538630204241416984993355109 -104 1046693;-2336089194642063031609518681257 -1\
    03 1046567;110152286459379813938784411519 -102 1046566;-272010429923583398623484455711 -10\
    2 1046565;313080824955514363200004412125 -104 1046562;1375713397843159867853548316187 -10\
    3 1046561;-4841073985720867286929 -77 1030313;-14380537386318213243583 -77 1030309;1878464\
    3107686324471679 -76 1030185;39154128760880885736065 -77 1030183"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 1391).take 461) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.rows).drop
        367).take 461 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 367 461 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5682).take 180) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows.drop 50).take
        180 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 50 180
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 641
    (certificateNumeral% "285735625389634745242123626934865721690797819110660705114159716829250\
    1405607116142230844755055943151785431820045190718009547312652625553603956888368762991865\
    4675769298872733077509744697214760550887626664021278702859833728914984905062849031339769\
    413962092160082932651608127051951148855202334389659762688")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 1391).take 461)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5682).take 180)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice014



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "15826353763863771213003 -77 1030182;6\
    543071259110169654801 -77 1030181;-2313123638251905527005 -76 1030178;-1272617236253642776\
    5893 -77 1030177;-1698707340471958324323866144775 -102 522439;-113730294224886220591696800\
    9635 -103 522438;-1934632177473465834511633306299 -103 522374;2831211652362842954737161807\
    45 -103 522373;-229154812137161961277978697883 -101 522372;85034139221706304734117689175 -\
    99 522279;551951651177325299397634199943 -102 522278;1599174749832660745967428538739 -103 \
    522276;-292025430519269839468862551873 -101 522274;-183190070991237781906214681897 -102 52\
    2273;988108904146093 -52 514312;-935618220657387160917 -76 514248;309951189529899269667 -7\
    4 514247;27021962166851472931477 -76 514246;-54789761215292730765025 -77 514184;2164011999\
    9701218393751 -75 514182;19725747765286106144435 -74 514181;20019196874831746049175 -77 51\
    4180;-17803441791907232819283 -77 514088;9160504221649705963517 -77 514087;628688551674363\
    116815 -73 514086;23222453120187108229785 -76 514084;-1425990043037336378175 -77 514082;43\
    034309420013133285585 -77 514081;-241923393301568269484264772669 -103 260295;4659781248920\
    440173290820403633 -104 260294;40937911839419073404805028195 -98 260198;297288331823979925\
    953240186059 -102 260196;2806179916805301502089211655861 -104 260195;-84861161983969096657\
    601986343 -102 260135;515607769052136877535923919911 -103 260134;-119355537498614790351543\
    401669 -102 260131;308552934343002485378287874595 -103 260130;3212382634593775591094052247\
    923 -104 260129;11834490327391 -50 27025925568729088;34302258930055 -51 27025925568725504;\
    3220695089229 -50 27025925568725000;1978534068881508831693 -74 27025925568724992;384874428\
    7967 -48 27025925566631936;25654475966249 -50 27025925566628352;29251922771647 -51 2702592\
    5566627904;14115646501839 -50 27025925566627848;18794467336069050877251 -77 27025925566627\
    840;57869881225181 -51 27025925499523072;-39215185061893 -50 27025925499519488;-4285846459\
    7483 -50 27025925499519040;-17241794339237 -49 27025925499518984;-17546116691687478784071 \
    -77 27025925499518976;11365815230243 -51 27025925497425920;-20355459442777 -51 27025925497\
    422336;29456350532771 -51 27025925497421832;2551059393558864117111 -76 27025925497421824;-\
    7397359283817 -49 27025925367402496;-13164076700643 -50 27025925367398912;13437695749175 -\
    50 27025925367398464;16153793534383 -51 27025925367398408;-2488163167633683969427 -76 2702\
    5925367398400;22383987537793 -51 27025925365305344;63074318443611 -51 27025925365301760;23\
    310794838811 -50 27025925365301312;25280114907047 -50 27025925365301256;537782570222570842\
    0947 -77 27025925365301248;-21957266832849 -51 27025925363208192;-38566616991783 -51 27025\
    925363204608;-520902464501 -46 27025925363204160;5292568725387 -50 27025925363204104;-2548\
    239748051438840761 -77 27025925363204096;639122558607 -48 27025925361111040;1491317460356\
    3 -50 27025925361107456;22879667633111 -51 27025925361106952;-216449778843489339643 -76 27\
    025925361106944;5664719192643 -51 27025925359013888;-9814085883567 -51 27025925359010304;2\
    101730581225 -48 27025925359009856;-1539788828595 -47 27025925359009800;-86142457448001931\
    81767 -78 27025925359009792;-567332537467 -46 27025925231087616;-9657179163537 -50 2702592\
    5231084032;-3650738597395 -51 27025925231083584;-2822251592507 -49 27025925231083528;-4629\
    856348873273921767 -76 27025925231083520;13260517237565 -51 27025925228990464;-91336449172\
    17 -50 27025925228986880;15098664473731 -51 27025925228986376;448164501237311332929 -73 27\
    025925228986368;1104575859271 -46 27025925224796160;-19567236845455 -51 27025925224792576;\
    -11012408100613 -51 27025925224792128;-28167503477851 -51 27025925224792072;57383301687912\
    03063705 -78 27025925224792064;-16317581035477 -51 27025925098967040;-29411645069163 -51 2\
    7025925098963456;-12193391061095 -51 27025925098963008;1328981959 -45 27025925098962952;-1\
    1061415615350003876063 -77 27025925098962944;14103392206897 -51 27025925096869888;33395376\
    399699 -51 27025925096866304;-12990820106217 -50 27025925096865856;-4098826265527 -51 2702\
    5925096865800;6121139354153208255507 -77 27025925096865792;29920924306089 -51 270259250947\
    72736;-1370148712311 -50 27025925094769152;35355486944061 -51 27025925094768704;9464105865\
    509 -51 27025925094768648;1066440557008589899773 -75 27025925094768640;-24947355050587 -5\
    1 27025925092675584;-10503800863553 -50 27025925092672000;5382884608371 -51 27025925092671\
    552;28636280139311 -51 27025925092671496;-15160796678475340699793 -78 27025925092671488;13\
    569538547687 -51 27025925090578432;14843163994799 -50 27025925090574848;-17957297748587 -5\
    1 27025925090574400;-2088189334769 -47 27025925090574344;871857341569227110437 -75 2702592\
    5090574336;9585147651587 -50 27025925029761024;-27120857172017 -50 27025925029757440;23222\
    135188443 -51 27025925029756992;2802497066307 -51 27025925029756936;74791401546318449265 -\
    72 27025925029756928;2520672497989 -51 27025925027663872;9604858167921 -50 270259250276602\
    88;3353377236033 -51 27025925027659784;-114932559149902701753 -77 27025925027659776;-14727\
    067274199 -51 27025925023469568;7344456038699 -49 27025925023465984;23193714145675 -51 270\
    25925023465536;7844849294249 -50 27025925023465480;-4607883690728630420433 -77 27025925023\
    465472;5012115452289 -51 27025924962652160;631743306891 -48 27025924962648576;-20725269529\
    43 -51 27025924962648128;1993812226393 -49 27025924962648072;1504028914449062421147 -77 27\
    025924962648064;-6074857014163 -50 27025924960555008;-15963595882921 -51 27025924960551424\
    \x3b5289364329849 -51 27025924960550920;-2683485610342848694383 -77 27025924960550912;-185\
    492536825 -47 27025924956360704;-9461795962837 -51 27025924956357120;-9185729141537 -51 27\
    025924956356672;4182843156275 -50 27025924956356616;4768281239126121481009 -78 27025924956\
    356608;10184848260673 -48 27025923421245440;8994614998247 -51 27025923421241856;6307410233\
    4727 -51 27025923421241352;11201132711067467228151 -76 27025923421241344;40029856246239 -5\
    0 27025923419148288;4593788908963 -51 27025923419144704;-13312541023533 -51 27025923419144\
    256;12642178115481 -51 27025923419144200;3878610868584679895577 -74 27025923419144192;3189\
    4489600093 -51 27025923352039424;-258084799245967 -51 27025923352035840;-187032579813129 -\
    51 27025923352035392;-16584165120217 -50 27025923352035336;-68756323223869737109563 -77 27\
    025923352035328;-16636619333481 -50 27025923349942272;-936477495769 -48 27025923349938688;\
    35917143343775 -49 27025923349938184;28359088485125810433021 -77 27025923349938176;-658489\
    19810805 -50 27025923219918848;-57472823286247 -50 27025923219915264;58088047108953 -51 27\
    025923219914816;15029840525389 -51 27025923219914760;-121106316758256145620849 -78 2702592\
    3219914752;-9214010048627 -51 27025923217821696;54999140838113 -51 27025923217818112;-5098\
    974681149 -48 27025923217817664;-1440791688407 -49 27025923217817608;139880881291779129713\
    7 -77 27025923217817600;-4242458328855 -51 27025923215724544;-2511132540427 -47 2702592321\
    5720960;-69068088407933 -51 27025923215720512;408455148531 -51 27025923215720456;266966167\
    53252434082929 -77 27025923215720448;-51421753101787 -51 27025923213627392;-6032982212974\
    1 -51 27025923213623808;20954336273867 -51 27025923213623304;-16902971870458069046429 -78 \
    27025923213623296;43618506978417 -51 27025923211530240;59502847056159 -51 2702592321152665\
    6;-37154921479809 -50 27025923211526208;-53553383257261 -51 27025923211526152;771542930277\
    783539103 -72 27025923211526144;-27844794725753 -50 27025923083603968;55728656766197 -51 2\
    7025923083600384;21865920857513 -51 27025923083599936;2465818982591 -51 27025923083599880;\
    -17885329756354073530335 -77 27025923083599872;3388411695135 -50 27025923081506816;3858892\
    4031497 -51 27025923081503232;13074663671865 -49 27025923081502728;5424678629598388176471 \
    -77 27025923081502720;25755978098743 -51 27025923077312512;15051643557063 -50 270259230773\
    08928;-880482473917 -51 27025923077308480;-34175634619179 -50 27025923077308424;-367942878\
    6316626328155 -78 27025923077308416;41224591604275 -51 27025922951483392;3851399986701 -5\
    0 27025922951479808;-4291187293893 -50 27025922951479360;11862419149571 -51 27025922951479\
    304;2017923237027060672855 -76 27025922951479296;-15379762114453 -49 27025922949386240;-42\
    748998802075 -51 27025922949382656;2776269724789 -49 27025922949382208;-41006750094553 -5\
    1 27025922949382152;-21847213929287720040795 -77 27025922949382144;65596326566833 -51 2702\
    5922947289088;61728249809971 -50 27025922947285504;-6641348722513 -50 27025922947285056;11\
    8266945614889 -51 27025922947285000;1474095439869752467131 -74 27025922947284992;211877539\
    48503 -51 27025922945191936;35302883266747 -51 27025922945188352;-64044323892241 -51 27025\
    922945187904;6245925663973 -48 27025922945187848;-1821208270724677783515 -74 2702592294518\
    7840;7746170467685 -51 27025922943094784;1001936945429 -47 27025922943091200;497450916315\
    5 -51 27025922943090752;-29792227258157 -51 27025922943090696;-6995630393374376257771 -77 \
    27025922943090688;19554649213895 -51 27025922882277376;-61896508435377 -51 270259228822737\
    92;-22833802811651 -50 27025922882273344;105790794201 -45 27025922882273288;-1108295733334\
    7445618345 -77 27025922882273280;-7474587756791 -50 27025922880180224;-4185271386887 -50 2\
    7025922880176640;27364061126451 -50 27025922880176136;6313000300729674035757 -77 270259228\
    80176128;31911728869195 -51 27025922875985920;-49591835992137 -51 27025922875982336;617513\
    8049515 -51 27025922875981888;-20311204832697 -50 27025922875981832;544948435715543177709 \
    -77 27025922875981824;-42981001585193 -51 27025921273761792;29960569052095 -50 27025921273\
    758208;-3417228993501 -50 27025921273757704;154061027362631289537 -74 27025921273757696;13\
    981548964413 -51 27025921271664640;6427330689335 -47 27025921271661056;51087576851961 -51 \
    27025921271660608;-2036759839595 -48 27025921271660552;36021807243468181544955 -77 2702592\
    1271660544;54297795206795 -50 27025920936148992;-34611819288695 -49 27025920936120320;2369\
    63611071327 -51 27025920936116736;-5715684937775 -48 27025920936116288;-16106819015005 -4\
    9 27025920936116232;-13496850807090881181861 -77 27025920936116224;13948499350523 -50 2702\
    5920934023168;86420221981425 -51 27025920934019584;-20502653811379 -49 27025920934019080;-\
    2534541336845220367119 -76 27025920934019072;5434242054193 -51 27025920925663232;137753998\
    1667 -51 27025920925630976;27712329013971 -51 27025920925630472;157074237636561399063 -73 \
    27025920925630464;-125987904400451 -51 27025920804028416;-42825555635783 -50 2702592080399\
    9744;31313068655033 -49 27025920803996160;-6231507727421 -50 27025920803995712;81421524383\
    07 -47 27025920803995656;-7512589540441802085105 -76 27025920803995648;-1404052380015 -50 \
    27025920801931264;-17804978081285 -49 27025920801902592;68783496853801 -50 270259208018990\
    08;75119291219683 -51 27025920801898560;253976816803 -45 27025920801898504;324692057501520\
    89934971 -78 27025920801898496;-92429571450689 -51 27025920799834112;57531288209917 -51 27\
    025920799805440;245475368971053 -51 27025920799801856;-94728635360593 -51 2702592079980140\
    8;-19461262835581 -51 27025920799801352;-2347162853073803384903 -76 27025920799801344;-273\
    1378828499 -48 27025920797708288;54165381534173 -50 27025920797704704;-14252183144657 -50 \
    27025920797704200;13426111060717979426227 -78 27025920797704192;-25028733365607 -50 270259\
    20795611136;11170569466443 -49 27025920795607552;4106133004779 -51 27025920795607104;-9462\
    36490013 -47 27025920795607048;-20224760741457228357337 -78 27025920795607040;302713959653\
    93 -50 27025920791445504;15290199539933 -51 27025920791413248;-1184845653165 -48 270259207\
    91412800;-94649056791219 -51 27025920791412744;651760574553863503763 -77 27025920791412736\
    \x3b-53788731684517 -51 27025920789348352;-4408669023883 -50 27025920789316096;-4818712956\
    827 -51 27025920789315592;13150473609556340424355 -78 27025920789315584;-4196620168571 -4\
    8 27025920787251200;-20742781052277 -51 27025920787218944;-5786431372615 -49 2702592078721\
    8496;-6069511605599 -49 27025920787218440;1663263525295163759377 -77 27025920787218432;-20\
    04115478441 -49 27025920667684864;-528161081747 -50 27025920667681280;1015089695761 -48 27\
    025920667680832;3998015981123 -51 27025920667680776;5437539281081022730797 -77 27025920667\
    680768;-135675150371 -51 27025920657227776;-1992143821999 -50 27025920657195520;-442089521\
    95123 -51 27025920657195016;-3078575223460632282387 -77 27025920657195008;-14306217647101 \
    -51 27025920653033472;578584618583 -48 27025920653001216;-5983771255511 -50 27025920653000\
    768;12925033989949 -51 27025920653000712;1350704668405333372131 -76 27025920653000704;-337\
    2494070409015618153 -75 27025918788632640;-19664465048846766526991 -76 27025918788632584;2\
    068477636278122201329 -77 27025918788632577;-9038860942266797424592401691827 -103 27025918\
    788632576;10951754962082027304585 -77 27025918786539520;6252043268797667929443 -77 2702591\
    8786535936;-12854961494604285605475 -76 27025918786535432;-3593115424441344033783 -75 2702\
    5918786535425;-132498911060739183600357314415 -98 27025918786535424;-86007651361197955699 \
    -74 27025918778179584;5348952283128652643367 -77 27025918778150912;937836519047799222571 -\
    77 27025918778147328;4246318159673241787089 -75 27025918778146824;2153138669516443613959 -\
    77 27025918778146817;7572382845571429076862738170649 -103 27025918778146816;-2758571865949\
    3476422219 -77 27025918652350464;6438699680840867391535 -76 27025918652321792;245364067317\
    66163914853 -77 27025918652318208;-3833286816933206301589 -75 27025918652317760;-485777227\
    0002386851341 -76 27025918652317704;-45041916069853470907 -77 27025918652317697;1030762785\
    873131776273981379867 -103 27025918652317696;377331622777059459235 -75 27025918650220552;1\
    4469583151865958600839 -77 27025918650220545;14021530342275415497518505149 -104 2702591865\
    0220544;8914421266257233258903 -77 27025918643961856;-3943580086712829157891 -77 270259186\
    43933184;-2848678694374091909333 -76 27025918643929600;-18613480814985471864051 -77 270259\
    18643929152;-17498692623477234288177 -77 27025918643929096;1759440734484701929833 -75 2702\
    5918643929089;1676689791344813891044884098071 -103 27025918643929088;-17836107411782646175\
    19 -75 27025918641864704;-729591075200448945929 -75 27025918641836032;30901585837284874708\
    19 -77 27025918641832448;14140714033350484419245 -77 27025918641831944;1999742875471488975\
    943 -75 27025918641831937;-1831010122320612607059902886051 -102 27025918641831936;16842156\
    93857083874543 -77 27025918639734848;-770559638436509363717 -74 27025918639734792;71633720\
    48342565891967 -77 27025918639734785;2308316551092202684180629695367 -104 2702591863973478\
    4;2878742808905 -49 27025715182469120;3835004650091 -49 27025715182436864;3628019888237 -5\
    1 27025715182436416;49413444048595 -51 27025715182436360;1313300936578067256729 -73 270257\
    15182436352;54494108027377 -50 27025715115360256;43616769996553 -50 27025715115328000;4380\
    20462343 -44 27025715115327552;96146336128415 -51 27025715115327496;6011570018286534229355\
    1 -77 27025715115327488;13326327890557 -49 27025715113263104;38758812795815 -51 2702571511\
    3230848;3106173577581 -51 27025715113230400;2274034921381 -47 27025715113230344;3628800869\
    9782333240383 -77 27025715113230336;4415748936915 -50 27025715048251392;61595814826003 -5\
    1 27025715048219136;26679392572213 -51 27025715048218688;18867648137839 -50 27025715048218\
    632;7159279938913576616961 -76 27025715048218624;-37391533466433 -51 27025715046154240;632\
    3476261259 -48 27025715046121984;21403072394471 -51 27025715046121536;2330454655197 -48 27\
    025715046121480;-128031185002486109799 -77 27025715046121472;1845915843319 -49 27025714914\
    033664;6632996819917 -49 27025714914001408;11410405546679 -51 27025714914000960;1441899684\
    4463 -50 27025714914000904;9805429629237130141617 -77 27025714914000896;20883929784987 -5\
    1 27025714911936512;24491304606561 -50 27025714911904256;4388793116173 -51 270257149119038\
    08;12316777897491 -50 27025714911903752;10229965276693181060223 -77 27025714911903744;-100\
    47139351891 -50 27025714846924800;1282482053677 -51 27025714846892544;2379612891361 -48 27\
    025714846892096;131761179541 -50 27025714846892040;-7377905214899167271505 -77 27025714846\
    892032;17886246471031 -51 27025714844827648;5278781115277 -48 27025714844795392;1096818745\
    8731 -48 27025714844794944;4259201155341 -51 27025714844794888;114128791164892739781 -70 2\
    7025714844794880;5359437708825 -48 27025714779815936;-120519168121777 -51 2702571477978368\
    0;-5242973614401 -50 27025714779783232;-72623574800739 -51 27025714779783176;-301740019909\
    58905490775 -77 27025714779783168;26222682402051 -51 27025714777718784;-198529184081479 -5\
    1 27025714777686528;-33856760742139 -49 27025714777686080;-66060882044171 -51 270257147776\
    86024;-50463640576631934442791 -77 27025714777686016;-18564758591007 -50 27025714775621632\
    \x3b3391990196597 -50 27025714775589376;-9137064915267 -51 27025714775588928;-161228850532\
    41 -51 27025714775588872;-962253850093737462807 -73 27025714775588864;-31366047396143 -51 \
    27025714771427328;-17198550066253 -51 27025714771395072;-2739910900191 -49 270257147713946\
    24;-16419171803501 -51 27025714771394568;-7050098402327057209041 -76 27025714771394560;-32\
    463628649837 -51 27025714769330176;18807640514077 -51 27025714769297920;25196617333529 -5\
    1 27025714769297472;1097519378109 -51 27025714769297416"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-9555688835215946782905 -77 270257\
    14769297408;7004142025587 -49 27025714767233024;-163281891137 -45 27025714767200768;-10145\
    84724681 -48 27025714767200320;27716009000999 -50 27025714767200264;2100509655396561116225\
    7 -77 27025714767200256;6605258521121 -50 27025714712707072;1844052949141 -47 270257147126\
    74816;22509434696129 -49 27025714712674368;8188645357181 -48 27025714712674312;37795100695\
    0900545777 -78 27025714712674304;-66803512518023 -51 27025714710609920;-49035189426633 -5\
    1 27025714710577664;2611253486527 -46 27025714710577216;103672223965843 -51 27025714710577\
    160;-47571972330434517612763 -78 27025714710577152;1447711684169 -50 27025714708512768;392\
    03334327885 -51 27025714708480512;6125983011911 -51 27025714708480064;12016158558155 -51 2\
    7025714708480008;-11947469845128624165989 -78 27025714708480000;-3204225101227 -51 2702571\
    4704318464;-1789063354309 -48 27025714704286208;297527620893 -48 27025714704285760;3981593\
    4694031 -51 27025714704285704;-11294196581804155030663 -77 27025714704285696;751101046959\
    5 -50 27025714702221312;15279734956807 -49 27025714702189056;12841815162665 -51 2702571470\
    2188608;3428151159929 -51 27025714702188552;1386920685139401133061 -75 27025714702188544;-\
    40818768332673 -51 27025714700124160;-40481977538799 -51 27025714700091904;-1523181238971\
    9 -50 27025714700091456;15617421256651 -51 27025714700091400;-1502467386904009917741 -74 2\
    7025714700091392;28654592178699 -51 27025714698027008;9425205701711 -50 27025714697994752;\
    -1637886564795 -50 27025714697994304;-536250022783 -51 27025714697994248;43294435106411448\
    3563 -77 27025714697994240;7326250144989 -48 27025714645598208;29342016362301 -51 27025714\
    645565952;13816360811215 -51 27025714645565504;2574529052941 -50 27025714645565448;1050599\
    9344088162860937 -77 27025714645565440;-20934719589157 -51 27025714643501056;-178291895168\
    95 -50 27025714643468800;-29251141295143 -51 27025714643468352;48479109983993 -51 27025714\
    643468296;-229546430238118970171 -77 27025714643468288;-11097618823571 -50 270257146414039\
    04;2988819518833 -47 27025714641371648;948582693139 -51 27025714641371200;18861826505703 -\
    51 27025714641371144;2507999609041705266989 -78 27025714641371136;-9566683227483 -51 27025\
    714637209600;49615434857485 -51 27025714637177344;-19864478677271 -51 27025714637176896;20\
    676750610067 -51 27025714637176840;6692024725171130449947 -77 27025714637176832;8245556704\
    89 -49 27025714635112448;16956395527107 -51 27025714635080192;55031763732387 -51 270257146\
    35079744;-112043468593 -43 27025714635079688;-41317145844188922396553 -78 2702571463507968\
    0;-26226745985559 -51 27025714633015296;-124983602285405 -51 27025714632983040;-4816496831\
    371 -50 27025714632982592;-31050391048657 -50 27025714632982536;17740530238022457170395 -7\
    8 27025714632982528;-14227857656161 -51 27025714630918144;-6858159311807 -50 2702571463088\
    5888;-36424111494061 -51 27025714630885440;-54220770064299 -51 27025714630885384;170312164\
    85526910646829 -77 27025714630885376;-25317562080537 -50 27025714628820992;-8527845909058\
    3 -51 27025714628788736;8151497971593 -51 27025714628788288;54501219107801 -51 27025714628\
    788232;-11544561392045900926645 -78 27025714628788224"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 1852).take 347) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.rows).drop
        316).take 347 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 316 347
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5862).take 182) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows.drop
        230).take 182 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 230 182
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 529
    (certificateNumeral% "140582063332341419959280953336385120908541699233024951924481001882879\
    9028782021217069079001061588523796962352046389046859751945655154840537691467206522353028\
    9080468292919771500923530424747503762855847907305027524728713571413855425013817909842317\
    040217657312348969920621185184046052086808023253400916924039168")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 1852).take 347)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 5862).take 182)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice015



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-508590331945 -50 27025714511380480;3\
    7828858295665 -51 27025714511348224;15191764349919 -51 27025714511347776;51758902190493 -5\
    1 27025714511347720;862748739292013080143 -77 27025714511347712;1201511568073 -50 27025714\
    509283328;16204433152233 -50 27025714509251072;603050411615 -49 27025714509250624;24641725\
    560819 -51 27025714509250568;-396255763081947255123 -74 27025714509250560;-51046368485699 \
    -50 27025714498797568;-22216579214001 -49 27025714498765312;916784141811 -48 2702571449876\
    4864;-6379953286241 -49 27025714498764808;-1625348413948874857515 -75 27025714498764800;-2\
    354865857947 -48 27025714496700416;1075017467857 -47 27025714496668160;467805714877 -49 27\
    025714496667712;4739570247341 -50 27025714496667656;-5514345625632421167805 -77 2702571449\
    6667648;34328274767599 -51 27025714494603264;19538460809709 -50 27025714494571008;-2723926\
    175881 -48 27025714494570560;3218723996125 -49 27025714494570504;17002635243403400180067 -\
    78 27025714494570496;-36801200979667 -51 27025712900767744;175243459726875 -51 27025712900\
    735488;-66678960029741 -51 27025712900735040;142612039497985 -51 27025712900734977;2465991\
    9511091653692813 -77 27025712900734976;230069315553741 -51 27025712896573440;2675718880549\
    17 -51 27025712896544768;-10105167474741 -50 27025712896540736;3254662951481 -45 270257128\
    96540673;83264887278302391301731 -77 27025712896540672;78631403819045 -51 2702571276655001\
    6;249944316157443 -51 27025712766521344;167260777329265 -51 27025712766517760;392890224428\
    67 -50 27025712766517312;107038423445389 -51 27025712766517256;49477920209591 -51 27025712\
    766517249;99283856637572028309069 -77 27025712766517248;-25690498617567 -50 27025712764452\
    864;53114926223811 -49 27025712764420608;106137109958783 -51 27025712764420160;64585023516\
    41 -49 27025712764420097;30227420167926982454727 -77 27025712764420096;23272944702559 -51 \
    27025712762355712;99368042888293 -51 27025712762327040;1193953222433 -48 27025712762323008\
    \x3b48399145965831 -51 27025712762322945;19790365089358670235975 -77 27025712762322944;528\
    6216992053 -47 27025712758161408;1832972733307 -46 27025712758132736;56754325461725 -50 27\
    025712758128704;36936667776239 -51 27025712758128641;22462601593322508329985 -76 270257127\
    58128640;-50211420365953 -51 27025712695246848;24879947607647 -51 27025712695218176;-20328\
    651320097 -50 27025712695214144;107479814833775 -51 27025712695214081;90063832057643832343\
    41 -77 27025712695214080;18492989209757 -49 27025712691052544;122173027263291 -51 27025712\
    691023872;69872143196859 -51 27025712691019840;25771864630989 -51 27025712691019777;413454\
    68415108025689339 -77 27025712691019776;196178340968917 -50 27025712565223424;539227754017\
    57 -51 27025712565194752;94344492089353 -50 27025712565191168;-137904843075231 -51 2702571\
    2565190720;31711544216005 -49 27025712565190664;-10843627456115 -50 27025712565190657;-210\
    38191300409541642067 -76 27025712565190656;70115448240229 -50 27025712563126272;1317916240\
    0705 -51 27025712563097600;5482754459915 -48 27025712563094016;64877265492309 -50 27025712\
    563093568;10852780017371 -50 27025712563093512;26046752893459 -51 27025712563093505;-60035\
    530200610930250433 -78 27025712563093504;352548525054403 -51 27025712561029120;-4571132989\
    8103 -51 27025712561000448;36421050421507 -51 27025712560996864;-126941581504687 -51 27025\
    712560996416;17452476531781 -48 27025712560996360;204531327099087 -51 27025712560996353;-1\
    5267093177016690850071 -78 27025712560996352;-7318370591689 -47 27025712556834816;-1186871\
    80916095 -50 27025712556806144;75912460353201 -51 27025712556802560;-57431072237495 -51 27\
    025712556802112;12449521363057 -48 27025712556802056;11637641694675 -51 27025712556802049;\
    -232610645295063014654627 -78 27025712556802048;75794726878681 -50 27025712554737664;10470\
    1668139413 -51 27025712554708992;101199603296689 -51 27025712554705408;66727532731543 -51 \
    27025712554704960;144851546615481 -51 27025712554704904;-16622383053027 -51 27025712554704\
    897;-90812808544819342870487 -78 27025712554704896;305131748069971 -51 27025712552640512;4\
    1931023271209 -51 27025712552608256;-18852181599869 -51 27025712552607808;239811074540529 \
    -51 27025712552607745;-1119719450208081500985 -73 27025712552607744;431460964095087 -51 27\
    025712550543360;11348681194055 -51 27025712550514688;2148247124513 -45 27025712550511104;-\
    86173746354159 -51 27025712550510656;1607422667481 -51 27025712550510600;72060488311531 -4\
    9 27025712550510593;127718186480621782433739 -78 27025712550510592;171291018340195 -51 270\
    25712493920256;99325912075487 -51 27025712493891584;77452819725185 -50 27025712493888000;1\
    43823012294029 -51 27025712493887552;-26319790838733 -51 27025712493887496;63740834037075 \
    -50 27025712493887489;10400761992837702684521 -76 27025712493887488;43733310935579 -51 270\
    25712489725952;-49753781758535 -51 27025712489697280;9474442551535 -48 27025712489693696;3\
    5155336989665 -48 27025712489693248;-1002486493 -37 27025712489693192;62904027278505 -51 2\
    7025712489693185;-39950490723418608390413 -77 27025712489693184;13040626400625 -50 2702571\
    2487628800;67044484712437 -50 27025712487596544;48269932971011 -51 27025712487596096;-2289\
    5786940853 -50 27025712487596033;-17500256431275608371773 -77 27025712487596032;-726461179\
    2963 -50 27025712483434496;-64475180591473 -50 27025712483405824;32321593846185 -50 270257\
    12483402240;171078428840165 -51 27025712483401792;65220341456857 -50 27025712483401736;765\
    52092744095 -51 27025712483401729;-93855454435671310157327 -77 27025712483401728;-17073304\
    885349 -49 27025712481337344;-23167989293825 -51 27025712481305088;36721944230875 -50 2702\
    5712481304640;3398710356813 -47 27025712481304577;-42146041020519131360487 -78 27025712481\
    304576;34975031929577 -50 27025646462992384;46506902577723 -50 27025646462960128;947295147\
    947 -46 27025646462959680;2387510794227 -48 27025646462959624;13894122634320079621197 -76 \
    27025646462959616;-22858332225383 -50 27025646395883520;-529924776339 -47 2702564639585126\
    4;45828511844659 -51 27025646395850816;-12446216747583 -51 27025646395850760;-225719293795\
    735266345 -74 27025646395850752;96056164756043 -51 27025646393786368;14708154026347 -49 27\
    025646393754112;42268582596569 -51 27025646393753664;-5567588138095 -50 27025646393753608;\
    871361088056245915401 -72 27025646393753600;2160677681209 -50 27025646328774656;9968313528\
    5755 -51 27025646328742400;-1411967535935 -49 27025646328741952;768174162019 -46 270256463\
    28741896;9670410250830528393285 -77 27025646328741888;1976605391423 -48 27025646326677504;\
    105206086450169 -51 27025646326645248;13299306689079 -49 27025646326644800;1601061314665 -\
    50 27025646326644744;18025133029759186322901 -77 27025646326644736;21770303629765 -51 2702\
    5646194556928;7876709011145 -48 27025646194524672;4092316922589 -49 27025646194524224;3884\
    862678087 -51 27025646194524168;720487764352339948419 -73 27025646194524160;-300757381839 \
    -49 27025646192459776;51156696854221 -50 27025646192427520;15330314364433 -51 270256461924\
    27072;8406291189567 -51 27025646192427016;9774476539297515579261 -77 27025646192427008;307\
    6110277507 -50 27025646060339200;-7075990764457 -48 27025646060306944;-3507848080535 -51 2\
    7025646060306496;-27483068197557 -50 27025646060306440;-14598234312952600980033 -76 270256\
    46060306432;78613833852337 -51 27025646058242048;-41521210248527 -50 27025646058209792;-66\
    914772372395 -51 27025646058209344;-44136702245469 -50 27025646058209288;-1480363496046660\
    688281 -76 27025646058209280;71255146872061 -51 27025646056144896;-35982752076479 -51 2702\
    5646056112640;5292463358329 -49 27025646056112192;-95639470065 -43 27025646056112136;-5322\
    572744835269090895 -76 27025646056112128;-16162331197853 -51 27025646051950592;-2317301755\
    2363 -49 27025646051918336;-20859112297517 -51 27025646051917888;-10913321031655 -50 27025\
    646051917832;-14030561635626206612487 -77 27025646051917824;81736014617133 -51 27025646047\
    756288;-51216748140137 -51 27025646047724032;50611214562967 -51 27025646047723584;32421585\
    632325 -50 27025646047723528;2162153534130766038681 -74 27025646047723520;75907569553503 -\
    51 27025645993230336;9097382520625 -49 27025645993198080;-30115938195903 -51 2702564599319\
    7632;-65022946000203 -51 27025645993197576;12104620766860697907719 -77 27025645993197568;-\
    79644654875869 -51 27025645991133184;-29141013466175 -50 27025645991100928;12545896995499 \
    -50 27025645991100480;7012900063363 -49 27025645991100424;-1670592355791623095695 -74 2702\
    5645991100416;31163635171447 -51 27025645989036032;9411240823905 -50 27025645989003776;-29\
    5283977681 -50 27025645989003328;5613336423895 -49 27025645989003272;183918406134079000331\
    3 -78 27025645989003264;11410302364599 -51 27025645984841728;565789679747 -51 270256459848\
    09472;20654640432595 -51 27025645984809024;17736018976473 -51 27025645984808968;-355624830\
    8036560588171 -78 27025645984808960;-52364518881453 -51 27025645980647424;-46012674588447 \
    -51 27025645980615168;-5793416870097 -51 27025645980614720;-16670367766951 -51 27025645980\
    614664;-4920554592922942998839 -77 27025645980614656;-9273217199339 -51 27025645978550272;\
    9368463498577 -49 27025645978518016;-3023494490201 -49 27025645978517568;-51275871329919 -\
    51 27025645978517512;20576605621742411550169 -77 27025645978517504;-57181298742365 -51 270\
    25645926121472;-136062216543057 -51 27025645926089216;48792686386603 -51 27025645926088768\
    \x3b-39058539356433 -51 27025645926088712;-99696605240618630354753 -78 27025645926088704;3\
    3756984984675 -50 27025645924024320;-5923130196859 -49 27025645923992064;-26219152300571 -\
    51 27025645923991616;7193566487019 -51 27025645923991560;-26332937458825214937745 -78 2702\
    5645923991552;490890346225 -51 27025645921927168;2486108693091 -49 27025645921894912;28714\
    803246845 -51 27025645921894464;-9456460224851 -51 27025645921894408;-11031512508185556436\
    575 -77 27025645921894400;1309065124961 -48 27025645917732864;38196467798327 -51 270256459\
    17700608;463144431089 -51 27025645917700160;9046969913819 -51 27025645917700104;1905873201\
    483774068065 -77 27025645917700096;-15927240572853 -50 27025645913538560;-22563614777015 -\
    49 27025645913506304;18653244895387 -49 27025645913505856;-31432375767621 -51 270256459135\
    05800;20217441185785008451775 -77 27025645913505792;-51282326070919 -51 27025645911441408;\
    -58355801013281 -51 27025645911409152;25261271278651 -51 27025645911408704;-8545979794765 \
    -49 27025645911408648;20927964640221314585073 -78 27025645911408640;8022967652055 -50 2702\
    5645909344256;-43083913523919 -51 27025645909312000;-7355326592445 -50 27025645909311552;-\
    3560263903589 -51 27025645909311496;-2191278267511946494265 -78 27025645909311488;-1543794\
    5258843 -51 27025645791903744;84239144883945 -51 27025645791871488;21188243407917 -51 2702\
    5645791871040;43369098602143 -51 27025645791870984;8552016977447874164325 -77 270256457918\
    70976;8865254492443 -49 27025645789806592;72431075295217 -51 27025645789774336;87466904806\
    1 -46 27025645789773888;22402643668911 -50 27025645789773832;13924652223826582224441 -77 2\
    7025645789773824;-46786473733249 -51 27025645779320832;-34573404465667 -50 270256457792885\
    76;14891091597209 -50 27025645779288128;-15499368690377 -50 27025645779288072;-16336275485\
    527044063471 -77 27025645779288064;32414545183929 -51 27025645777223680;58997332672295 -5\
    1 27025645777191424;2040614053425 -48 27025645777190976;23827630050189 -51 270256457771909\
    20;-941994353045947474655 -76 27025645777190912;12449817522313 -51 27025645775126528;36299\
    942510727 -51 27025645775094272;16870371134719 -50 27025645775093824;-379273119279 -50 270\
    25645775093768;-8675445971529327869729 -78 27025645775093760;-152533943898237 -51 27025644\
    181258304;378487768156495 -49 27025644181258241;115483108009503630059937 -77 2702564418125\
    8240;-59502527591115 -51 27025644177064000;-3220521861873 -47 27025644177063937;1179361251\
    3995321738001 -77 27025644177063936;281541657200333 -51 27025643845746688;23516563232929 -\
    47 27025643845718016;-325499907788511 -51 27025643845714432;21794424929369 -49 27025643845\
    713984;21023548775881 -51 27025643845713928;-27420485493617 -49 27025643845713921;-1393169\
    36650967833163253 -77 27025643845713920;88859934989777 -50 27025643843616832;9716684457832\
    9 -50 27025643843616776;-57065727795877 -51 27025643843616769;-74710840531272213457681 -7\
    8 27025643843616768;17057021808377 -46 27025643841552384;118342754161019 -51 2702564384152\
    3712;324376847942847 -50 27025643841520128;38356370713335 -49 27025643841519680;1340171836\
    04825 -48 27025643841519624;641926306305725 -51 27025643841519617;39256879693362411834065\
    3 -78 27025643841519616;301933953862091 -51 27025643837325376;206154431662651 -51 27025643\
    837325320;-4369376316459 -49 27025643837325313;-2490355606229199944017 -73 270256438373253\
    12;83538970291723 -49 27025643833163776;52087188510429 -51 27025643833131520;825721895170\
    9 -51 27025643833131072;185620720700673 -50 27025643833131009;-39929879051778040332705 -7\
    8 27025643833131008;350333257433321 -51 27025643831066624;166507494222333 -50 270256438310\
    37952;-8085381967009 -50 27025643831034368;14448619125977 -47 27025643831033920;2564974296\
    8431 -48 27025643831033864;19158202709315 -48 27025643831033857;1467974156384303512305 -7\
    1 27025643831033856;813886456789689 -51 27025643774410816;263390993170857 -50 270256437744\
    10760;38201394099487 -51 27025643774410753;-60282604898752686193023 -78 27025643774410752;\
    409201687442805 -51 27025643763957760;266673123121937 -51 27025643763929088;-6895310384489\
    1 -49 27025643763925504;130456897383561 -51 27025643763925056;-92320105911243 -51 27025643\
    763925000;44346907758657 -49 27025643763924993;-187793585185465183315145 -78 2702564376392\
    4992;-107735832935593 -51 27025643761827904;-56684822304391 -51 27025643761827841;-7761286\
    118690061815149 -77 27025643761827840;26777077864083 -51 27025440237453312;2660486745645 -\
    48 27025440237421056;24165819972307 -51 27025440237420552;12325757675777456835561 -76 2702\
    5440237420544;51919912012297 -51 27025440235356160;79113703918791 -51 27025440235323904;22\
    812735999649 -50 27025440235323456;3834607864387 -50 27025440235323400;1917222261961342243\
    2801 -76 27025440235323392;50277269266957 -51 27025440036126720;-2851747704529 -48 2702544\
    0036094464;-5884625508387 -50 27025440036094016;-3566807078327 -51 27025440036093960;17693\
    45483491749028047 -76 27025440036093952;3695170586401 -50 27025440034029568;518750953629 -\
    49 27025440033997312;-3337983604643 -50 27025440033996864;-2102715847749 -48 2702544003399\
    6808;-2472002868495202752255 -77 27025440033996800;-1256441515807 -47 27025439966920704;39\
    278066704103 -50 27025439966888448;18477718506461 -49 27025439966888000;-13359236792063 -5\
    1 27025439966887944;5142716388337712235597 -77 27025439966887936;12236797184089 -49 270254\
    39899811840;-64640077122691 -51 27025439899779584;-41314460492067 -51 27025439899779136;-4\
    624611068043 -46 27025439899779080;-42351651827539354605669 -77 27025439899779072;11377761\
    847911 -48 27025439893520384;-2239441488101 -48 27025439893488128;27129757318149 -50 27025\
    439893487680;57227964810055 -51 27025439893487624;10670953664248795139859 -77 270254398934\
    87616;53826395252555 -51 27025439891423232;21965216842279 -51 27025439891390976;1847469383\
    6187 -50 27025439891390472;107751786969036131103 -74 27025439891390464;12584731036555 -51 \
    27025439889326080;-4205879785803 -51 27025439889293824;20735189157425 -49 2702543988929332\
    0;14715534372834314349603 -77 27025439889293312;-4222498497141 -48 27025439767691264;14314\
    465055735 -50 27025439767659008;20470259379773 -51 27025439767658560;44007116770777 -50 27\
    025439767658504;2852821561111251135503 -75 27025439767658496;-44470467476745 -51 270254397\
    65594112;17159748462935 -50 27025439765561856;54827200889331 -50 27025439765561408;3469884\
    7222857 -50 27025439765561352;-3715828495221496693521 -78 27025439765561344;3395124494038\
    7 -50 27025439761399808;2415971971025 -50 27025439761367552;175678996109 -47 2702543976136\
    7104;-14136265256297 -50 27025439761367048;8422384821015110544041 -78 27025439761367040;-2\
    602915593961 -49 27025439759302656;-41679138116287 -51 27025439759270400;36400230533009 -5\
    1 27025439759269952;-421657174145 -45 27025439759269896;-25489431806711083378451 -78 27025\
    439759269888;3414786146403 -47 27025439757205504;5826689699997 -49 27025439757173248;74558\
    157604947 -51 27025439757172800;-20687779012961 -50 27025439757172744;-1121619099747432217\
    0785 -77 27025439757172736;37265038118095 -50 27025439755108352;-10326047994003 -51 270254\
    39755076096;1988718997199 -49 27025439755075648;-33161232514335 -51 27025439755075592;-307\
    3844740769610647819 -75 27025439755075584;6676134232837 -51 27025439753011200;410282594293\
    1 -51 27025439752978944;5652678109911 -50 27025439752978440;3902467790931645918075 -77 270\
    25439752978432;-25753779984225 -51 27025439750914048;-7309244930593 -50 27025439750881792;\
    20025871188813 -51 27025439750881344;-2093600144789 -51 27025439750881288;-249855682962325\
    7564977 -76 27025439750881280;31733411943763 -51 27025439631376384;1262530989883 -48 27025\
    439631344128;1555450664797 -51 27025439631343680;-12159256154365 -50 27025439631343624;109\
    58268888307008466107 -77 27025439631343616;12049673924499 -49 27025439620890624;4338233637\
    343 -49 27025439620858368;1231764612705 -48 27025439620857864;-376464724838723830491 -77 2\
    7025439620857856;10760532968993 -51 27025439616696320"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-11931046861821 -51 2702543961666406\
    4;15052772773189 -50 27025439616663616;-314131632737 -49 27025439616663560;-10812223418131\
    032249945 -78 27025439616663552;-5000104543517 -50 27025437888643072;-4016845815191 -47 27\
    025437888610816;-108225042769149 -51 27025437888610312;-16095150018148747135317 -77 270254\
    37888610304;23736004596183 -49 27025437886545920;-132204710335 -46 27025437886513664;78605\
    881859 -48 27025437886513216;-15579687902175 -50 27025437886513160;1287814496275766458790\
    7 -76 27025437886513152;8903469065593 -51 27025437882351616;-35556571122959 -50 2702543788\
    2322944;-24841710009491 -51 27025437882318856;838393185985037365137 -74 27025437882318848;\
    113024926137123 -51 27025437880254464;-18219353115 -48 27025437880225792;-13241142678053 -\
    50 27025437880221760;7181411940119 -51 27025437880221704;19618843474804440049365 -76 27025\
    437880221696;33342042351767 -51 27025437813145600;-1512456164905 -47 27025437813116928;-45\
    492774919153 -51 27025437813112896;-5146447828807 -49 27025437813112840;-31770695539891494\
    47265 -76 27025437813112832;-2953226803387 -51 27025437746036736;-26610588490959 -50 27025\
    437746008064;-19009715088831 -48 27025437746004480;1009270550775 -46 27025437746004032;-17\
    435185067631 -51 27025437746003976;15443977600017495086649 -77 27025437746003968;723133735\
    8379 -50 27025437743939584;-222162918813 -49 27025437743907328;5698099789247 -50 270254377\
    43906824;3208502474652877108161 -76 27025437743906816;5924491923025 -49 27025437741842432;\
    13462161998353 -51 27025437741810176;-19684630499243 -49 27025437741809672;-13195078290583\
    318293801 -77 27025437741809664;-30621854764891 -51 27025437613916160;5086252201049 -49 27\
    025437613887488;-30365603079893 -50 27025437613883904;5672746187171 -51 27025437613883456;\
    121968611351055 -50 27025437613883400;65969277619579437050573 -77 27025437613883392;632616\
    01051019 -50 27025437611819008;19493452943897 -51 27025437611790336;-30840419428493 -49 27\
    025437611786752;78050273814359 -50 27025437611786304;82042655088637 -51 27025437611786248;\
    27363125620475770343257 -77 27025437611786240;-3010612562625 -48 27025437609721856;-107911\
    11329937 -50 27025437609689600;-12528331683527 -51 27025437609689152;4588788847801 -51 270\
    25437609689096;2995953632910873143335 -78 27025437609689088;5147500842381 -48 270254376076\
    24704;-34627564917951 -51 27025437607592448;12467311089339 -50 27025437607592000;100517591\
    17313 -50 27025437607591944;-68516433426740673475853 -78 27025437607591936;-7210296316625 \
    -50 27025437605527552;-6191403156905 -51 27025437605495296;41691280687277 -50 270254376054\
    94792;-45460932091761340520979 -78 27025437605494784;17122410811561 -50 27025437603430400;\
    8245260827675 -48 27025437603398144;80853430338631 -51 27025437603397696;46949638291965 -5\
    1 27025437603397640;-1179380503260679876151 -74 27025437603397632"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 2199).take 332) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.rows.drop
        151).take 332 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 151 332
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6044).take 219) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows).drop
        412).take 219 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 412 219 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 551
    (certificateNumeral% "140555034920506519185066304383549000114648105566785117926043936353699\
    8723550517383875728236125880928758929853850314266721728331656004392518526213192047552539\
    2279283040969488800561225236242776231282104973365041210472365202259038227715213273984838\
    077932722387006297643277740489759118137195653591146369126580304")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 2199).take 332)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6044).take 219)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice016



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "15093859603843 -51 27025358498856960;\
    13058040868713 -50 27025358498824704;6399196231623 -49 27025358498824200;49209150029305266\
    66339 -77 27025358498824192;21560059012023 -51 27025358492565504;10601772998771 -50 270253\
    58492536832;-634559747611 -49 27025358492533248;10200456150603 -48 27025358492532744;96010\
    97476491663221079 -76 27025358492532736;10987336227555 -50 27025358431748096;-102172165163\
    97 -51 27025358431719424;34993660118201 -51 27025358431715840;31870664164779 -51 270253584\
    31715336;6302119160505176562099 -77 27025358431715328;-19615538224941 -50 2702535842545664\
    0;4534003429667 -51 27025358425427968;-16162638036847 -51 27025358425424384;-851044670859 \
    -50 27025358425423880;-17458205535755246719275 -77 27025358425423872;-15786255593729 -50 2\
    7025358291238912;-6539478412085 -51 27025358291210240;-7687056425121 -49 27025358291206656\
    \x3b-28390156079639 -51 27025358291206152;-26860563388467642634983 -77 27025358291206144;5\
    827638333229 -51 27025358289141760;8560995384603 -49 27025358289113088;45334581813805 -51 \
    27025358289109504;-4987154272047 -49 27025358289109000;7215702994041421001031 -77 27025358\
    289108992;-6983616480955 -50 27025358284947456;-1674102985751 -50 27025358284915200;-31450\
    79128849 -49 27025358284914696;140293043171371597689 -74 27025358284914688;27014238415929 \
    -51 27025358157021184;286656747713 -51 27025358156992512;-4210141436475 -49 27025358156988\
    928;-13140677416345 -51 27025358156988424;-2534658256834486853343 -77 27025358156988416;26\
    32204579573 -48 27025358150729728;499715226073 -45 27025358150697472;-6015380329439 -49 27\
    025358150696968;1040980321235965553625 -75 27025358150696960;2597621501185 -50 27025358029\
    094912;14978091153879 -51 27025358029066240;5836202770693 -50 27025358029062656;-178180462\
    3177 -48 27025358029062152;-4635716980460549751837 -76 27025358029062144;46836781817663 -5\
    1 27025358026997760;-1015754860093 -51 27025358026969088;-29130780176035 -51 2702535802696\
    5504;3592355264995 -47 27025358026965000;2061503468687008529197 -77 27025358026964992;2105\
    401306651 -50 27025358022803456;28105765048609 -50 27025358022774784;361077230821 -48 2702\
    5358022771200;37313253036675 -51 27025358022770696;5314983477447107137337 -78 270253580227\
    70688;-4201623647341 -51 27025358020706304;2076965931791 -48 27025358020677632;20376087490\
    15 -51 27025358020674048;-21933551633105 -51 27025358020673544;-7934638408203647167529 -7\
    7 27025358020673536;23903498391429 -50 27025358016512000;1255309252443 -51 270253580164833\
    28;1615858761637 -50 27025358016479744;-11892600906467 -49 27025358016479240;7518326390442\
    250149295 -77 27025358016479232;28166092386999 -51 27025358012317696;679458184905 -49 2702\
    5358012289024;-1029162239907 -48 27025358012285440;117559377017 -45 27025358012284936;-120\
    0997431549151339835 -75 27025358012284928;26207875919127 -51 27025358010220544;-1480018376\
    8213 -51 27025358010188288;-515633832671 -49 27025358010187784;-6618590877399830846937 -7\
    8 27025358010187776;4364921637255 -49 27025358008123392;10410701640641 -50 270253580080947\
    20;-35654709701573 -51 27025358008091136;18163700222471 -50 27025358008090632;-67049580153\
    58210077301 -77 27025358008090624;-6917686107347 -48 27023655542226944;-9109229177477 -49 \
    27023655542198272;23161808431741 -51 27023655542194184;70416299873801 -51 2702365554219417\
    7;-13747416935807936971863 -76 27023655542194176;-16663850338925 -51 27023655540129792;113\
    561932110403 -51 27023655540101120;97581066928909 -51 27023655540097025;322241849907203877\
    70833 -77 27023655540097024;-59779903008681 -51 27023655538032640;83007506359025 -51 27023\
    655538003968;31091296932133 -50 27023655537999880;2356383268163 -48 27023655537999873;1116\
    2973231745643139195 -76 27023655537999872;-4291232772737 -46 27023655403814912;12835271067\
    4353 -51 27023655403786240;18127600530701 -48 27023655403782152;45399512261885 -50 2702365\
    5403782145;-2237568980581588638621 -77 27023655403782144;36602802905621 -51 27023655273791\
    488;23874093616859 -50 27023655273762816;-2185214102253 -49 27023655273758728;-22610241248\
    681 -50 27023655273758721;-70482900222044558909 -75 27023655273758720;-64667906323421 -51 \
    27023655271694336;111268376505701 -51 27023655271665664;35422900208567 -51 270236552716615\
    76;11460208779425 -51 27023655271661569;13761178285585616317951 -78 27023655271661568;-118\
    351336490369 -51 27023655269597184;6877781502521 -49 27023655269568512;54454874021209 -51 \
    27023655269564424;21669497194989 -50 27023655269564417;-30430045091081036151891 -78 270236\
    55269564416;-1563891292197 -48 27023655265402880;187274828249367 -51 27023655265374208;163\
    43319773909 -50 27023655265370120;-22454177307869 -50 27023655265370113;-10147846428707921\
    932071 -77 27023655265370112;-1077618333001 -46 27023655263305728;35599354086675 -51 27023\
    655263277056;-14648294480467 -49 27023655263272961;392919951378693427981 -73 2702365526327\
    2960;-13008177197747 -49 27023655261208576;12675485427405 -50 27023655261179904;3613001904\
    787 -51 27023655261175816;57325496769461 -51 27023655261175809;-7592303302983789408767 -7\
    7 27023655261175808;-43062606064141 -49 27023655206682624;-72968807879 -51 270236552066539\
    52;23352159742545 -50 27023655206649857;-230147006759246603481 -73 27023655206649856;18009\
    842560109 -50 27023655202488320;118754587423711 -51 27023655202459648;-75270229884535 -50 \
    27023655202455560;-138627948897911 -51 27023655202455553;-13425629144012167932759 -76 2702\
    3655202455552;-42175295845323 -50 27023655198294016;13438917218633 -48 27023655198265344;-\
    9994295249501 -48 27023655198261249;-4959451437730926915597 -75 27023655198261248;-3834593\
    1047175 -50 27023655194099712;40414946598013 -51 27023655194071040;-32916067391045 -50 270\
    23655194066952;917750133107 -47 27023655194066945;-11085014206279721234043 -78 27023655194\
    066944;-4645086471701 -51 27023655192002560;24361451182991 -51 27023655191973888;-29365255\
    443483 -51 27023655191969793;-6841355495509291069131 -77 27023655191969792;-5182454485585\
    1 -51 27023655135379456;-825513707329 -49 27023655135350784;-3229510959419 -51 27023655135\
    346696;-4646551038093 -50 27023655135346689;-12297481648000854205173 -77 27023655135346688\
    \x3b-3586142758965 -49 27023655126990848;61728840752219 -51 27023655126962176;127795009171\
    7 -51 27023655126958088;-4433036924621 -50 27023655126958081;-8944001804778436710673 -78 2\
    7023655126958080;-35394638461897 -51 27023655124893696;33769633217309 -50 2702365512486502\
    4;1232385850419 -48 27023655124860929;1989270989851878819723 -77 27023655124860928;1831541\
    68223575049317 -76 27023650978824192;4944949798362482345689 -77 27023650978795520;35318341\
    63701734574135 -76 27023650978791432;6852195312867237045485 -77 27023650978791425;-3179317\
    976929376594980042003225 -103 27023650978791424;-24762295682211477450871 -76 2702365097669\
    8368;1002942995092422589949 -75 27023650976694273;-1999127543442737226696612662509 -102 27\
    023650976694272;11608852988056337405851 -75 27023650974601216;-1482359224553819532465 -76 \
    27023650974597128;-2623372051866980018777 -76 27023650974597121;30554505002193576850302017\
    47557 -102 27023650974597120;-17990067712985672490221 -77 27023650968338432;-1391448354209\
    8327399139 -76 27023650968309760;-20638411090744662261911 -77 27023650968305665;-814930301\
    5914513600283332472085 -104 27023650968305664;10457929875791643534287 -77 2702365096624128\
    0;10435429840910442839971 -77 27023650966212608;1630900570113400797447 -76 270236509662085\
    20;-24350136652438606071 -77 27023650966208513;-2736501736451210405143327312577 -104 27023\
    650966208512;-14649214293824757718805 -76 27023650911715328;-2135063658095586348949 -76 27\
    023650911686656;11977740599490728548267 -76 27023650911682561;-103848930525075572743541531\
    7423 -103 27023650911682560;-998207689603983828769 -75 27023650907521024;10462763472344609\
    700351 -76 27023650907492352;-7830028994909661437337 -76 27023650907488264;-10093192210688\
    525612843 -76 27023650907488257;107309443621166151571609505619 -98 27023650907488256;-2692\
    262473091538841203 -74 27023650903298048;545174015021713365163 -75 27023650903293953;54861\
    2515328384265707243218287 -102 27023650903293952;-3783468491354651613671 -75 2702365089913\
    2416;-131813071710907236859 -74 27023650899103744;-1095034279687872297615 -74 270236508990\
    99656;-2116006818510308060147 -74 27023650899099649;-13462681621473407318320861533049 -10\
    4 27023650899099648;15620678287663619530439 -77 27023650897035264;659246674823107955205 -7\
    6 27023650897006592;-1257606954621328246373 -75 27023650897002497;858488710243455130155797\
    339313 -102 27023650897002496;-19976237755123504391387 -77 27023647086481408;-893068003874\
    3523887053 -77 27023647086477824;1712550614872017031713 -76 27023647086477313;-28614769857\
    21814641388786671729 -103 27023647086477312;10451835899880000673691 -77 27023646683856896;\
    1097807464431317947373 -74 27023646683828224;-6572101212631642386637 -76 27023646683824640\
    \x3b141684703230635938575 -71 27023646683824136;-2025573274764217121151 -75 27023646683824\
    129;-580832852494528444336754823231 -101 27023646683824128;4069732754502302874669 -75 2702\
    3646681731072;12570930217258753564199 -77 27023646681727488;8014429587102796331115 -77 270\
    23646681726977;5733699739794522999926503438995 -103 27023646681726976;-3631460809536401538\
    997 -77 27023646679633920;-1722840782531792563275 -74 27023646679630336;324578280620113171\
    371 -74 27023646679629832;-427001787201832983188112019137 -100 27023646679629824;287685580\
    5691141782561 -77 27023646673371136;1755235578407596391201 -76 27023646673342464;137454436\
    4418150623533 -76 27023646673338880;1671653598316405461743 -76 27023646673338369;126735452\
    5686088355293993578909 -102 27023646673338368;2549006593472052447781 -75 27023646671273984\
    \x3b-35266942733231112759 -77 27023646671245312;135049395275218982387 -72 2702364667124172\
    8;2956767886276132046821 -74 27023646671241224;2924591979126524156163053951793 -103 270236\
    46671241216;3569656666920183204667 -77 27023646549639168;1473805202566252236603 -74 270236\
    46549610496;-1623569055591504929501 -75 27023646549606912;3323145577354277334151 -77 27023\
    646549606401;-1297779318271284098254883560193 -104 27023646549606400;144263647513410838802\
    51 -77 27023646545444864;15957384314259626950867 -77 27023646545416192;1293312312911658163\
    5201 -77 27023646545412608;1089521890227475798313 -74 27023646545412104;151489665712786226\
    4041 -75 27023646545412097;6043730823821629442959673867219 -104 27023646545412096;57927211\
    00960923352037 -77 27023646541221888;692189987892799162285 -76 27023646541218304;136815206\
    6379305763035 -76 27023646541217793;-4830032637164604753184139942753 -104 2702364654121779\
    2;531533869151754320541 -72 27023646537056256;273065450771756970061 -77 27023646537027584;\
    4628388621771195851849 -76 27023646537024000;5628397175997972750213 -76 27023646537023496;\
    -4869921295747124581069 -76 27023646537023489;-1843669602010417051701446563183 -103 270236\
    46537023488;8654523489845854328153 -77 27023646532861952;6414906360315494702763 -77 270236\
    46532833280;405270526227469397555 -76 27023646532829696;9828681735529942494795 -77 2702364\
    6532829185;-1336212859665504751702554398273 -103 27023646532829184;14689291099917 -51 2702\
    3586822750208;-32642716869661 -51 27023586822721536;5943870401587 -51 27023586822717448;48\
    6348519099 -51 27023586822717441;2893333897895983653657 -77 27023586822717440;749546298296\
    13 -51 27023586820653056;-143487057844349 -51 27023586820624384;-32606987659621 -50 270235\
    86820620289;-19395210632702368844835 -77 27023586820620288;14352930113023 -48 270235868185\
    55904;-11767014200265 -50 27023586818527232;-16906099411679 -49 27023586818523144;-2763256\
    7164555 -51 27023586818523137;4160091880433029592961 -76 27023586818523136;1892570602965 -\
    48 27023586554314752;2053396556503 -48 27023586554286080;10079083581567 -50 27023586554281\
    992;-29544719747537 -51 27023586554281985;-14054516783985266350283 -78 27023586554281984;4\
    1949945247095 -50 27023586552217600;-232580142065983 -51 27023586552188928;91562848974353 \
    -51 27023586552184840;13376851514643 -49 27023586552184833;-37752401763300140889853 -78 27\
    023586552184832;315087084437519 -51 27023586550120448;-5237509480957 -50 27023586550091776\
    \x3b-35210360271939 -51 27023586550087688;-128795092507967 -51 27023586550087681;470594202\
    4752975129649 -74 27023586550087680;25453656044953 -50 27023586543828992;-63277673565721 -\
    51 27023586543800320;39305873386565 -50 27023586543796225;-36141904460633837698179 -78 270\
    23586543796224;72841007003443 -51 27023586541731840;-31916959772473 -50 27023586541703168;\
    14453348490969 -49 27023586541699080;-4982896157161 -51 27023586541699073;-102567108061607\
    83226217 -77 27023586541699072;8308448995647 -50 27023586420097024;6989711317135 -50 27023\
    586420068352;648314628279 -48 27023586420064257;-137326653974735150289 -77 270235864200642\
    56;196028994062433 -50 27023586415902720;-40225579150331 -49 27023586415874048;63024556785\
    767 -49 27023586415869960;27452353797039 -48 27023586415869953;125224339445858578094715 -7\
    7 27023586415869952;231580193268123 -51 27023586407514112;-14904222203387 -49 270235864074\
    85440;95865062752843 -49 27023586407481352;25299836571275 -48 27023586407481345;-313956426\
    40702136026265 -77 27023586407481344;23909142405489 -49 27023586405416960;-90772266029193 \
    -51 27023586405388288;120187736762155 -51 27023586405384193;-9232532182819236165693 -76 27\
    023586405384192;-92005185632085 -51 27023586403319808;873145122373 -50 27023586403291136;-\
    5129342708417 -51 27023586403287041;-5769729329914597544133 -75 27023586403287040;-6075049\
    433315 -46 27023578232815616;2391305434705 -51 27023578232786944;57770760936219 -51 270235\
    78232782856;13432147279103 -49 27023578232782849;-24120159190803331591299 -76 270235782327\
    82848;11050571179681 -50 27023578230718464;94797855815303 -51 27023578230689792;-198584085\
    95533 -51 27023578230685697;4050257209348497348747 -76 27023578230685696;-25412454235307 -\
    50 27023578228621312;77571853842897 -51 27023578228592640;3807320693033 -47 27023578228588\
    552;-38069117577457 -51 27023578228588545;11572360175918155064451 -76 27023578228588544;-2\
    7540903621815 -51 27023577964380160;32424870478993 -51 27023577964351488;-8928653163535 -4\
    7 27023577964347400;-91787340403369 -51 27023577964347393;10950220184277854423637 -76 2702\
    3577964347392;167198908897975 -51 27023577962283008;119034974547863 -50 27023577962254336;\
    -1071240023393 -48 27023577962250248;41435928139479 -49 27023577962250241;2262183215911863\
    9656733 -76 27023577962250240;-256178595548899 -51 27023577960185856;13095757565769 -48 27\
    023577960157184;20354095008169 -49 27023577960153096;9522905399019 -50 27023577960153089;-\
    64120149705789671319375 -77 27023577960153088;214131947165 -43 27023577953894400;-80882938\
    97727 -51 27023577953865728;-31853916999655 -51 27023577953861633;-3660298961077447603601\
    3 -77 27023577953861632;78302294150667 -51 27023577951797248;149851883160221 -51 270235779\
    51768576;-201259268701 -45 27023577951764488;-22059970351869 -51 27023577951764481;2304343\
    9591193264894627 -78 27023577951764480;-64272633300945 -51 27023577830162432;3717399778934\
    5 -50 27023577830133760;-11807118237749 -47 27023577830129665;161569927964373237855 -72 27\
    023577830129664;189067531060449 -51 27023577825968128;145632794221053 -51 2702357782593945\
    6;34743094707583 -51 27023577825935368;1851436764031 -46 27023577825935361;107064111464147\
    12415141 -75 27023577825935360;79490624389637 -51 27023577817579520;-8749788383911 -51 270\
    23577817550848;-25564996839393 -50 27023577817546760;15505144980675 -47 27023577817546753;\
    831323656105178980249 -75 27023577817546752;58938511820653 -51 27023577813385216;-11087702\
    503031 -50 27023577813356544;-48631875901389 -50 27023577813352449;-275797224092557930444\
    5 -74 27023577813352448;20357633665403 -51 27023243225366528;701441765517 -46 270232432253\
    37856;28142652952921 -51 27023243225333824;26739651754803 -51 27023243225333768;3522817692\
    270353532237 -76 27023243225333760;101366607619875 -51 27023243221172224;44077122022729 -5\
    0 27023243221143552;427512223965 -46 27023243221139520;93093183810395 -51 2702324322113946\
    4;47061699007592746494381 -77 27023243221139456;2833225243025 -50 27023243091148800;-16934\
    96511227 -51 27023243091120128;23553092510117 -50 27023243091116544;3995744397581 -50 2702\
    3243091116040;5550787013432812983741 -77 27023243091116032;57602285032667 -50 270232430869\
    54496;197036895157329 -51 27023243086925824;31070710051767 -50 27023243086922240;128689763\
    8275 -48 27023243086921792;19654777950897 -48 27023243086921736;-64043751887223 -51 270232\
    43086921729;90105153284265816808839 -77 27023243086921728;-751599735919 -46 27023243084857\
    344;33160857922051 -50 27023243084828672;2083359421129 -49 27023243084824640;1436781446848\
    1 -51 27023243084824584;-20012426868565705729701 -77 27023243084824576;53259501940463 -51 \
    27023243082760192;40627675854271 -51 27023243082731520;30769394554889 -50 2702324308272793\
    6;17419219935029 -51 27023243082727432;25775451967801 -50 27023243082727425;34887862925916\
    198158961 -77 27023243082727424;1312316404133 -50 27023243024039936;3096278305069 -49 2702\
    3243024011264;1660939010005 -50 27023243024007232;12900769845461 -51 27023243024007176;-44\
    69356087791937926129 -76 27023243024007168;100967285289955 -50 27023243019845632;-56125615\
    701303 -50 27023243019816960;-30451182473263 -49 27023243019812928"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-36513396428149 -49 270\
    23243019812872;-16283313388825 -50 27023243019812865;-34672629644785099544031 -77 27023243\
    019812864;140541812321807 -51 27023243015651328;-179602636748327 -51 27023243015622656;-12\
    9172224633477 -51 27023243015619072;-544925809157 -51 27023243015618624;-31565167745675 -4\
    9 27023243015618568;-193231101469737 -51 27023243015618561;-58662267975098860406061 -77 27\
    023243015618560;11118511961863 -49 27023243013554176;-29699183726545 -50 27023243013525504\
    \x3b20756249299673 -49 27023243013521472;63990368636143 -51 27023243013521416;122727521474\
    681 -51 27023243013521409;34498788730495854879387 -77 27023243013521408;89419679513 -46 27\
    023242956931072;3930723721491 -48 27023242956902400;-13234647530197 -51 27023242956898368;\
    1440306429831 -47 27023242956898312;-7946494392183966078437 -77 27023242956898304;35503576\
    948163 -51 27023242952736768;-44347491249801 -51 27023242952708096;17856510148701 -49 2702\
    3242952704064;39138391806999 -50 27023242952704008;53711828203633 -51 27023242952704001;-1\
    764755544806194890723 -75 27023242952704000;2318992889571 -51 27023242948542464;-599212263\
    89121 -50 27023242948513792;-4564955616689 -51 27023242948510208;-55955401166223 -50 27023\
    242948509760;112574606732739 -51 27023242948509704;-33445129120721 -50 27023242948509697;-\
    64454264463310177788471 -78 27023242948509696;17109514204077 -50 27023242946445312;-157458\
    871511987 -51 27023242946416640;-168811601394127 -51 27023242946412608;20113271808785 -51 \
    27023242946412552;36856590878243 -50 27023242946412545;-1133391787210597689909 -77 2702324\
    2946412544;-22569625837661 -50 27023242944348160;-19381012756537 -49 27023242944319488;441\
    82100252005 -51 27023242944315456;49827591325697 -51 27023242944315400;-23089874909 -49 27\
    023242944315393;-14346434924131654363211 -77 27023242944315392;-9796830348131 -51 27023242\
    822713344;19732800497831 -50 27023242822684672;30104425019221 -51 27023242822681088;-73441\
    872189 -44 27023242822680584;-648830681286175620791 -74 27023242822680576;-38683149626593 \
    -51 27023242818519040;33923894599679 -50 27023242818490368;37515903728313 -51 270232428184\
    86784;-1111378979203 -49 27023242818486336;47614408619593 -50 27023242818486280;-184209090\
    54217 -51 27023242818486273;18236920548959300659617 -78 27023242818486272;86229610645161 -\
    51 27023242816421888;44400667611083 -49 27023242816393216;-30340721733887 -51 270232428163\
    89632;43093378808745 -51 27023242816389184;-7128479860909 -50 27023242816389128;8556560241\
    363 -50 27023242816389121;34438153217472474627093 -77 27023242816389120;40196148892723 -5\
    1 27023242814324736;29825202491651 -50 27023242814296064;2214450583131 -47 270232428142924\
    80;1022445415 -36 27023242814291976;-17733106467185 -51 27023242814291969;9954023017154357\
    196651 -78 27023242814291968;6925003256507 -49 27023242812227584;-37038725273593 -49 27023\
    242812198912;3923740199457 -50 27023242812195328;34987592684187 -51 27023242812194880;-532\
    22370094883 -50 27023242812194824;-15670922337385 -48 27023242812194817;-26737583925706246\
    470235 -78 27023242812194816;-309453370713 -44 27023242810130432;-27180223863367 -51 27023\
    242810101760;-40278941666841 -51 27023242810098176;3013041209247 -51 27023242810097728;199\
    10820090473 -49 27023242810097672;-74691621261419 -51 27023242810097665;309966123366723273\
    05629 -77 27023242810097664;150204725763 -50 27023242808033280;22521393323511 -51 27023242\
    808004608;10515948347201 -51 27023242808000576;9427181177281 -50 27023242808000520;-444032\
    4628303 -50 27023242808000513;-230617129601986098633 -73 27023242808000512;5921692538797 -\
    50 27023242805936128;5826312156707 -50 27023242805907456;10015035643 -50 27023242805903872"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 2531).take 311) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.rows).drop
        483).take 311 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 483 311 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6263).take 201) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows.drop
        119).take 201 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 119 201 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512
    (certificateNumeral% "230474138258660120993856879542035747660819259482799957710892771061966\
    1305145497088384634249030277524078109427529165388610555802416838172724419893343752312179\
    1404178341682987218758577891709683425521201703213146198733711799244375017962285266713087\
    3217543881440556769350208251095788408581550910666137293296644")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 2531).take 311)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6263).take 201)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice016
end
end

/- ENReplay.Coefficients.Block330UpperMerge05Part0000Slice017 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice017



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "426915824413 -46 27023242805903368;-7\
    308512308931 -51 27023242805903361;602153326038837394225 -75 27023242805903360;-5863120821\
    9215 -50 27023234635431936;-88310181144471 -51 27023234635403264;28394186862289 -50 270232\
    34635399680;-23504304712079 -50 27023234635399176;-150782110943059 -51 27023234635399169;-\
    55154762860723727920173 -77 27023234635399168;92624570239095 -51 27023234631237632;-715775\
    64443659 -51 27023234631208960;-11775214952179 -51 27023234631205376;-31786221987709 -50 2\
    7023234631204872;12540245713545 -49 27023234631204865;17625175582790355845811 -76 27023234\
    631204864;-41475865947623 -50 27023234564128768;-30247489323895 -51 27023234564100096;1419\
    8170632139 -51 27023234564096512;-126043958599637 -51 27023234564096008;78917769907355 -5\
    1 27023234564096001;-8514864406505001571845 -75 27023234564096000;26358015900711 -49 27023\
    234501214208;68918852876187 -51 27023234501185536;30041705818099 -50 27023234501181952;-23\
    290772762107 -51 27023234501181448;-73851164771759 -51 27023234501181441;42650768162357074\
    433805 -77 27023234501181440;62436348415661 -51 27023234497019904;-17343923727125 -48 2702\
    3234496991232;-34105180005785 -50 27023234496987648;-84593962452451 -51 27023234496987144;\
    -99819926804959 -51 27023234496987137;-5404150670289786900303 -76 27023234496987136;-27549\
    900361405 -51 27023234494922752;-21143719634117 -51 27023234494894080;-29811907556297 -51 \
    27023234494890496;-724845873747 -49 27023234494889992;627606374893 -50 27023234494889985;-\
    19146148791066863799051 -77 27023234494889984;44302714292559 -50 27023234492825600;-165404\
    46052403 -51 27023234492796928;24627739981227 -51 27023234492793344;-25254336760105 -50 27\
    023234492792840;-32182340777629 -51 27023234492792833;28350805582044506517957 -77 27023234\
    492792832;-76785647176331 -50 27023234434105344;-10678827422349 -49 27023234434076672;-127\
    2150326707 -49 27023234434073088;-88366195205701 -51 27023234434072584;-88710518049039 -5\
    1 27023234434072577;-8218548493239578513565 -77 27023234434072576;18817608210275 -50 27023\
    234429911040;-35738619919593 -49 27023234429882368;5215071020337 -50 27023234429878784;-11\
    2621025337027 -51 27023234429878280;52900525942761 -51 27023234429878273;-8094732966539599\
    263975 -77 27023234429878272;-63140649545737 -51 27023234427813888;4561615566223 -48 27023\
    234427785216;-38677436595257 -51 27023234427781632;54309101961267 -51 27023234427781128;68\
    681953932375 -50 27023234427781121;19139818552309217691201 -77 27023234427781120;212042120\
    2643 -45 27023234425716736;-32642290167117 -51 27023234425688064;33692498430707 -50 270232\
    34425684480;-111963260238757 -51 27023234425683976;-73849576346473 -50 27023234425683969;1\
    1061441061971190011849 -76 27023234425683968;94564528237371 -51 27023234423619584;-9687849\
    534909 -50 27023234423590912;85928752346775 -51 27023234423587328;-3217338370349 -47 27023\
    234423586824;-22701124294557 -50 27023234423586817;7837112853757466281275 -77 270232344235\
    86816;-81532838905855 -51 27023234366996480;-820736110195 -46 27023234366967808;5658597802\
    5 -40 27023234366964224;-11548224958883 -51 27023234366963720;-2481693414489 -50 270232343\
    66963713;3589320103063353251213 -76 27023234366963712;-40043543048711 -50 2702323436280217\
    6;-66208461806267 -49 27023234362773504;-28714941872567 -51 27023234362769920;-13247304890\
    7687 -51 27023234362769416;-113372243158851 -51 27023234362769409;-1141774625400015938553\
    7 -75 27023234362769408;-31103872994415 -51 27023234360705024;-37209736243249 -50 27023234\
    360676352;-4435013026509 -51 27023234360672768;-7920761031483 -49 27023234360672264;-11945\
    47521851 -49 27023234360672257;520888328069918212947 -78 27023234360672256;78278381380565 \
    -50 27023234358607872;-13884578108345 -49 27023234358579200;14287641996553 -49 27023234358\
    575616;41495271892547 -51 27023234358575112;33084904632155 -51 27023234358575105;279745925\
    42289616127117 -77 27023234358575104;-19797402347581 -49 27023234356510720;-7213597716863\
    3 -51 27023234356482048;38561387683633 -49 27023234356478464;-218704144212185 -51 27023234\
    356477960;-134095636934945 -51 27023234356477953;-4903909669693400150585 -78 2702323435647\
    7952;-5154904358989 -49 27023234354413568;-67945396954723 -51 27023234354384896;1379458763\
    4793 -51 27023234354381312;-189884791340891 -51 27023234354380808;2533622178673 -49 270232\
    34354380801;1710498889707986168463 -73 27023234354380800;64546991738603 -51 27023234232778\
    752;-47225434257571 -51 27023234232750080;-27682998635703 -51 27023234232746496;-913297070\
    91375 -50 27023234232745992;41796351540759 -51 27023234232745985;8259515805452033559649 -7\
    7 27023234232745984;107747282818839 -51 27023234228584448;55764897071193 -51 2702323422855\
    5776;-15087327207837 -50 27023234228552192;51911678894421 -49 27023234228551688;-442191583\
    9341 -48 27023234228551681;44999140602033724231567 -77 27023234228551680;20742116018557 -5\
    0 27023234226487296;38516289922955 -51 27023234226458624;-76342009053701 -51 2702323422645\
    5040;-3479553054341 -48 27023234226454536;54323426945255 -51 27023234226454529;24327498530\
    534631376335 -77 27023234226454528;17487634395487 -50 27023234224390144;-6663300923925 -4\
    8 27023234224361472;422199221573 -51 27023234224357888;346704461881 -48 27023234224357384;\
    -27125767805597 -50 27023234224357377;-5309040940117310894011 -78 27023234224357376;547553\
    41634201 -51 27023234222292992;-6508421149367 -48 27023234222264320;-12163144509111 -51 27\
    023234222260736;9576942499423 -49 27023234222260232;5251172593283 -51 27023234222260225;-2\
    0666369716487289193011 -78 27023234222260224;-8446230805409 -50 27023234220195840;-1341440\
    36512779 -51 27023234220167168;111931783847743 -51 27023234220163584;22661426359035 -51 27\
    023234220163080;-104501438476623 -51 27023234220163073;-56985688791975725800803 -77 270232\
    34220163072;41985813059675 -50 27023234216001536;19769898297235 -51 27023234215972864;-780\
    747086563 -45 27023234215969280;257946350983 -48 27023234215968776;1083012385427 -50 27023\
    234215968769;25564705534373108536115 -77 27023234215968768;20259470722547 -51 270231037731\
    47136;1466968009813 -46 27023103773118464;145693156108361 -51 27023103773114880;1295996921\
    95997 -51 27023103773114432;100064378267815 -51 27023103773114369;4808070455241117170925 -\
    75 27023103773114368;-16922793503335 -49 27023103638929408;12643011902393 -51 270231036389\
    00736;29145201933645 -51 27023103638897152;10015593508529 -49 27023103638896704;-268437036\
    37019 -50 27023103638896641;-14318863231266955846485 -76 27023103638896640;-13021494833594\
    5 -50 27023103504711680;19381678269579 -49 27023103504683008;-20864548366027 -51 270231035\
    04679424;-125921756342181 -51 27023103504678976;824279911041 -45 27023103504678913;-681129\
    33003742537568385 -77 27023103504678912;-45613299033915 -50 27023103500517376;193598051471\
    25 -51 27023103500488704;16594976608285 -50 27023103500485120;-11842347162095 -51 27023103\
    500484672;-20315271317859 -50 27023103500484609;-16645018342016519868777 -77 2702310350048\
    4608;20542662481877 -51 27023103496323072;59226690005081 -51 27023103496294400;47464410142\
    597 -50 27023103496290816;-2981898821457 -50 27023103496290368;14079936040151 -50 27023103\
    496290305;15554426417747031869145 -76 27023103496290304;14611291490417 -49 270231034376028\
    16;-5657408158895 -49 27023103437574144;64856064641135 -51 27023103437570560;-241893630749\
    35 -51 27023103437570112;81505384698489 -50 27023103437570049;-11059719619200148743483 -7\
    6 27023103437570048;-160859753484267 -51 27023103433408512;10021339940975 -49 270231034333\
    79840;76400606956865 -51 27023103433376256;31057230503571 -50 27023103433375808;6661474282\
    2093 -51 27023103433375745;1584320670099908997165 -77 27023103433375744;2686392542855 -48 \
    27023103429214208;-43899577909431 -51 27023103429185536;157492243272709 -51 27023103429181\
    952;2483005794229 -50 27023103429181504;-63499349519367 -50 27023103429181441;-24860768221\
    93618420767 -76 27023103429181440;54187269358703 -50 27023103427117056;1372552644129 -46 2\
    7023103427088384;52969085975389 -51 27023103427084800;27459506235603 -51 27023103427084352\
    \x3b47244176720005 -50 27023103427084289;29165692235428408683933 -77 27023103427084288;-58\
    43108417077 -47 27023103370493952;514305782107 -49 27023103370465280;-38890235596175 -51 2\
    7023103370461696;27240220729205 -51 27023103370461248;16915201823533 -50 27023103370461185\
    \x3b-20895340326060151605381 -77 27023103370461184;32348444566465 -51 27023103362105344;22\
    14763116241 -51 27023103362076672;31969722628299 -49 27023103362073088;63664545543741 -51 \
    27023103362072640;-6646967034175 -51 27023103362072577;2058314150190588032925 -74 27023103\
    362072576;-100690364588301 -51 27023103360008192;-5036137430911 -51 27023103359979520;-106\
    97353672109 -50 27023103359975936;45257391493911 -51 27023103359975488;5149354839857 -48 2\
    7023103359975425;-9024524920935271893873 -77 27023103359975424;-137723697056623 -51 270231\
    03303385088;-40477848246251 -49 27023103303356416;-36655162078061 -51 27023103303352832;-3\
    7418604758131 -51 27023103303352384;-87035777178321 -51 27023103303352321;-606295391182381\
    1856873 -73 27023103303352320;17546790622571 -50 27023103299190784;-3192853585937 -49 2702\
    3103299162112;153150431404691 -51 27023103299158528;-401554888253 -51 27023103299158080;13\
    868913278385 -49 27023103299158017;21602799134600926150731 -78 27023103299158016;-52855918\
    615347 -51 27023103294996480;31350051050453 -50 27023103294967808;18343876218137 -49 27023\
    103294964224;25886912830021 -51 27023103294963776;-26201276231819 -49 27023103294963713;-9\
    22286557311670274177 -74 27023103294963712;-29209284501485 -50 27023103292899328;505458921\
    66641 -51 27023103292870656;65521599886999 -51 27023103292867072;-8734206134773 -51 270231\
    03292866624;65766369517157 -50 27023103292866561;29846568951630205099133 -77 2702310329286\
    6560;-27931966814173 -50 27023103290802176;24888447173007 -50 27023103290773504;-270339800\
    89291 -51 27023103290769920;92222495373077 -51 27023103290769472;-21170957066803 -51 27023\
    103290769409;-42469197389141662180683 -78 27023103290769408;-31994705689013 -51 2702310328\
    8705024;43868821572539 -51 27023103288676352;45398112563357 -51 27023103288672768;-4807608\
    037239 -49 27023103288672320;12383502251141 -49 27023103288672257;8895195839070405722565 -\
    77 27023103288672256;-7024758962093 -51 27023103169167360;7747261630773 -49 27023103169138\
    688;176895507772997 -51 27023103169135104;10375004069447 -49 27023103169134656;70816944089\
    43 -48 27023103169134593;-10885677402002646293019 -76 27023103169134592;-44945411249499 -5\
    1 27023103164973056;-4165385579249 -50 27023103164944384;80016384740355 -51 27023103164940\
    800;-64987034316261 -51 27023103164940352;82200166578449 -51 27023103164940289;-3274716245\
    5319749804453 -78 27023103164940288;-40836477982235 -51 27023103160778752;-27247910083719 \
    -51 27023103160750080;190601343141227 -51 27023103160746496;-49461898181947 -51 2702310316\
    0746048;5140870967949 -51 27023103160745985;-3654767569901351194541 -77 27023103160745984;\
    -14990508211069 -50 27023103158681600;-61595534603577 -51 27023103158652928;1209075393701 \
    -49 27023103158649344;100134271957601 -51 27023103158648896;93186503295047 -51 27023103158\
    648833;3783569002121936738315 -77 27023103158648832;3926198142121 -47 27023103156584448;-3\
    3039004159173 -50 27023103156555776;19659115258023 -48 27023103156552192;-245598961215 -5\
    0 27023103156551744;32153552441027 -51 27023103156551681;24705053555624148483559 -77 27023\
    103156551680;16790660868021 -50 27023103154487296;-44654201899473 -51 27023103154458624;45\
    106844360983 -50 27023103154455040;-1594801371699 -46 27023103154454592;21075667065145 -4\
    9 27023103154454529;-27974167478521383494495 -78 27023103154454528;-8775179887999 -51 2702\
    3103150292992;-23642022928699 -50 27023103150264320;44201728661733 -51 27023103150260736;-\
    70638951465795 -51 27023103150260288;29542480212621 -50 27023103150260225;3566282703696454\
    303703 -76 27023103150260224;-19751109087465 -51 27023086593249280;-192885498461327 -49 27\
    023086593245248;-35886361053435 -50 27023086593245185;-10017006806523258020661 -75 2702308\
    6593245184;-102263014812751 -51 27023086257733632;-346437520517573 -51 27023086257704960;-\
    12627167085279 -50 27023086257701376;-280233481170841 -50 27023086257700928;-3811654904267\
    97 -51 27023086257700872;259072235094189 -51 27023086257700865;-133115495240208273345189 -\
    77 27023086257700864;-567926222328389 -51 27023086253510656;-167459749468095 -50 270230862\
    53506624;-41405525887579 -51 27023086253506561;-20856630695032493374377 -76 27023086253506\
    560;132803949363801 -51 27023086247247872;49576025405161 -50 27023086247219200;-9210674222\
    6629 -49 27023086247215616;281179143009053 -51 27023086247215168;-13480577881429 -50 27023\
    086247215105;13166150163026260923705 -75 27023086247215104;-563118811548971 -51 2702308612\
    3515904;61350919759509 -50 27023086123487232;-134824649126839 -49 27023086123483648;-85712\
    4603800299 -51 27023086123483200;-132592377904523 -50 27023086123483144;172144279556963 -5\
    1 27023086123483137;-29072813440921500702225 -76 27023086123483136;157519535185209 -50 270\
    23086119321600;104534099765785 -51 27023086119292928;80028413410079 -51 27023086119289344;\
    -20285427644135 -51 27023086119288896;57963023122737 -51 27023086119288840;8664482906389 -\
    48 27023086119288833;267869299561960754135511 -78 27023086119288832;3755266075517 -47 2702\
    3086115098624;-171147601880315 -50 27023086115094592;-28792261705573 -49 27023086115094529\
    \x3b2270698692418179909941 -75 27023086115094528;-53435647169827 -51 27023086113030144;714\
    19000854031 -51 27023086113001472;-97428462026143 -50 27023086112997888;-132706412627249 -\
    50 27023086112997440;-45791627146071 -49 27023086112997384;263833186389399 -51 27023086112\
    997377;20425154839069622601141 -78 27023086112997376;-196834136401649 -51 2702308610883584\
    0;23448346047179 -50 27023086108807168;-44406491413205 -49 27023086108803584;-426029977434\
    09 -50 27023086108803136;25016691894207 -50 27023086108803080;27808824610287 -51 270230861\
    08803073;-10626974627647811394375 -76 27023086108803072;-184250569099409 -50 2702308598926\
    9504;-638151018259963 -51 27023085989265472;58761947940979 -51 27023085989265409;-46511196\
    233246521328791 -77 27023085989265408;79125049094659 -50 27023085978812416;82118870937245 \
    -50 27023085978783744;-90507193081629 -51 27023085978780160;-1901873591013 -44 27023085978\
    779712;6368326487067 -47 27023085978779656;464758402953185 -51 27023085978779649;-68842994\
    5202595686733 -76 27023085978779648;-76390296355865 -50 27023085974618112;-90601123268799 \
    -49 27023085974589440;-144382655753261 -50 27023085974585856;-432778658842021 -51 27023085\
    974585408;-164593794062327 -51 27023085974585352;120152405321513 -51 27023085974585345;-44\
    448191497645401709431 -78 27023085974585344;-34209529383975 -51 27023085970395136;-2164758\
    90041335 -51 27023085970391104;37107763017985 -50 27023085970391041;7071790617984240702479\
    1 -78 27023085970391040;-2738938674722221277285 -74 27022143573229568;24278458878874940808\
    279 -77 27022143573200896;32830965863512337304837 -77 27022143573196864;461421625645728291\
    995 -77 27022143573196808;8865800094728554139069 -77 27022143573196801;-274711752345642483\
    5682159030837 -103 27022143573196800;12054670786903091338513 -77 27022143571132416;1031400\
    77883969597931 -70 27022143571103744;2227967747178202819101 -74 27022143571100160;50952465\
    13845256553601 -76 27022143571099656;5335844367448442832847 -76 27022143571099649;68959191\
    89759497426800812491587 -103 27022143571099648;17008659652897779141339 -77 270221435040235\
    52;23221308391272296903575 -77 27022143503994880;557874407163511911879 -77 270221435039912\
    96;-6213356338566236325051 -77 27022143503990792;-27873315926830975395595 -77 270221435039\
    90785;-3283321798081136364141043302393 -103 27022143503990784;592553588937900934619 -76 27\
    022143501926400;-630889113076382456907 -75 27022143501897728;2588925097294618796245 -75 27\
    022143501893640;3392732464788100388785 -76 27022143501893633;50799546458389098504009615912\
    9 -103 27022143501893632;1293153824679586825457 -77 27022143304794112;16280404441345750669\
    637 -77 27022143304765440;-123221842542275651653 -77 27022143304761856;7018439749259139710\
    51 -74 27022143304761408;-5713807884770935665809 -75 27022143304761352;3679755821811545353\
    5 -71 27022143304761345;-9617739995359972970405327944549 -104 27022143304761344;2274046350\
    626173702529 -76 27022143302696960;-596937384192962238555 -75 27022143302668288;-112086272\
    70984693041801 -77 27022143302664704;-10626338965001866613809 -77 27022143302664200;-28264\
    08303254697272107 -76 27022143302664193;-4381483291096264391654984918285 -104 270221433026\
    64192;562631909034406146221 -73 27022143300599808;-3005055069276310743623 -77 270221433005\
    71136;4849611842013986770599 -77 27022143300567552;7543304395133406152817 -76 270221433005\
    67048;2661323745047051055817 -76 27022143300567041;1306976298410223331129668875711 -103 27\
    022143300567040;-96592292766887085513 -75 27022143296405504;30395623198623050031 -74 27022\
    143296376832;16693476581049050715965 -77 27022143296372800;-531896120022736932281 -75 2702\
    2143296372744;-1723451029089156582069 -76 27022143296372737;-38131616229107112477038340373\
    7 -101 27022143296372736;1310428885563623227877 -77 27022143294308352;13502061113652459037\
    01 -77 27022143294279680;-9982705886525090589009 -77 27022143294276096"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-108188974661767154\
    4297 -76 27022143294275592;7060961130252034111403 -77 27022143294275585;393952685013984117\
    0058449656133 -104 27022143294275584;236278614198085 -51 27022126328320000;37160160056362\
    3 -51 27022126328315968;1940979712083371 -51 27022126328315905;40947874889798692602969 -7\
    5 27022126328315904;-320093046651751 -51 27022126322057216;-18207752028367 -49 27022126322\
    028544;5276813392705 -51 27022126322024512;122613066618659 -51 27022126322024449;-26157954\
    997557202572207 -77 27022126322024448;261107357281243 -51 27022126127022080;-3364616627721\
    79 -50 27022126126993408;-203196903975363 -50 27022126126989824;249241076412691 -51 270221\
    26126989376;87200345220879 -48 27022126126989320;385051063541237 -50 27022126126989313;269\
    539536319875538155997 -78 27022126126989312;276371091827189 -51 27022126124896256;43745685\
    98699 -46 27022126124892224;183904560191105 -51 27022126124892161;-4210151635673209528597 \
    -76 27022126124892160;-158146619524821 -50 27022126122799104;-401475364250809 -51 27022126\
    122795520;-260392534427441 -51 27022126122795072;158758789811033 -50 27022126122795009;-87\
    110935231241691661161 -78 27022126122795008;-584105930949485 -51 27022126120730624;3612918\
    4043513 -51 27022126120701952;-363721951045135 -49 27022126120698368;63810844572069 -50 27\
    022126120697920;136220166059239 -49 27022126120697864;705926296693847 -51 2702212612069785\
    7;-441089030393558235463277 -78 27022126120697856;-25414504371703 -49 27022126116536320;-8\
    3227358846119 -51 27022126116507648;-197029782048725 -51 27022126116503616;12694938322661 \
    -51 27022126116503560;-31176143066141 -51 27022126116503553;-114440162162024964093769 -77 \
    27022126116503552;-187228923433263 -51 27022126114439168;-25739889920905 -48 2702212611441\
    0496;-27661813642487 -47 27022126114406912;-38708825594949 -49 27022126114406464;-32931831\
    350625 -51 27022126114406408;54285991666283 -49 27022126114406401;-5871444283577867012578\
    1 -78 27022126114406400;-2842844215086705488045 -76 27021868695322624;-6552794816257773466\
    571 -76 27021868695293952;-27665915668958233071329 -77 27021868695289920;92992359999097521\
    90441 -77 27021868695289857;-1867063704114264278194037064963 -102 27021868695289856;718924\
    5487718106173329 -76 27021868693225472;-11346169243580199008687 -77 27021868693196800;-129\
    32145847927613510985 -77 27021868693193216;-367579157203478709035 -72 27021868693192768;-2\
    8512779092238303921073 -77 27021868693192705;-1259815601903191122299027772891 -103 2702186\
    8693192704;2428125566954468971815 -77 27021868559007744;-309854115082788839327 -70 2702186\
    8558979072;-2864074726589189879741 -76 27021868558975488;1985540829639675826999 -77 270218\
    68558975040;19533216243161344608037 -76 27021868558974984;-25473377122532843325509 -77 270\
    21868558974977;2607713929926468120610428572997 -102 27021868558974976;27360351644524613386\
    1 -74 27021868556910592;-5319400170369986986617 -76 27021868556881920;-1340868914352621863\
    7259 -77 27021868556877888;-20558718329708847744751 -76 27021868556877825;-115533561948431\
    9766953797534197 -102 27021868556877824;-8719716377548447245191 -77 27021868554813440;7462\
    252339305772734129 -77 27021868554784768;5365553579282859414315 -77 27021868554780736;2443\
    2057289221830902627 -77 27021868554780680;1501638337157702618869737448251 -103 27021868554\
    780672;6015719922001623072455 -77 27021868426887168;-4232350446039872953603 -76 2702186842\
    6858496;3349984100384224648603 -77 27021868426854912;4513672760181577331099 -77 2702186842\
    6854464;133408507799829684701 -76 27021868426854401;1090625651325057004896224195655 -104 2\
    7021868426854400;3917030707037712912071 -76 27021868424790016"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 2842).take 337) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.rows).drop
        282).take 337 := by
  have h := PrefixCheck326337.two 282 337 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.prefixPageLength
      (by decide)
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6464).take 228) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows).drop
        320).take 228 := by
  have h := PrefixCheck326337.two 320 228 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.prefixPageLength
      (by decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 565
    (certificateNumeral% "293733183884103996178922650891822655153174350145678666830955103355265\
    0131424952035948717222558808228285042118234470068865157561233254917150152392920510712199\
    5983658527909720437721923191695341785237389194081530451627613397874584925506677577155296\
    1541")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 2842).take 337)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6464).take 228)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-6270464146639658321263 -76 270218684\
    24761344;-13409770571039919213725 -77 27021868424757760;-2299494629539249874739 -76 270218\
    68424757312;-15581505913286999733919 -77 27021868424757249;329052177133392520440882746228\
    7 -104 27021868424757248;4404114707552840354943 -77 27021868420595712;-3690926297729370571\
    61 -77 27021868420567040;-8435665150806993031111 -76 27021868420563456;1265552191087742017\
    351 -74 27021868420563008;10900646081378833420935 -76 27021868420562952;-11748299106680460\
    489453 -76 27021868420562945;-343026420896569421457819666033 -104 27021868420562944;250176\
    2880818402973505 -76 27021868418498560;-1177062100314617193953 -76 27021868418469888;24675\
    32634970849668495 -76 27021868418465856;-4455198803221833854081 -77 27021868418465793;-637\
    9262602566232344474758922613 -104 27021868418465792;2323071570878018807233 -76 27021868416\
    401408;-3707601368039700542091 -77 27021868416372736;-4999793617161689036095 -77 270218684\
    16369152;-5781844404245146233907 -77 27021868416368704;2066231850905113827977 -75 27021868\
    416368641;474206476172524965731653467385 -102 27021868416368640;-7093985951487 -50 2251813\
    1559768064;-50710774222519 -50 22518131559764480;-144734044403797 -51 22518131559763976;19\
    30279913707 -49 22518131559763969;-11735897314647357596745 -77 22518131559763968;512846202\
    59083 -51 22518131559760896;79249438330161 -50 22518131559760392;15566330181567 -51 225181\
    31559760385;-677886460899613182399 -75 22518131559760384;50653715504229 -51 22518131559759\
    944;66627180750113 -51 22518131559759888;-25159282204931 -51 22518131559759881;17032625325\
    993785889381 -76 22518131559759880;-4161984693209938058919 -76 22518131559759873;436696206\
    847348674821128111305 -102 22518131559759872;270810853153437 -52 22518131557670912;1115564\
    5086769 -50 22518131557667328;57938336273097 -51 22518131557666880;2625141708897 -49 22518\
    131557666824;-22871195211985 -51 22518131557666817;44345842861669404974919 -77 22518131557\
    666816;243601830023061 -51 22518131557663744;326107197067217 -51 22518131557663296;4941930\
    9425309 -51 22518131557663240;41722934608771 -51 22518131557663233;4872805196126803889908\
    5 -77 22518131557663232;147240799385511 -51 22518131557662848;14279634006975 -50 225181315\
    57662792;784114557025 -45 22518131557662785;63565268830125680775885 -77 22518131557662784;\
    117955285203313 -52 22518131557662736;11132740122341 -51 22518131557662729;224481671646596\
    06908083 -77 22518131557662728;16551290516563499401341 -77 22518131557662721;1120991817347\
    2071110217425950503 -103 22518131557662720;97574332412121 -51 22518131490562048;-100749889\
    194639 -51 22518131490558464;115131943788941 -51 22518131490558016;-35545168520541 -49 225\
    18131490557960;-16733494804345 -51 22518131490557953;27340404021776527084221 -77 225181314\
    90557952;-30403329084561 -49 22518131490554880;179098002604991 -51 22518131490554432;-2682\
    0372571005 -51 22518131490554376;-268620470063369 -51 22518131490554369;-25427269449199195\
    70631 -73 22518131490554368;978320669861 -50 22518131490553984;-256703631932051 -51 225181\
    31490553928;-39585333171175 -48 22518131490553921;-67917453837645712153035 -77 22518131490\
    553920;-98022002947997 -51 22518131490553872;-133863065932099 -51 22518131490553865;-16337\
    401808279827692963 -75 22518131490553864;-65663014555526553243351 -76 22518131490553857;-5\
    129337212389538521969845711735 -102 22518131490553856;252948311264173 -52 2251813148846489\
    6;11288092528703 -49 22518131488461312;-789167996925 -47 22518131488460808;-1222504462480\
    1 -48 22518131488460801;4062430868535061381359 -76 22518131488460800;324768792343079 -52 2\
    2518131488457728;-56823788183837 -51 22518131488457224;6974267548677 -50 22518131488457217\
    \x3b-669085912188014083581 -76 22518131488457216;-20567619085555 -49 22518131488456776;182\
    757093193205 -51 22518131488456720;41515222055271 -50 22518131488456713;145689720041265426\
    10881 -76 22518131488456712;954914943925019714091 -71 22518131488456705;910584930911318300\
    137095527841 -101 22518131488456704;-11607470664599 -48 22518131358441472;-61544744531519 \
    -50 22518131358437888;-50590585730955 -50 22518131358437440;-5351785895911 -51 22518131358\
    437384;-20552224280221 -49 22518131358437377;-52760594339226024035819 -78 2251813135843737\
    6;4986739186849 -50 22518131358434304;-7722080198129 -51 22518131358433856;33529434996605 \
    -49 22518131358433800;12033172336733 -50 22518131358433793;-529450829829777805827 -72 2251\
    8131358433792;8001545473511 -51 22518131358433408;105577574083073 -51 22518131358433352;-8\
    2835053352507 -51 22518131358433345;30059836222666623446769 -78 22518131358433344;-1661562\
    7054163 -51 22518131358433296;-8622327573329 -51 22518131358433289;2170777839889546168936\
    7 -77 22518131358433288;-538979349590407041193 -77 22518131358433281;-48042824889447060614\
    97048782391 -104 22518131358433280;82348894501161 -51 22518131356344320;74235316384393 -5\
    1 22518131356340736;43298675301683 -50 22518131356340288;-95492421854055 -51 2251813135634\
    0232;-82044869224551 -51 22518131356340225;9346610983574918329495 -77 22518131356340224;21\
    0994056788795 -51 22518131356337152;12048409169719 -46 22518131356336704;-6134015150977 -4\
    8 22518131356336648;-205320616420077 -51 22518131356336641;13015914042139603694569 -77 225\
    18131356336640;148315240844429 -51 22518131356336256;-69881244740269 -51 22518131356336200\
    \x3b11010241745967 -49 22518131356336193;-21614595111746189527 -76 22518131356336192;-5537\
    620584475 -50 22518131356336144;-61521335785507 -51 22518131356336137;-1234938526540138515\
    2325 -77 22518131356336136;-109649018519973696943693 -78 22518131356336129;-83625325374617\
    30862059904107757 -104 22518131356336128;6251445211007 -50 22518131354247168;-166825872668\
    653 -51 22518131354243584;75601449581641 -50 22518131354243136;6610636841733 -51 225181313\
    54243080;-122498921030283 -51 22518131354243073;-18779060559947839148227 -78 2251813135424\
    3072;36563040971443 -50 22518131354240000;149635390289285 -51 22518131354239552;4400252940\
    987 -47 22518131354239496;-44562451069539 -50 22518131354239489;-66515359741246450374653 -\
    78 22518131354239488;995564335097 -45 22518131354239104;-72676736858097 -50 22518131354239\
    048;-19602776833985 -47 22518131354239041;-104136845803101524534467 -78 22518131354239040;\
    -55027770190773 -51 22518131354238992;-198473548743457 -51 22518131354238985;4336385702528\
    726088591 -77 22518131354238984;61492214892648953654177 -77 22518131354238977;401434784526\
    1395530359401938007 -104 22518131354238976;-12395332382037 -51 22518131352150016;-25693359\
    607479 -49 22518131352146432;-17937139947133 -51 22518131352145928;-36325929209033 -51 225\
    18131352145921;-3309356266040575707909 -74 22518131352145920;-3036913783281 -50 2251813135\
    2142848;75186317789459 -51 22518131352142344;9553306933973 -50 22518131352142337;-79224339\
    109200184097571 -78 22518131352142336;-24392815169981 -51 22518131352141896;-2577907832982\
    5 -51 22518131352141840;-26447630239741 -50 22518131352141833;36201763088568780736635 -78 \
    22518131352141832;-2162761354660707628859 -76 22518131352141825;-9171779384571830631931805\
    85483 -101 22518131352141824;282413577825617 -52 22518131350052864;100203668410079 -51 225\
    18131350049280;19457468337137 -51 22518131350048832;-63247766972605 -50 22518131350048776;\
    -1709873892679 -49 22518131350048769;7335310098054450917807 -76 22518131350048768;21881627\
    731639 -48 22518131350045696;8102656872201 -48 22518131350045248;-3781713557339 -51 225181\
    31350045192;34658883284637 -51 22518131350045185;28756047099787248377617 -78 2251813135004\
    5184;213436985026907 -52 22518131350044800;-84774570246707 -51 22518131350044744;-19582814\
    800283 -49 22518131350044737;-92374367421047822196497 -78 22518131350044736;2126228147643\
    7 -49 22518131350044688;-11224536032691 -50 22518131350044681;13161312592472957671337 -77 \
    22518131350044680;31686463503082142158903 -78 22518131350044673;59914263412202219307232800\
    799715 -106 22518131350044672"
theorem prefixPageLength : rows.length = 188 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 3179).take 149) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.rows.drop
        107).take 149 := by
  have h := PrefixCheck326337.one 107 149 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6692).take 39) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.rows.drop 36).take
        39 := by
  have h := PrefixCheck326337.one 36 39 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 188
    (certificateNumeral% "763863475047906949015770007423986316327673878212548191543986440017913\
    426962037840495341401994944411211646631936")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 3179).take 149)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6692).take 39)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0007Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0007Slice000.prefixPageLength

theorem checked : ReplayPlan326337.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 512).take 512)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 1024).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 1024).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 1536).take 512) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 1536).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4508455357197 -49 60421261;835775169\
    4611 -51 60421253;1951685900981 -48 60421252;13204287498629 -51 60421199;64501619736251 -4\
    9 60421197;120359004529683 -51 60421188;-4244169928639 -51 60421187;-5532104362611 -50 604\
    21186;5035545195455 -51 60421135;7456943994101 -51 60421133;27550183445787 -51 60421124;46\
    686248462767 -51 60421122;-44124350277291 -51 60420399;24015767509153 -49 60420398;1999513\
    0525697 -49 60420397;-40776856191173 -51 60420394;26278801094527 -51 60420393;-52942578971\
    27 -50 60420303;27981394688273 -51 60420297;23064106764029 -51 60420239;29702275379927 -4\
    9 60420234;18339205901695 -48 60420233;3401790111181 -51 60420230;32870969319835 -50 60420\
    229;50227347887239 -50 60420228;1295505827539 -48 60420175;380436289821925 -51 60420169;-1\
    6620706681321 -50 60420166;394755190818101 -51 60420164;8800253509751 -48 60420163;6783427\
    6069867 -51 60420162;-160307141959351 -51 60413359;22480677134523 -50 60413358;16156928185\
    329 -49 60413357;-3678422786559 -48 60413071;17707152307859 -51 60413070;-74234156319431 -\
    51 60413069;16181749055081 -51 60413061;-11408800493883 -49 60413060;-34667051656809 -51 6\
    0413007;14940527049351 -49 60413005;44298911453299 -50 60412996;-53578666441831 -51 604129\
    94;-1267602951423 -46 60412943;53123923892357 -51 60412941;7663022041363 -49 60412932;1816\
    524907645 -49 60412930;-1011088244673 -51 50265519;48976816636709 -51 50265517;18825079015\
    87 -50 50265455;79044924508143 -51 50265453;10835007117173 -50 50265452;44920661797465 -5\
    1 50265451;-3529196423493 -51 50265423;4114241177105 -51 50265421;-25661986583113 -50 5026\
    5419;11276358417453 -50 50265418;365345744703 -50 50265391;2058628312203 -48 50265389;3998\
    7311211209 -50 50265387;13265543914271 -51 50265386;1002985023771 -49 50265385;12068463644\
    121 -51 50265327;20265690122703 -51 50265325;7330163866417 -49 50265324;-14087514148189 -5\
    1 50265323;-3596277796133 -50 50265322;-8013675947057 -51 50265321;-1795471806673 -50 5026\
    5320;-8332002059941 -51 50265319;-11392603742715 -51 50265263;-17634050274793 -50 50265261\
    \x3b-54032322877 -50 50265259;8718156817369 -51 50265258;-7176939084805 -51 50265257;-1406\
    605327215 -48 50265255;698254704621 -48 50265231;-19588784879111 -51 50265229;72347877531\
    3 -47 50265227;2054686239645 -50 50265226;-5231947607737 -51 50265225;-25479592853813 -51 \
    50265223;7238732526195 -50 50265167;-22532826332609 -51 50265165;-10598142875347 -49 50265\
    164;3782516836375 -50 50265163;-6240095899897 -50 50265162;-1073255863431 -50 50265161;-76\
    0069700077 -51 50265160;-922592360149 -47 50265159;25367885341685 -51 50265135;-4836103728\
    129 -50 50265133;-8720987705357 -50 50265131;6622496679069 -51 50265130;-949697556051 -49 \
    50265129;2873833183627 -51 50265127;1674302262003 -48 50265103;832747953825 -49 50265101;-\
    3105707180213 -49 50265099;-2794329632105 -51 50265098;2464291760375 -51 50265097;-2427533\
    765431 -50 50265095;1441829138745 -47 50264495;66537951151719 -51 50264493;7051072482863 -\
    51 50264431;39444287067149 -49 50264429;-34334011306859 -51 50264428;29858502763961 -50 50\
    264427;-840882709785 -46 50264399;-180985844208703 -51 50264397;-106115352636309 -51 50264\
    395;6432866210561 -48 50264394;-5637633916117 -49 50264367;-19114739932833 -49 50264365;-1\
    1056711319397 -50 50264363;1706593825791 -49 50264362;-24055549374545 -51 50264361;-809681\
    0294049 -51 50264303;-2273377433217 -47 50264301;-18982157463953 -51 50264300;-42410405533\
    891 -51 50264299;-39159824659959 -50 50264298;-1969722593497 -48 50264297;-7848306730079 -\
    50 50264296;1908555908369 -51 50264295;8341287784955 -51 50264239;-32096198513397 -50 5026\
    4237;-1164261671701 -50 50264235;-2416677667 -45 50264234;-18367543803995 -50 50264233;-22\
    942678702577 -50 50264231;26788403946029 -51 50264207;-13650349731541 -49 50264205;-200493\
    53297389 -51 50264203;-2326877183597 -48 50264202;-20584266933561 -51 50264201;-1680414239\
    3699 -51 50264199;11017406916509 -51 50264143;-274637017497 -48 50264141;20151003401951 -5\
    1 50264140;17695497739011 -51 50264139;6466164645355 -50 50264138;-533825788295 -48 502641\
    37;-22851767636719 -51 50264136;-1766123637523 -48 50264135;146038348797 -50 50264111;-809\
    8646427429 -49 50264109;-2719162356543 -49 50264107;16086650810765 -51 50264106;1299050746\
    1103 -51 50264105;-15760932201467 -50 50264103;-4511484643709 -51 50263471;56646179991953 \
    -51 50263469;-12137062437079 -51 50263407;168541869348945 -51 50263405;-42813536372179 -5\
    1 50263404;-1525506182417 -51 50263403;-33712813828363 -50 50263215;-31195034549951 -51 50\
    263213;52343667630525 -51 50263211;-30151955879967 -50 50263210;177333109127 -45 50263205;\
    -2288775749783 -48 50263183;2022415249035 -49 50263181;131712232759551 -51 50263179;-47032\
    106139895 -50 50263178;-45969348941797 -51 50263177;21458715103463 -51 50263173;-75461254\
    5 -40 50263172;-7495514560135 -50 50263119;9274643943447 -50 50263117;35479904020817 -50 5\
    0263116;-77401479908803 -51 50263115;14758921045391 -50 50263114;-17259677219341 -50 50263\
    113;15311115740033 -51 50263112;-1319729262249 -48 50263111;-44739830822877 -51 50263109;-\
    16799032271673 -51 50263108;565387221093 -47 50263107;-9125766636437 -51 50263106;-8157951\
    640097 -51 50263055;13176954980643 -51 50263053;11720240761947 -50 50263051;-319860694774\
    1 -50 50263045;3913104395649 -50 50263044;13589280588159 -51 50263042;-1623548523653246900\
    803 -77 50262447;3839373288970094152301 -77 50262445;71015536837729587063 -75 50262383;-62\
    7295868983191050971 -75 50262381;-17099973013546353404785 -77 50262380;-609192646369579344\
    9701 -77 50262379;-4225670769654952485095 -76 50262191;-3273352320317527680079 -74 5026218\
    9;3450683825946666060995 -75 50262187;-2074776047550260955589 -77 50262186;179042534636259\
    5765087 -75 50262181;1688382698261069462525 -76 50262159;-68707355923397639753 -72 5026215\
    7;6867458044641177381641 -77 50262155;-14104647691615153827899 -77 50262154;-1983355706999\
    64682777 -73 50262153;-5004965309409486487321 -77 50262149;-350923740761481591795 -77 5026\
    2148;-112358181472352396083 -75 50262095;-6662103570260633512519 -76 50262093;-99593855755\
    50266519193 -77 50262092;-4044087226764918138713 -77 50262091;3067207776376181172625 -77 5\
    0262090;-131749307434308020853 -72 50262089;-16295689775778444659 -71 50262088;-1038275004\
    10141256753 -75 50262087;-14103886231551119101131 -77 50262085;1660784333727984232681 -77 \
    50262084;-123209108387094693241 -75 50262083;535320427283668061045 -77 50262082;-345452726\
    0513 -51 50066863;156131574188853 -51 50066861;710522655943 -47 50066831;47368413629735 -5\
    0 50066829;32263682689971 -51 50066828;1882507901587 -50 50066799;24083505939853 -50 50066\
    797;-6333072532097 -50 50066796;44920661797465 -51 50066795;-1169051172159 -49 50066767;-9\
    321036953769 -50 50066765;31761684217977 -51 50066764;-61437199186401 -51 50066763;1539179\
    6421991 -50 50066735;824723544687 -49 50066733;5414524908073 -51 50066732;-7349011541129 -\
    50 50066731;7238732526195 -50 50066671;-22532826332609 -51 50066669;-10598142875347 -49 50\
    066668;3782516836375 -50 50066667;53912209502323 -51 50066639;11919189433627 -50 50066637;\
    -4576281005297 -51 50066636;45897696107859 -51 50066635;-12859923457407 -51 50066607;-3124\
    6111367663 -50 50066605;-16107005174723 -50 50066604;-31657214693923 -51 50066603;-2058229\
    3517389 -51 50066602;-15391930423279 -51 50066601;-6240095899897 -50 50066599;-90018443955\
    7 -50 50066598;18710363747363 -50 50066597;4236883113997 -49 50066575;33038902564709 -51 5\
    0066573;36893537372077 -50 50066572;-3903317531225 -49 50066571;-1640162968083 -50 5006657\
    0;-2683146550429 -48 50066569;-1073255863431 -50 50066567;-197974821983 -48 50066566;28563\
    08480419 -49 50066565;-617853135999 -51 50066564;-14323999459625 -51 50066543;259435280234\
    97 -50 50066541;25921906862755 -51 50066540;-4896413749231 -49 50066539;1027913314845 -48 \
    50066538;-9463230238861 -50 50066537;-760069700077 -51 50066535;14284190153613 -51 5006653\
    4;-2832119263063 -50 50066533;1039541250251 -50 50066532;12925071991785 -51 50066531;12068\
    463644121 -51 50066511;35666845649315 -51 50066509;22471104974779 -51 50066508;-1408751414\
    8189 -51 50066507;-2199868880655 -50 50066506;-3330281348849 -49 50066505;-922592360149 -4\
    7 50066503;312397979463 -50 50066502;-2065906316705 -48 50066501;-1267472811945 -48 500665\
    00;1289489371753 -50 50066499;-8332002059941 -51 50066498;3629202479121 -50 50066447;59013\
    75514463 -51 50066445;-17563870786643 -50 50066444;-681097829107 -49 50066443;135037260896\
    63 -51 50066437;-2021162336209 -50 50066436;-7380830289537 -50 50066435;2728583861793 -51 \
    50066434;70743591582865 -51 50065839;212528333555325 -51 50065837;12730818958935 -51 50065\
    807;89562954895417 -50 50065805;-12415386749033 -51 50065804;7051072482863 -51 50065775;50\
    029637686911 -49 50065773;-2935580743421 -49 50065772;29858502763961 -50 50065771;11239574\
    13299 -46 50065743;55866065131837 -51 50065741;19220920644489 -49 50065740;42064735628579 \
    -51 50065739;43007858211713 -51 50065711;29953901908481 -50 50065709;20352653345869 -50 50\
    065708;22426019853599 -51 50065707;11017406916509 -51 50065647;-274637017497 -48 50065645;\
    20151003401951 -51 50065644;17695497739011 -51 50065643;65031360845793 -51 50065615;115088\
    89025625 -49 50065613;1904683617529 -50 50065612;92422390603463 -51 50065611;-401597732535\
    5 -49 50065583;-10266246703337 -46 50065581;-189376088620305 -51 50065580;-53581394306325 \
    -51 50065579;317804393321 -50 50065578;-26729934408609 -50 50065577;6466164645355 -50 5006\
    5575;-2933740154949 -51 50065574;15100318549477 -50 50065573;1327596801171 -47 50065551;21\
    05166467489 -51 50065549;68995435830521 -51 50065548;-50803560270741 -51 50065547;-4124589\
    2797109 -51 50065546;388486839411 -49 50065545;-533825788295 -48 50065543;9113721748187 -5\
    0 50065542;-257904084513 -43 50065541;1165389247345 -48 50065540;8982287544361 -50 5006551\
    9;41488253998143 -50 50065517;14066028541545 -49 50065516;10521058371665 -49 50065515;-193\
    69898848139 -51 50065514;-3190079978767 -48 50065513;-22851767636719 -51 50065511;-2641414\
    6121575 -51 50065510;-128377682165933 -51 50065509;4628084454775 -49 50065508;46271784861\
    7 -48 50065507;-8096810294049 -51 50065487;-20387988055387 -50 50065485;20585633131257 -5\
    1 50065484;-42410405533891 -51 50065483;31755777125077 -51 50065482;59366962486343 -51 500\
    65481;-1766123637523 -48 50065479;10245508754949 -51 50065478;378902024913 -48 50065477;47\
    72839500469 -50 50065476;-15952771760011 -51 50065475;1908555908369 -51 50065474;-28239665\
    7077712829641 -74 50059759;-2963074601601331690035 -77 50059695;-182216237762229183653 -7\
    7 50059663;-519280809601 -47 50059661;19875566616261 -51 50059660;2081921393079717329439 -\
    76 50059631;-2712670986465 -51 50059629;-2885000541275 -51 50059628;890396987637159132661 \
    -75 50059439;-688859074243595670071 -76 50059437;5059783680221467208273 -76 50059436;13900\
    05485603634254951 -76 50059435;204736780995404987111 -76 50059434;14335527141947445860079 \
    -77 50059429;6644452521624164254063 -77 50059407;-339944289171367430425 -75 50059405;-5760\
    785756798859972531 -75 50059404;-1809221049978747250271 -75 50059403;437908135646390623405\
    1 -76 50059402;-1553566920357661798701 -77 50059401;-1236599715429787654549 -74 50059397;2\
    5822934514180807923 -77 50059396;2660687796290674332301 -77 50059343;92712039692821134945\
    1 -75 50059341;-7400633138311552456839 -77 50059340;-119175783748171414745 -76 50059339;53\
    20013343649556748745 -77 50059338;-595042132654750162945 -74 50059337;12609101615322047418\
    67 -77 50059335;-1527539450257871215767 -77 50059333;-673243538768587414267 -76 50059332;-\
    3183051834718303655703 -76 50059330;-1056042383041846896785 -76 50059311;-632360141585 -4\
    6 50059309;18304358752143 -51 50059308;-2790509249639 -49 50059307;4155435039516545429111 \
    -77 50059306;-19175358203936779894183 -77 50059305;2312769621588343644773 -77 50059303;-94\
    73922226121 -51 50059302;4833389141184994276007 -76 50059301;-13125929524160243807907 -77 \
    50059300;-1830070611365119037717 -76 50059298;-4053457877211 -49 50059297;58586263675 -51 \
    50003375;3999391850063 -50 50003373;-4703861941559 -51 50003341;-1196039910813 -46 5000331\
    1;14013903986947 -49 50003309;-664068793135 -49 50003308;-9398592520537 -51 50003307;-6349\
    090049745 -51 50003279;13236658055283 -51 50003277;-362458466175 -47 50003276;297567367576\
    33 -51 50003275;2347968094333 -48 50003274;-8488256733187 -50 50003247;143161886319 -49 50\
    003245;1836832924659 -50 50003244;-22671452745929 -51 50003243;-2779970117973 -50 50003242\
    \x3b3815260576859 -50 50003241;20757050266471 -51 50003183;3806574530063 -51 50003181;3364\
    83840651 -49 50003180;4738681667835 -49 50003179;2461616922175 -51 50003178;446590174667 -\
    46 50003177;2274262842233 -51 50003175;26323375566273 -51 50003119;-3218785791933 -48 5000\
    3117;-6626080140451 -51 50003116;4687570022563 -49 50003115;-2640348690575 -51 50003114;-4\
    352453709563 -51 50003113;-7714908460285 -50 50003111;-17598928590129 -51 50003087;9936858\
    496359 -51 50003085;3999862596331 -50 50003084;-10346330082353 -51 50003083;-126139087212\
    7 -50 50003082;3032521711353 -51 50003081;-3406354401069 -50 50003079;11604819857847 -51 5\
    0003023;5477346050073 -51 50003021;-358634390449 -47 50003020;2812917133 -40 50003019;2035\
    0830225309 -51 50003018;-1761040924969 -49 50003017;509158561057 -47 50003015;-43520324640\
    77 -49 50002991;18457780544987 -51 50002989;-819461136829 -47 50002988;773805913193 -50 50\
    002987;8762762829203 -51 50002986;-2610924780021 -50 50002985;4076754956913 -51 50002983;-\
    5051271929993 -50 50002959;299076098253 -51 50002957;-504122943061 -50 50002956;7378355422\
    17 -50 50002955;-92594035841 -47 50002954;7597795891303 -51 50002953;-1848346205363 -50 50\
    002951;-11487646698455 -49 50002351;60918747694661 -51 50002349;-42147617233715 -51 500023\
    17;-19460803614061 -51 50002287;89257661702291 -51 50002285;-14351584906525 -50 50002284;3\
    711746544477 -50 50002283;21668378154829 -50 50002255;-233220170769 -44 50002253;595204989\
    61803 -51 50002252;22371315918997 -50 50002251;-3772443847491 -50 50002250;-1869255577476\
    1 -51 50002223;-16304551501905 -49 50002221;18698699779241 -51 50002220;-12924243726913 -5\
    0 50002219;-1326043724959 -48 50002218;6987747544701 -50 50002217;66349383552555 -51 50002\
    159;-18053098273343 -51 50002157;44663909375551 -51 50002156;43956272838683 -50 50002155;-\
    54107137869793 -51 50002154;-40563518559991 -51 50002153;-22960095205879 -50 50002151;3740\
    8024904011 -51 50002095;-28917293464991 -50 50002093;37838410913511 -51 50002092;-77162963\
    63981 -49 50002091;-198523226631 -48 50002090;4464175215345 -49 50002089;-9326576689259 -5\
    0 50002087;24322313901639 -50 50002063;-20968464907681 -50 50002061;16277148353527 -50 500\
    02060;-29841443833819 -51 50002059;5450565967521 -51 50002058;21334694715953 -51 50002057;\
    -13944679314961 -51 50002055;-8402355719589 -51 50001999;31435003275977 -51 50001997;-1177\
    8781139137 -51 50001996;1279945495793 -51 50001995;-6236959203987 -51 50001994;-1042396435\
    6705 -49 50001993;36468681362395 -51 50001991;40803091605553 -51 50001967;884201538473 -4\
    7 50001965;3637331992597 -48 50001964"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2048).take 273) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.rows.drop 0).take
        273 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 273 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 682
    (certificateNumeral% "142250974568103557847036837742429783319908967677318442507094932969568\
    7158993289429445266795907070374126704709376110513304562319914502740783460549526779281512\
    67486948003478409846781877635049718914056320342377136085359634280933503810072487482709")
    (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.take 409)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2048).take 273)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6765834724515 -51 50001963;2564012103\
    219 -51 50001962;8345739098799 -50 50001961;9528484488341 -50 50001959;-5313556889809 -47 \
    50001327;68530847583465 -50 50001325;8923663299469 -51 50001295;61460221312475 -50 5000129\
    3;17721630301699 -50 50001292;9010981451091 -50 50001263;92902652133563 -51 50001261;-3211\
    5639996503 -50 50001260;4850158683101 -49 50001259;-2516198893745 -50 50001231;15681550439\
    781 -49 50001229;49501994546655 -50 50001228;-3719354299111 -50 50001227;-10481673424231 -\
    50 50001226;-3021779719497 -50 50001199;1711786179619 -51 50001197;57218261064771 -50 5000\
    1196;-2553710898701 -46 50001195;22621322594921 -51 50001194;-3635708221551 -51 50001193;2\
    4505873510247 -50 50001135;-6100382618973 -47 50001133;14158278634581 -50 50001132;-294785\
    62466653 -50 50001131;17797563266877 -51 50001130;24061803735041 -51 50001129;-32328672175\
    67 -49 50001127;-3538968114591 -46 50001071;-16668762609491 -49 50001069;15913516366975 -5\
    1 50001068;-35960225149315 -51 50001067;-16329061924623 -51 50001066;-72967409516921 -51 5\
    0001065;-35847285094847 -50 50001063;37113456258875 -51 50001061;-34118517734125 -50 50001\
    039;-74759075107981 -51 50001037;71253257747961 -51 50001036;-32141470695721 -51 50001035;\
    -40662485735095 -51 50001034;-39262444345889 -51 50001033;-51333183922027 -51 50001031;708\
    21499145613 -51 50001029;1950340424855 -50 50001028;19643853266345 -51 50001007;5757460149\
    195 -49 50001005;554832340613 -49 50001004;25086518182171 -51 50001003;45492206990641 -51 \
    50001002;14080836648383 -51 50001001;15311115740033 -51 50000999;-25520700069953 -51 50000\
    997;1473116483513 -49 50000996;-2244261463281 -50 50000995;-13606814157277 -51 50000975;-8\
    475667803609 -50 50000973;-1085241212947 -48 50000972;-1146766259765 -46 50000971;24478740\
    172655 -51 50000970;590736922461 -47 50000969;-2412119430997 -47 50000967;-18353224029315 \
    -50 50000965;-31014083251307 -51 50000964;-458569187513 -51 50000963;-9125766636437 -51 50\
    000962;9134133711407 -51 50000911;46621711606041 -51 50000909;19903843672355 -50 50000908;\
    1329667652419 -50 50000907;676238201425 -49 50000906;834684800043 -51 50000905;-4426823898\
    709 -51 50000903;-9465340100341 -50 50000901;5388280954577 -50 50000900;14829211582181 -5\
    1 50000899;9827992073827 -51 50000898;-1169208018826432416075 -75 50000303;662811097152005\
    6815151 -75 50000301;-16443497166557 -50 50000271;9047146748511648192225 -77 50000269;2298\
    1634837859 -50 50000268;12344081221759439937349 -77 50000239;-904025505075576010783 -77 50\
    000237;-18712160038069780642943 -77 50000236;-4863063125730426573657 -77 50000235;66122664\
    71290671886481 -76 50000207;6319377676323694739425 -77 50000205;49011421862176119075951 -7\
    7 50000204;823338245098312896245 -74 50000203;-4174224168553222061217 -77 50000202;-326708\
    7884841851896409 -77 50000175;191717236546144042499 -71 50000173;7941152588971249678195 -7\
    7 50000172;7796904833806134220589 -77 50000171;2592297917901124700309 -75 50000170;-134290\
    009884079747199 -77 50000169;393732126895332747891 -75 50000111;-4425479027903904770401 -7\
    7 50000109;-409407643887621418567 -73 50000108;-6575635457389293448987 -76 50000107;-10979\
    545284095626686859 -77 50000106;-5398571410829056162261 -77 50000105;80465254933933918641\
    1 -76 50000103;-366503208403001755441 -76 50000047;-42165214606303944379591 -77 50000045;6\
    956783108153911136187 -76 50000044;-4523428638961075760765 -75 50000043;-21922879616121713\
    94761 -75 50000042;-273928833936796765627 -71 50000041;-1364897962639600246135 -74 5000003\
    9;891397603280809782111 -75 50000037;-982243008283378964527 -76 50000015;42502310567846165\
    49417 -77 50000013;8445546887961777793823 -76 50000012;-5788067068331608626839 -76 5000001\
    1;-1791382372057611431323 -74 50000010;-3843349708953574506913 -76 50000009;-1148313448246\
    8134255155 -77 50000007;-8268794095609665077017 -77 50000005;4022786080714482729997 -77 50\
    000004;18050983452425 -51 49999983;7002313190825613663889 -77 49999981;10414113588121 -49 \
    49999980;3368550299022663932811 -77 49999979;2383588277249298443051 -75 49999978;185087768\
    9530988917845 -77 49999977;-16295689775778444659 -71 49999975;-1058210762280813039069 -75 \
    49999973;4653641178195722038613 -77 49999972;-873293766015 -47 49999971;268512362684894009\
    631 -76 49999951;-2713441232158544642369 -77 49999949;-2797929506889425278283 -77 49999948\
    \x3b3515181908242356463 -74 49999947;4103857866903792027767 -77 49999946;63188779650437427\
    64167 -77 49999945;-3716191713959476811807 -77 49999943;-6442934005606874895703 -77 499999\
    41;192647382894209052389 -75 49999940;45524571651435297415 -75 49999939;535320427283668061\
    045 -77 49999938;-1949837386455 -48 49999279;11298928771875 -50 49999277;-701856288213 -5\
    1 49999245;-45566830926043 -51 49999215;12857925725249 -49 49999213;-3095545113995 -48 499\
    99212;4096394046937 -51 49999211;6262897614549 -51 49999183;2119191012005 -51 49999181;170\
    30678965571 -51 49999180;33533135909251 -51 49999179;-10822696512609 -50 49999178;44513282\
    863149 -51 49999151;10970141507817 -51 49999149;24008490106619 -51 49999148;3099810828109 \
    -50 49999147;21476673318873 -51 49999146;20722350155049 -51 49999145;9601157648717 -51 499\
    99087;15813579640209 -50 49999085;1050596530987 -49 49999084;18712071462917 -51 49999083;-\
    18864680922461 -50 49999082;17588720938697 -51 49999081;18144072035793 -51 49999079;-88068\
    04516749 -50 49999023;456341145595 -49 49999021;1316282061581 -50 49999020;-1017017785228\
    7 -51 49999019;-4448964550439 -50 49999018;-749391693717 -51 49999017;156886330535 -49 499\
    99015;11476215807255 -51 49998991;-15113997776999 -51 49998989;-69301510757 -47 49998988;-\
    14781021718403 -51 49998987;-7824209729565 -50 49998986;10161104272899 -50 49998985;-95536\
    02909763 -51 49998983;-6160439218785 -48 49998895;2041752742325 -47 49998893;-223648377091\
    81 -51 49998892;-24836266490521 -51 49998891;-713424499753 -48 49998890;-21558594442687 -5\
    1 49998889;4928201956241 -48 49998887;-7381232501667 -51 49998863;-11511586250495 -50 4999\
    8861;15145664533543 -51 49998860;-23196010397953 -51 49998859;-26664471622487 -51 49998858\
    \x3b11518184592549 -50 49998857;-25050679990705 -51 49998855;-75265953410713 -51 49998255;\
    105837755202521 -51 49998253;-13542474370533 -49 49998221;81590615847477 -51 49998191;-105\
    38747337931 -48 49998189;-3524116269307 -51 49998188;61273789869279 -51 49998187;149302179\
    348037 -51 49998159;-86346844400343 -51 49998157;1259112796335 -46 49998156;2436520855516\
    7 -49 49998155;34421374866825 -50 49998154;-4557142243681 -48 49998127;21736236244419 -51 \
    49998125;-23860969506293 -51 49998124;-9085531535023 -49 49998123;36603889885875 -51 49998\
    122;-22923772435441 -51 49998121;1633126199119 -50 49998063;93096858384511 -50 49998061;-2\
    2399689332999 -51 49998060;5661461562991 -51 49998059;-457338271169 -47 49998058;-24631226\
    733339 -51 49998057;61661537093481 -50 49998055;-12650828190817 -48 49997999;502283446666\
    5 -49 49997997;-15307201399721 -49 49997996;-1151552328257 -48 49997995;28573861307331 -5\
    1 49997994;-48499221577725 -50 49997993;29956300977959 -51 49997991;-27989348478571 -51 49\
    997967;-2180073309251 -50 49997965;-18071847448783 -51 49997964;-20010618464515 -51 499979\
    63;30076943450887 -51 49997962;-57311565051595 -51 49997961;39712887084769 -51 49997959;-5\
    117052082751 -47 49997871;41571753871113 -51 49997869;-45367852799471 -51 49997868;-286050\
    2751557 -50 49997867;52100140246941 -51 49997866;-32061402306995 -50 49997865;160720036306\
    17 -50 49997863;-37122037585987 -51 49997231;15374095602743 -51 49997229;28148547447669 -5\
    1 49997167;-80225899869 -48 49997165;5913892993905 -51 49997164;7318436681767 -51 49997163\
    \x3b-38330115349313 -51 49996975;21885833973715 -51 49996973;21282815897893 -51 49996972;-\
    23226287440343 -51 49996971;2141938583105 -50 49996970;4808696214421 -51 49996965;-2769554\
    5793685 -51 49996943;-8150051191061 -50 49996941;-22223505108585 -51 49996940;766406629683\
    5 -49 49996939;-36080991424379 -51 49996938;-8556880832967 -51 49996937;-14558355105593 -5\
    0 49996933;-1316226143087 -49 49996932;13065411990845 -51 49996911;4851220375873 -51 49996\
    909;39231876967313 -51 49996908;361640674933 -50 49996907;26996989460813 -51 49996906;1072\
    625990803 -51 49996905;12154627668087 -51 49996901;1092607089877 -49 49996900;237885676340\
    5 -51 49996899;-35529028142843 -51 49996815;23488450552837 -51 49996813;-12013705191421 -5\
    1 49996811;-2393583805709 -50 49996805;-6169708386495 -50 49996804;20958612199683 -51 4999\
    6803;-12546496008875 -49 49996207;91482487172103 -51 49996205;-27015410716013 -51 49996143\
    \x3b-61780731200695 -51 49996141;-38541138590793 -51 49996140;27766815276087 -50 49996139;\
    -273629264737353 -51 49995951;-43222639604167 -51 49995949;-81691270019709 -50 49995948;-1\
    41450661376785 -51 49995947;10679617785039 -49 49995946;-1236065210317 -50 49995941;-17831\
    606354429 -50 49995919;966133254781 -45 49995917;-144444495350895 -51 49995916;-4571882431\
    2629 -51 49995915;-78077028244839 -50 49995914;-54181012621717 -51 49995913;-2344165023336\
    5 -50 49995909;1512817079281 -49 49995908;-4387432517395 -48 49995887;223812285374371 -51 \
    49995885;17184955080261 -49 49995884;-46488698405105 -50 49995883;124078992387821 -51 4999\
    5882;19859543230903 -49 49995881;6786176248087 -50 49995877;15923675382957 -51 49995876;52\
    083342805811 -50 49995875;58586263675 -51 49995183;3999391850063 -50 49995181;-47038619415\
    59 -51 49995149;-1196039910813 -46 49995119;14013903986947 -49 49995117;-664068793135 -49 \
    49995116;-9398592520537 -51 49995115;-6349090049745 -51 49995087;13236658055283 -51 499950\
    85;-362458466175 -47 49995084;29756736757633 -51 49995083;2347968094333 -48 49995082;-8488\
    256733187 -50 49995055;143161886319 -49 49995053;1836832924659 -50 49995052;-2267145274592\
    9 -51 49995051;-2779970117973 -50 49995050;3815260576859 -50 49995049;20757050266471 -51 4\
    9994991;3806574530063 -51 49994989;336483840651 -49 49994988;4738681667835 -49 49994987;24\
    61616922175 -51 49994986;446590174667 -46 49994985;2274262842233 -51 49994983;263233755662\
    73 -51 49994927;-3218785791933 -48 49994925;-6626080140451 -51 49994924;4687570022563 -49 \
    49994923;-2640348690575 -51 49994922;-4352453709563 -51 49994921;-7714908460285 -50 499949\
    19;-17598928590129 -51 49994895;9936858496359 -51 49994893;3999862596331 -50 49994892;-103\
    46330082353 -51 49994891;-1261390872127 -50 49994890;3032521711353 -51 49994889;-340635440\
    1069 -50 49994887;11604819857847 -51 49994831;5477346050073 -51 49994829;-358634390449 -4\
    7 49994828;2812917133 -40 49994827;20350830225309 -51 49994826;-1761040924969 -49 49994825\
    \x3b509158561057 -47 49994823;-4352032464077 -49 49994799;18457780544987 -51 49994797;-819\
    461136829 -47 49994796;773805913193 -50 49994795;8762762829203 -51 49994794;-261092478002\
    1 -50 49994793;4076754956913 -51 49994791;-5051271929993 -50 49994767;299076098253 -51 499\
    94765;-504122943061 -50 49994764;737835542217 -50 49994763;-92594035841 -47 49994762;75977\
    95891303 -51 49994761;-1848346205363 -50 49994759;-16920111136025810147473 -77 49994223;-2\
    616764527934869629571 -77 49994159;60918747694661 -51 49994157;2569172980271656200655 -76 \
    49994127;-42147617233715 -51 49994125;439820845267506445867 -74 49994095;89257661702291 -5\
    1 49994093;-14351584906525 -50 49994092;3711746544477 -50 49994091;1383118022796245039751 \
    -76 49994063;698435829389080488139 -74 49994061;6355575485283451925679 -76 49994060;815324\
    9038003561437699 -77 49994059;796582676244369150633 -75 49994058;96377264470274505003 -71 \
    49994031;-8361465412362247886641 -77 49994029;7601081920104695487589 -77 49994028;35878670\
    27390880261253 -76 49994027;10211232788503696686309 -76 49994026;-227789155434021459975 -7\
    4 49994025;18655736364081560497977 -77 49993967;671886209725638673487 -74 49993965;3344734\
    632956858305505 -77 49993964;3909693641327425148775 -76 49993963;22479425142437683125 -77 \
    49993962;1011761563402771851071 -77 49993961;-4790843785774567227325 -77 49993959;52551074\
    88457735113629 -77 49993903;1722836061739006335725 -77 49993901;3598355905567804734985 -7\
    5 49993900;5756150023878842597223 -77 49993899;-14695645036085104677865 -77 49993898;18194\
    865622406316182077 -77 49993897;10060665463518732975801 -77 49993895;246802707185688762289\
    5 -76 49993893;3981455208048639403481 -76 49993871;515380385754586753185 -76 49993869;4033\
    091968487718226763 -77 49993868;1065613528362277903185 -76 49993867;4270841907143452050143\
    5 -77 49993866;-993344334928257167291 -74 49993865;233107013628352372181 -73 49993863;1499\
    296075329851016591 -73 49993861;-6723923929779208663173 -77 49993860;-90120780951851003641\
    91 -77 49993807;3427924501858803718609 -77 49993805;2690841805771895018263 -77 49993804;27\
    85130795212251282123 -77 49993803;5909576665306890012763 -77 49993802;3532704449811973697\
    3 -76 49993801;-2152729775796183964751 -76 49993799;3402785466355977821635 -77 49993797;-1\
    112872590396894807275 -74 49993796;-6189958928924624048243 -77 49993794;125694018115933499\
    67115 -77 49993775;884201538473 -47 49993773;3637331992597 -48 49993772;6765834724515 -51 \
    49993771;11729177694780584957997 -77 49993770;1178503698399218012885 -75 49993769;41514399\
    2097305125229 -75 49993767;8956638334479744856895 -77 49993765;3387613554069760129891 -77 \
    49993764;191034144549337604003 -73 49993762;-21697220250167 -49 49993135;1257020403085 -4\
    9 49993133;-49654939634867 -51 49993101;30159025339261 -51 49993071;-18805684827117 -51 49\
    993069;-12507842579305 -51 49993068;20926140914821 -51 49993067;-2638583280407 -51 4999287\
    9;-41445445197721 -51 49992877;-727092200483 -49 49992876;-20986473774315 -51 49992875;363\
    49784872811 -51 49992874;-10481673424231 -50 49992869;-9818499112085 -49 49992847;-6839636\
    5086767 -51 49992845;-21782970008851 -51 49992844;-57256931602049 -51 49992843;-3425131788\
    515 -49 49992842;-1197572675737 -48 49992841;22621322594921 -51 49992837;-3635708221551 -5\
    1 49992836;50395961983487 -51 49992783;-26762084100363 -49 49992781;-20371686119859 -51 49\
    992780;-18252165336983 -51 49992779;-24385071488225 -50 49992778;-1505135074409 -47 499927\
    77;-3504509599745 -48 49992775;17797563266877 -51 49992773;24061803735041 -51 49992772;-32\
    32867217567 -49 49992770;1430523621537 -51 49992719;-6455043222491 -51 49992717;-131050849\
    45803 -51 49992716;2453238433437 -50 49992715;676238201425 -49 49992709;834684800043 -51 4\
    9992708;-4426823898709 -51 49992706;15545251176211226053253 -77 49992175;-6815527634524358\
    67671 -76 49992111;9302475015819897810511 -77 49992109;882785149024492762615 -77 49992079;\
    -451805896475499978025 -74 49992077;8039996817330267101203 -77 49992047;-58962867503553225\
    86693 -76 49992045;4270510661629849540473 -76 49992044;307215834491341719011 -75 49992043;\
    -7000557422966794595597 -77 49991855;-29149343180884189927993 -77 49991853;137389176547513\
    71789197 -76 49991852;-9501488856367593577765 -76 49991851;-404374606108312094753 -77 4999\
    1850;-1789348379880254215 -69 49991845;7186862425504319829577 -75 49991823;-18093893906051\
    15737755 -76 49991821;-10337517377222607081847 -77 49991820;8042302418537389478051 -74 499\
    91819;-6381938220185444268263 -77 49991818;401598937764833170511 -77 49991817;104286371040\
    40590688863 -77 49991813;408357059978954307887 -73 49991812;1556792542253025077207 -74 499\
    91759;696579904477499716561 -74 49991757;2805017813392024329937 -76 49991756;3932287065191\
    447532021 -75 49991755;-4348181178552668423327 -76 49991754;3038167321236604995831 -76 499\
    91753;2727800050555849330893 -76 49991751;-17687294847943647554703 -77 49991749;8412617586\
    816385535197 -76 49991748;8393756323809299755537 -76 49991746;-76357469245 -46 49935791;66\
    97172347009 -47 49935789;710522655943 -47 49935727;63858914631033 -51 49935725;-8584039824\
    635 -49 49935724;32263682689971 -51 49935723;6716399054079 -51 49935695;129890833141 -44 4\
    9935693;-14783725161335 -50 49935691"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2321).take 171) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.rows.drop
        273).take 171 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 273 171 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 667
    (certificateNumeral% "119143985110015468362225746145109361552962929423474623192421292691216\
    0604323887850915781687402047476056902509581228158318557046471232154615193105002973825818\
    6275480715763158661003268543667589914777036727495726840830566630857512960118301775370444\
    3843256005248127191100999443561795139486862284225172632595180032")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 409).take 496)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2321).take 171)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12598777603507 -50 49935663;228876790\
    57859 -51 49935661;-20859158579193 -51 49935659;14272162080319 -50 49935567;4188823290439 \
    -48 49935565;14690847628319 -49 49935563;-4665363516957 -50 49935535;-66606463912431 -51 4\
    9935533;-12547251877143 -51 49935531;-14650225167379 -50 49935530;-19501302902569 -51 4993\
    5529;-8422865558183 -51 49935526;3717002664955 -49 49935525;8108420483291 -50 49935503;165\
    69876067085 -51 49935501;-5450204450791 -49 49935499;3896613148639 -51 49935498;-162332247\
    95695 -51 49935497;553747912085 -49 49935494;-1840309992595 -51 49935493;-4629793231083 -5\
    1 49935492;-14323999459625 -51 49935439;33644105786803 -50 49935437;-26435205487813 -51 49\
    935436;25921906862755 -51 49935435;7538205687585 -50 49935434;-6767993019305 -51 49935433;\
    752197058057 -47 49935430;-3749733366875 -49 49935429;-47024048001 -51 49935428;1542480589\
    213 -49 49935427;12925071991785 -51 49935426;-3068006568891 -50 49935375;2570383699163 -5\
    1 49935373;-12714652084431 -50 49935371;2037256965221 -48 49935365;-6506616432793 -51 4993\
    5364;-7178009186419 -51 49935362;47674325362945 -51 49934767;72995191201803 -50 49934765;1\
    2730818958935 -51 49934703;110733656134941 -50 49934701;22591688333175 -51 49934700;-12415\
    386749033 -51 49934699;27625349440613 -51 49934671;120058462158631 -51 49934669;1212769415\
    49937 -51 49934667;4054863566421 -49 49934639;57254601371563 -50 49934637;41590339921363 -\
    50 49934635;64739284148199 -51 49934543;9803767726527 -48 49934541;107108407264693 -51 499\
    34539;2711084352925 -49 49934511;-147534050298081 -51 49934509;-136842130290321 -51 499345\
    07;395138078665 -50 49934506;-17422425674221 -50 49934505;-9510195482857 -50 49934502;-106\
    31146292767 -50 49934501;10948021120801 -49 49934479;78564126198821 -51 49934477;201526490\
    99287 -50 49934475;-4510805189119 -51 49934474;22138214291205 -51 49934473;5236936035271 -\
    51 49934470;-18212455234623 -49 49934469;33378663353305 -51 49934468;8982287544361 -50 499\
    34415;9821821352123 -48 49934413;40826012040935 -50 49934412;14066028541545 -49 49934411;1\
    4567808920523 -49 49934410;25325232524953 -50 49934409;3838306759077 -49 49934406;-4702681\
    6646711 -51 49934405;21907898784007 -50 49934404;-256158299853 -51 49934403;462717848617 -\
    48 49934402;-10867411537407 -51 49928623;-4004003308413 -51 49928591;-15309658526785 -51 4\
    9928589;-5035049143535 -50 49928588;-3613741852439 -51 49928557;-13870384220263 -51 499285\
    56;603541730539 -46 49928527;-25927721035 -48 49928525;522463257719 -48 49928524;157406121\
    4103 -50 49928523;7562658808807 -49 49928522;4466528885363 -51 49928495;43640267588459 -5\
    1 49928492;-3540301173085 -50 49928491;-38139671454535 -51 49928490;729852424799 -50 49928\
    399;-23624928635545 -51 49928397;2717680606295 -51 49928396;2542002661237 -50 49928395;759\
    57234457 -46 49928394;-5387753584427 -48 49928393;-4219921616799 -49 49928390;655904404107\
    5 -49 49928367;26924030723265 -51 49928365;14185183381443 -51 49928364;6938385793043 -51 4\
    9928363;41086951818735 -51 49928362;2504811718725 -49 49928361;-31366867968869 -51 4992835\
    8;22519177036409 -50 49928357;-9896069629455 -51 49928335;-17928879360263 -51 49928332;107\
    8102205925 -51 49928331;9156823923077 -51 49928330;8984256727441 -51 49928326;-30462804525\
    273 -51 49928325;1455438432337 -50 49928269;3294776401461 -49 49928268;8447219187303 -50 4\
    9928266;-28754601495819 -51 49928265;1128829589 -46 49928262;8597692989019 -50 49928261;26\
    52062061365 -51 49928260;4730776663065 -49 49928239;-3256101258727 -51 49928237;3197590519\
    763 -49 49928236;6688020537797 -51 49928235;-25321136824075 -51 49928234;2684777527015 -5\
    0 49928233;-27844079296635 -51 49928230;-7441579312775 -49 49928229;2054629378315 -49 4992\
    8228;73713625857 -44 49928226;-5558138961281 -50 49928225;-1949837386455 -48 49927599;1129\
    8928771875 -50 49927597;-701856288213 -51 49927565;-45566830926043 -51 49927535;1285792572\
    5249 -49 49927533;-3095545113995 -48 49927532;4096394046937 -51 49927531;-8806804516749 -5\
    0 49927503;456341145595 -49 49927501;1316282061581 -50 49927500;-10170177852287 -51 499274\
    99;11476215807255 -51 49927471;-15113997776999 -51 49927469;-69301510757 -47 49927468;-147\
    81021718403 -51 49927467;-6160439218785 -48 49927375;2041752742325 -47 49927373;-223648377\
    09181 -51 49927372;-24836266490521 -51 49927371;6262897614549 -51 49927343;2119191012005 -\
    51 49927341;17030678965571 -51 49927340;33533135909251 -51 49927339;-4448964550439 -50 499\
    27338;-7824209729565 -50 49927337;-713424499753 -48 49927334;-10822696512609 -50 49927333;\
    44513282863149 -51 49927311;10970141507817 -51 49927309;24008490106619 -51 49927308;309981\
    0828109 -50 49927307;-749391693717 -51 49927306;10161104272899 -50 49927305;-2155859444268\
    7 -51 49927302;21476673318873 -51 49927301;20722350155049 -51 49927300;9601157648717 -51 4\
    9927247;15813579640209 -50 49927245;1050596530987 -49 49927244;18712071462917 -51 49927243\
    \x3b156886330535 -49 49927242;-9553602909763 -51 49927241;4928201956241 -48 49927238;-1886\
    4680922461 -50 49927237;17588720938697 -51 49927236;18144072035793 -51 49927234;-738123250\
    1667 -51 49927183;-11511586250495 -50 49927181;15145664533543 -51 49927180;-2319601039795\
    3 -51 49927179;-26664471622487 -51 49927173;11518184592549 -50 49927172;-25050679990705 -5\
    1 49927170;-75265953410713 -51 49926575;105837755202521 -51 49926573;-13542474370533 -49 4\
    9926541;81590615847477 -51 49926511;-10538747337931 -48 49926509;-3524116269307 -51 499265\
    08;61273789869279 -51 49926507;-12650828190817 -48 49926479;5022834466665 -49 49926477;-15\
    307201399721 -49 49926476;-1151552328257 -48 49926475;-27989348478571 -51 49926447;-218007\
    3309251 -50 49926445;-18071847448783 -51 49926444;-20010618464515 -51 49926443;-5117052082\
    751 -47 49926351;41571753871113 -51 49926349;-45367852799471 -51 49926348;-2860502751557 -\
    50 49926347;149302179348037 -51 49926319;-86346844400343 -51 49926317;1259112796335 -46 49\
    926316;24365208555167 -49 49926315;28573861307331 -51 49926314;30076943450887 -51 49926313\
    \x3b52100140246941 -51 49926310;34421374866825 -50 49926309;-4557142243681 -48 49926287;21\
    736236244419 -51 49926285;-23860969506293 -51 49926284;-9085531535023 -49 49926283;-484992\
    21577725 -50 49926282;-57311565051595 -51 49926281;-32061402306995 -50 49926278;3660388988\
    5875 -51 49926277;-22923772435441 -51 49926276;1633126199119 -50 49926223;93096858384511 -\
    50 49926221;-22399689332999 -51 49926220;5661461562991 -51 49926219;29956300977959 -51 499\
    26218;39712887084769 -51 49926217;16072003630617 -50 49926214;-457338271169 -47 49926213;-\
    24631226733339 -51 49926212;61661537093481 -50 49926210;10683164337343 -51 49924527;-27613\
    7256989 -51 49924463;11241325161987 -50 49924461;-40682241217999 -51 49924460;-12352461942\
    411 -49 49924459;-3312164037803 -49 49924271;55595898755345 -51 49924269;10589968673065 -4\
    9 49924267;-5622508554339 -50 49924266;-20499960988485 -51 49924261;-6552957114629 -51 499\
    24239;-45505027617167 -50 49924235;2075840861145 -47 49924234;-27772384701703 -51 49924229\
    \x3b13869198535153 -51 49924143;41908163603965 -51 49924141;-71400086384805 -51 49924139;3\
    6199071215909 -50 49924138;-5794025227015 -51 49924137;37917081047397 -51 49924134;2775464\
    6958955 -50 49924133;13155068074427 -51 49924132;767554325639 -50 49924129;6283455407433 -\
    51 49870255;75387433562637 -51 49870253;8923663299469 -51 49870191;1808466404243 -45 49870\
    189;-4454950520761 -50 49870188;17721630301699 -50 49870187;-8412297325177 -51 49870159;52\
    802182588001 -51 49870157;38321977347633 -51 49870155;4720857244607 -51 49870127;312074785\
    83019 -51 49870125;776888125963 -51 49870123;-9950717298023 -49 49869999;15889448480831 -5\
    1 49869997;4747769310837 -51 49869995;1906266240625 -49 49869994;-3852843946137 -50 498699\
    93;25764137274747 -51 49869989;-21417249705247 -51 49869967;-21974031710377 -50 49869965;2\
    87192830449 -45 49869963;460133018527 -49 49869962;4071871500451 -49 49869961;246813920210\
    75 -50 49869957;2723063670935 -50 49869956;19643853266345 -51 49869903;-378571049931 -48 4\
    9869901;-2933488087009 -50 49869900;554832340613 -49 49869899;8764338929635 -50 49869898;1\
    5400479557479 -50 49869897;-8743658652853 -50 49869893;-4161292522791 -50 49869892;-950476\
    4725001 -51 49869891;-2244261463281 -50 49869890;15861561729967 -51 49869839;3989979984788\
    9 -51 49869837;27225149204583 -51 49869835;-783341644075 -47 49869829;92198534933 -46 4986\
    9828;11067923067849 -51 49869826;13384376632955 -49 49869231;287870611557591 -51 49869229;\
    -14404075762683 -51 49869167;152066121679559 -50 49869165;-36631720374539 -51 49869164;372\
    13252299229 -50 49869163;6329622798485 -51 49869135;93392265083233 -48 49869133;-856940137\
    43255 -51 49869131;27327794601817 -51 49869103;511480807297239 -51 49869101;-4192013661733\
    9 -50 49869099;7090062154261 -48 49869098;-9119604924031 -50 49869097;-15816922063113 -51 \
    49868975;77690605244143 -49 49868973;329941479934467 -51 49868971;-177678923184563 -51 498\
    68970;11368037106777 -49 49868969;-53586229269611 -51 49868965;883306088409 -48 49868943;3\
    5110523549197 -48 49868941;13715052089425 -46 49868939;272927485271057 -51 49868938;341736\
    94697751 -49 49868937;328611431293087 -51 49868933;74121097090755 -50 49868932;-1143405090\
    5397 -50 49868879;61312103958053 -48 49868877;-117743395269273 -50 49868876;3554172813949\
    5 -51 49868875;-88321548241789 -49 49868874;125109656179673 -50 49868873;-157895377012069 \
    -51 49868869;207152466560265 -50 49868868;6219527906653 -50 49868867;64112635717675 -51 49\
    868866;-37122037585987 -51 49862063;15374095602743 -51 49862061;-11750752134289 -50 498620\
    29;28148547447669 -51 49861999;11429848534813 -50 49861997;5913892993905 -51 49861996;7318\
    436681767 -51 49861995;-30707618601069 -51 49861967;6989455001373 -50 49861965;-1447532288\
    1441 -51 49861964;-2838502746643 -50 49861963;-17124667200913 -51 49861935;-200315193845 -\
    50 49861933;-10447797270499 -50 49861932;15677908257493 -51 49861931;-1905624187061 -49 49\
    861807;7906923970969 -51 49861805;-17549281947057 -51 49861804;17879069389667 -50 49861803\
    \x3b2141938583105 -50 49861802;-10371957977713 -51 49861801;4808696214421 -51 49861797;-26\
    42719648193 -49 49861775;-248429249913 -45 49861773;14978356929847 -51 49861772;-132791056\
    7587 -51 49861771;-12854516723333 -50 49861770;-8556880832967 -51 49861769;-1455835510559\
    3 -50 49861765;-1316226143087 -49 49861764;13065411990845 -51 49861711;4851220375873 -51 4\
    9861709;361640674933 -50 49861708;39231876967313 -51 49861707;26996989460813 -51 49861706;\
    1072625990803 -51 49861705;12154627668087 -51 49861701;1092607089877 -49 49861700;23788567\
    63405 -51 49861698;-35529028142843 -51 49861647;23488450552837 -51 49861645;-66749010517 -\
    50 49861644;-11880207170387 -51 49861643;-2393583805709 -50 49861637;-6169708386495 -50 49\
    861636;20958612199683 -51 49861634;-32778274653403 -50 49860972;27766815276087 -50 4986097\
    1;-99152525694145 -50 49860940;-106760280851967 -51 49860939;-254048223507367 -51 49860783\
    \x3b-56679454548865 -51 49860780;-5781334579803 -47 49860779;10679617785039 -49 49860778;5\
    9040470601735 -51 49860777;-1236065210317 -50 49860773;-53060038340263 -51 49860748;-21467\
    298306169 -50 49860747;-215194527091413 -51 49860746;-101064313088447 -51 49860741;1512817\
    079281 -49 49860740;-117559632017227 -51 49860687;223812285374371 -51 49860685;-7158169042\
    2855 -50 49860684;5588703812401 -47 49860683;4388977909929 -47 49860682;45035439574201 -5\
    0 49860681;2168341274209 -50 49860677;86991873636697 -51 49860676;195649172783725 -51 4986\
    0674;2941426910341 -48 49804719;19730166907783 -49 49804717;34979125536269 -51 49804655;38\
    230895621147 -49 49804653;-17619753343305 -51 49804652;38642759742295 -50 49804651;1587370\
    3590753 -51 49804623;30434812324619 -51 49804621;23122936833507 -50 49804619;-111536289327\
    1 -51 49804527;13587377026583 -49 49804525;2754960725695 -49 49804524;4057059077175 -48 49\
    804523;34290145042479 -51 49804495;-3795566736213 -50 49804493;-74016197273941 -51 4980449\
    1;658473513857 -48 49804463;-23628386513325 -50 49804461;-49177437404917 -51 49804459;-259\
    1449689127 -49 49804458;-19171393005021 -51 49804455;-1626376973289 -49 49804454;238812650\
    33399 -50 49804453;11798720345441 -49 49804431;23123821206719 -51 49804429;29834840757059 \
    -51 49804427;-1676465253435 -51 49804426;17265564786383 -51 49804423;-3120646713227 -50 49\
    804422;-34959120491 -47 49804421;-11624697701399 -51 49804420;-24054631123333 -51 49804367\
    \x3b12082938047981 -49 49804365;2452309718133 -50 49804364;8948356420183 -51 49804363;1127\
    613557813 -49 49804362;20540369250933 -51 49804360;2482016676591 -49 49804359;-14520743190\
    77 -48 49804358;-5080781905135 -50 49804357;-5135185366995 -51 49804356;-100626594463 -47 \
    49804355;12786808274853 -51 49804354;2546240411647 -50 49804303;3361671545603 -51 49804301\
    \x3b847305032443 -47 49804299;-2222764634547 -51 49804293;-435088642169 -50 49804292;49908\
    46879615 -50 49804290;8031776195927 -51 49803599;168649605992279 -51 49803597;842749623190\
    51 -50 49803594;18951788136083 -50 49803503;73600716458011 -50 49803501;-747181395277 -51 \
    49803500;7501317436299 -49 49803499;22129548503005 -47 49803498;-14829134394695 -48 498034\
    96;56619382279681 -51 49803495;15648138945075 -50 49803471;46627599933895 -51 49803466;155\
    75381105029 -50 49803463;-1895235290845 -50 49803407;10069103009045 -51 49803405;-10394827\
    189609 -49 49803403;59158541023551 -51 49803402;161029107248429 -51 49803399;-301979101346\
    97 -51 49803398;34812270636475 -51 49803397;112839633839143 -51 49803396;9517134044505 -5\
    0 49803343;86684523736517 -50 49803338;-32332725291341 -50 49803336;71795519214295 -51 498\
    03335;10448364998355 -49 49803334;-1206158042231 -48 49803332;-9221127118631 -50 49803331;\
    -208172174487 -50 49803330;-8956912933411 -49 49796527;15502445746655 -50 49796525;-239044\
    62295455 -50 49796493;-18117142890065 -50 49796463;95334804009357 -51 49796461;-1930792400\
    7163 -50 49796460;-6884529001657 -51 49796459;-37796865175013 -51 49796431;6502642928601 -\
    49 49796429;534291043107 -48 49796428;-43218191810375 -51 49796427;-23816734891147 -51 497\
    96335;8142004000231 -49 49796333;-17216600149667 -51 49796332;2554018647795 -50 49796331;2\
    0342288053659 -51 49796303;-10176791831187 -50 49796301;6759206507541 -50 49796300;-844764\
    9486737 -51 49796299;26575385402825 -51 49796271;9554698036599 -50 49796269;-708828621751 \
    -51 49796268;71515957477931 -51 49796267;-11669712608933 -51 49796266;168544757099 -49 497\
    96263;-2355537795749 -49 49796262;31085972878079 -51 49796261;-6361208349117 -51 49796239;\
    -37622317787047 -51 49796237;-13328810285681 -51 49796236;-29823173035533 -51 49796235"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 905).take 426) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.rows).drop
        393).take 426 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 393 426
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2492).take 232) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.rows).drop
        444).take 232 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 444 232
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 658
    (certificateNumeral% "101123345644267280782662837560354847087301128973094723837265658742649\
    3555914582266117956973307938325066540021013783277310261933592754513995781088653101437353\
    0015056868737666339613602966017588710610513690912267273742711582283618021985263501123136\
    0400751780096244040485802131290352171264682")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 905).take 426)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2492).take 232)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "830159708067 -49 49796234;-2155651607\
    733 -49 49796231;4736466355123 -49 49796230;-6528294727307 -49 49796229;4293744060121 -51 \
    49796228;-10224909244393 -50 49796175;49209360362949 -51 49796173;-20716330949519 -51 4979\
    6172;105412720413479 -51 49796171;18718060800803 -51 49796170;15307307935589 -50 49796167;\
    -8494144338177 -50 49796166;-583048236683 -51 49796165;-491091574641 -50 49796164;-6139149\
    907719 -51 49796162;-2406792227507 -49 49796111;12450150048755 -51 49796109;-726621045493\
    7 -49 49796108;-10093320873269 -51 49796107;-2931822115651 -48 49796101;-175301880737 -47 \
    49796100;19871823773639 -51 49796098;-86372468674105 -50 49795407;3115990233827 -48 497954\
    05;6665420506431 -47 49795402;-2368243327605 -48 49795341;-111327950218757 -51 49795338;-1\
    0656027743399 -48 49795311;13047615920645 -50 49795309;-31946273852447 -51 49795308;-94767\
    16383157 -50 49795307;13746646946083 -50 49795306;-7210819835033 -49 49795304;321364457127\
    7 -51 49795303;-15414269090435 -51 49795279;11500024183045 -50 49795274;-6411012810965 -5\
    0 49795272;6600516997387 -50 49795271;-120446895690947 -51 49795215;-14658992157377 -49 49\
    795213;-4621124114451 -51 49795212;-14023552178241 -50 49795211;-11553474364767 -50 497952\
    10;-12851795154141 -51 49795208;-91800349800707 -51 49795207;-22794091863633 -51 49795206;\
    -119224223932281 -51 49795205;-30566227724347 -51 49795204;-34490802534379 -50 49795151;27\
    6114461179443 -51 49795146;-14744059148383 -49 49795144;3703646427151 -46 49795143;2552190\
    2088285 -50 49795142;-12267792864349 -50 49795140;5178185551677 -47 49795138;2816530421773\
    1 -51 49739183;6038819121479 -48 49739181;-22047221893 -51 49739119;41385715852345 -50 497\
    39117;-12344106331451 -51 49739116;13422206749579 -51 49739115;3983744438371 -51 49739087;\
    28741227178255 -50 49739085;20746974627767 -51 49739083;-15553588414799 -51 49738991;27631\
    516612921 -50 49738989;3387107092597 -47 49738988;5010353157161 -50 49738987;-286327362807\
    9 -50 49738927;-6254952597199 -50 49738925;-5802412957421 -48 49738923;-5357742567835 -51 \
    49738922;-4148474878673 -49 49738919;20248306169663 -51 49738917;-3063385558391 -48 497388\
    95;-17471754009149 -51 49738893;-2636511344991 -48 49738891;-4491065290077 -51 49738890;61\
    52658534809 -50 49738887;11275643738355 -51 49738885;-1816449292245 -51 49738884;-40798035\
    22815 -49 49738831;-45243658187995 -50 49738829;-19035829409503 -51 49738828;-255408942814\
    37 -51 49738827;3614879650137 -50 49738826;3472691582909 -50 49738824;770129672581 -51 497\
    38823;-5436938961855 -50 49738821;-27563335463767 -51 49738820;-12756906973655 -50 4973881\
    9;865009289197 -50 49738818;8570102227295 -51 49738767;31312020545863 -51 49738765;1679686\
    878913 -48 49738763;-9614822650961 -50 49738757;5242048444225 -51 49738756;9055410907755 -\
    50 49738754;99810906469901 -51 49738063;186723372490103 -50 49738061;7155476106235 -50 497\
    38058;135808164476093 -51 49737967;694126222936581 -51 49737965;261531252080971 -51 497379\
    64;15935411150513 -48 49737963;89960103885629 -50 49737962;63346418351049 -50 49737960;-51\
    894917609921 -51 49737959;14461664544707 -50 49737871;-91389552535411 -51 49737869;-280556\
    23814643 -50 49737867;-70876609442539 -51 49737866;-227536841568843 -51 49737863;-31620262\
    339139 -51 49737861;-4493510117217 -50 49737860;229287422005 -45 49737807;131384997124435 \
    -50 49737802;39601718956053 -50 49737800;10580578055005 -48 49737799;202803139534073 -51 4\
    9737796;5657541143405 -51 49737795;-1406592470215 -49 49737794;-10454947242637 -50 4973099\
    1;10054943506861 -51 49730989;-5424711034483 -49 49730957;8225866653389 -51 49730927;-1750\
    5412655921 -51 49730925;954825404537 -50 49730924;37094762796949 -51 49730923;-8551210907\
    7 -50 49730895;-11938166197605 -51 49730893;709082382799 -48 49730892;-7273823624547 -51 4\
    9730891;-3478719103635 -48 49730799;4543596606231 -50 49730797;10827653725041 -50 49730796\
    \x3b-21031162954373 -51 49730795;12005712167245 -49 49730735;-4846294159959 -49 49730733;2\
    384769249247 -49 49730732;12115452880787 -49 49730731;12185147415065 -51 49730730;10882637\
    637859 -51 49730727;14329458308711 -50 49730725;-5128216381737 -50 49730703;-102353341237 \
    -51 49730701;1507166358571 -48 49730700;-7663944666609 -50 49730699;-771478706353 -48 4973\
    0698;-7772716946109 -51 49730695;-10628202581565 -50 49730693;19173493808801 -51 49730692;\
    14326125696273 -50 49730639;-29610472107073 -51 49730637;21722205910139 -51 49730636;82302\
    36876013 -51 49730635;4464919348227 -50 49730634;1770156008745 -49 49730631;-672438206162\
    9 -50 49730629;1840137837701 -50 49730628;-15002348620651 -49 49730626;-19613946912353 -5\
    1 49730575;-1930395011299 -51 49730573;343322820207 -48 49730572;-3701519600623 -50 497305\
    71;-7268504639777 -50 49730565;2213709018763 -50 49730564;3197028790725 -51 49730562;-6860\
    1729105177 -49 49729871;-9184860357 -40 49729869;15749645840767 -49 49729866;-103241737134\
    039 -51 49729805;-67144477176555 -51 49729802;-145208585634457 -51 49729775;-5364342287763\
    7 -50 49729773;-220415270846843 -51 49729772;-1571824225629 -46 49729771;-44360809547539 -\
    50 49729770;55595775002683 -51 49729768;2566237199669 -48 49729767;85174297161355 -51 4972\
    9679;-127178777739843 -51 49729677;23883932905993 -51 49729676;57959126840389 -50 49729675\
    \x3b-11222359092801 -51 49729674;5362284025979 -51 49729672;-101142485072961 -51 49729671;\
    -64882198740597 -51 49729669;21357330426237 -49 49729668;-29530655581987 -51 49729615;1668\
    2992789019 -47 49729610;-26966728516207 -50 49729608;59173183935653 -50 49729607;103960243\
    612429 -51 49729604;52466346385987 -51 49729602;-5586484717141 -51 49280431;10854702352036\
    9 -51 49280429;2276404117227 -50 49280367;18924459746823 -48 49280365;-47683036519527 -51 \
    49280364;33604936676515 -51 49280363;8531893833005 -51 49280303;-4196261751727 -50 4928030\
    1;10981791503713 -49 49280299;-43758534577 -47 49280239;1116893672133 -51 49280237;2209926\
    4930153 -51 49280236;-13692514253607 -51 49280235;-5757284333115 -51 49280207;222761032854\
    09 -51 49280205;11749119222105 -49 49280203;-16205793437911 -51 49280175;-65901571710357 -\
    51 49280173;-5128053170139 -48 49280171;6852767339809 -51 49280169;290011564415 -45 492801\
    67;3014428979689 -50 49280166;17501663525241 -50 49280165;10732281733523 -51 49280143;3097\
    0090557679 -50 49280141;29459100532629 -50 49280139;22536009107291 -51 49280137;-111226320\
    1475 -48 49280135;-5694991278777 -51 49280134;9984226105627 -51 49280133;3717351623435 -4\
    9 49280132;-14969714836659 -51 49280079;32104748329691 -50 49280077;53191294110021 -51 492\
    80076;895150189931 -49 49280075;-770166338047 -48 49280073;-3938025501411 -51 49280072;-69\
    15365637437 -51 49280071;-199738720087 -47 49280070;-22842658050563 -51 49280069;-28116979\
    32973 -50 49280068;1639110491241 -49 49280067;1915910925669 -50 49280066;-6054445607281 -5\
    1 49280015;39719677986163 -51 49280013;2425300736215 -47 49280011;-114671236121 -49 492800\
    05;3757629908745 -50 49280004;1607062082691 -48 49280002;-5789592258801 -51 49279279;52804\
    57613963 -48 49279277;86354271536515 -51 49279273;-36176123440903 -51 49279215;-8995153636\
    019 -50 49279213;-263540630598977 -51 49279212;31972684699097 -51 49279211;73096447195897 \
    -50 49279209;-37209787241271 -50 49279208;37217350389575 -51 49279207;-9295686035197 -51 4\
    9279183;-7222265328865 -50 49279177;-7600353030439 -50 49279175;-387052970581 -50 49279151\
    \x3b86774243558441 -50 49279145;92238755876611 -51 49279143;1168307747911 -47 49279142;-13\
    530261433053 -50 49279141;25583741773865 -51 49279119;96427642985053 -50 49279113;17287568\
    249049 -50 49279111;110613931081 -50 49279110;36359060863341 -51 49279109;4213161390317 -4\
    9 49279108;55026843094285 -51 49279055;72763168609773 -50 49279049;57363386169575 -50 4927\
    9048;40667466356357 -50 49279047;15790516866525 -51 49279046;593570622441 -46 49279045;418\
    0347841453 -48 49279044;11405451369961 -50 49279043;9346618567593 -51 49279042;-2743838459\
    4571 -50 49272239;35677139907629 -50 49272237;-18486953123523 -50 49272205;-1596120920829\
    1 -51 49272175;17285636803955 -51 49272173;-37640010863921 -51 49272172;18768598600199 -5\
    1 49272171;10968357604923 -50 49272111;17478868661093 -50 49272109;5578125938239 -50 49272\
    108;6009870558073 -51 49272107;-755029913121 -51 49272047;-2683867857877 -49 49272045;7481\
    873027319 -50 49272044;1008382640289 -49 49272043;-1563734439965 -49 49272015;-28230494823\
    79 -49 49272013;846156175759 -51 49272012;-24920433787055 -51 49272011;-12067441352189 -5\
    1 49271983;11071722121685 -49 49271981;6692127864919 -51 49271980;5624564625035 -48 492719\
    79;10389526191511 -50 49271977;3768012033455 -51 49271975;-7202120979223 -51 49271974;1303\
    5036396335 -51 49271973;-1332431166351 -51 49271951;-288779923961 -49 49271949;-3230944949\
    423 -48 49271948;-15675618281913 -51 49271947;-977972480933 -48 49271945;-2661639202369 -5\
    0 49271943;-9701445432203 -49 49271942;-17298019459845 -50 49271941;-8885067298729 -51 492\
    71940;-479059510881 -51 49271887;53406764183515 -51 49271885;-877919808025 -50 49271884;26\
    66260368781 -49 49271883;1194729968445 -46 49271881;-13356631824341 -51 49271879;588339955\
    0331 -49 49271878;612253227263 -48 49271877;44174066156055 -51 49271876;1123812111599 -48 \
    49271874;9951498618171 -50 49271823;-1577203723719 -51 49271821;-8693831423919 -51 4927182\
    0;22480644338669 -51 49271819;10044842417067 -50 49271813;-16802967221477 -51 49271812;146\
    70795375097 -51 49271810;-131288932974721 -51 49271087;104128158611015 -51 49271085;761936\
    62649769 -51 49271081;-2010841496839 -48 49271053;-9468815517231 -49 49271049;197650026540\
    79 -50 49271023;835817725687 -48 49271021;4372993891913 -49 49271020;64469489693969 -51 49\
    271019;10119800543617 -49 49271017;-16336025860273 -51 49271016;5195628534463 -48 49271015\
    \x3b552574863157 -50 49270991;-3678881761925 -51 49270985;29036235224799 -51 49270984;4642\
    353596043 -50 49270983;-21947845491475 -51 49270959;40164109664571 -51 49270953;-754169626\
    7005 -49 49270952;49620760461899 -50 49270951;13233652690313 -51 49270950;2581026768177 -4\
    8 49270949;-781618651357 -49 49270927;1679250395509 -50 49270921;-44992529752483 -51 49270\
    920;11370142839307 -51 49270919;1193053512319 -48 49270918;-4068199536427 -50 49270917;-27\
    045455994071 -51 49270916;-55942153989255 -51 49270863;162602310595849 -51 49270857;-30465\
    224213309 -50 49270856;5552755340075 -51 49270855;-25530794355321 -51 49270854;79111042063\
    73 -48 49270853;15676375666287 -50 49270852;37978768742101 -50 49270850;1105293620711 -48 \
    49214895;8832686991835 -48 49214893;2514072327337 -50 49214831;20940527180371 -50 49214829\
    \x3b-55306827164593 -51 49214828;19644209912321 -51 49214827;28101523729125 -51 49214767;-\
    45789541560689 -51 49214765;-12030840408007 -51 49214763;-10985527617135 -50 49214703;-235\
    790491295 -50 49214701;21009096572027 -50 49214700;-31479847522827 -51 49214699;-779035829\
    961 -49 49214639;-3818760903899 -48 49214637;-14535439880863 -50 49214635;1049192924067 -5\
    1 49214633;13929016559383 -51 49214631;-3702268149149 -51 49214629;3125263971835 -49 49214\
    607;-1287695230539 -49 49214605;41293869241701 -51 49214603;-2435035782477 -50 49214601;-1\
    6376677663045 -51 49214599;-2451303710193 -49 49214597;-406961237089 -50 49214596;26542611\
    46043 -49 49214543;1723714430739 -51 49214541;22695224264311 -50 49214540;-1538617298221 -\
    51 49214539;-1364821408161 -49 49214537;-9351080500781 -51 49214536;-5635446595069 -51 492\
    14535;-12021762025841 -50 49214533;-333194236939 -47 49214532;-84694201639 -49 49214531;-2\
    247122408591 -49 49214530;12848812267217 -51 49214479;113047927417 -47 49214477;3381635473\
    7431 -51 49214475;2954789888737 -50 49214469;11165577871453 -51 49214468;2703722029741 -5\
    0 49214466;1054497740233505908469 -75 49213743;4404646463147882936295 -75 49213741;4633587\
    42824288552141 -75 49213737;3189955507817852772125 -77 49213679;6010972260050695994329 -7\
    7 49213677;-19046155466816503577677 -77 49213676;11259512701404679752687 -77 49213675;4679\
    836362956764567113 -76 49213673;456155784975354736847 -75 49213672;-471443824846706109866\
    5 -77 49213671;-219162537912636950569 -76 49213615;8868490308299273009667 -77 49213609;-58\
    86032873304115787189 -77 49213607;-1610017459688887920831 -75 49213605;3460032621481489880\
    137 -77 49213583;10757071777066757421435 -77 49213577;-7561366947955308756039 -77 49213575\
    \x3b148031500110398665713 -74 49213573;274852838600018687869 -75 49213572;5918167227960126\
    150569 -77 49213519;8004396602668757507471 -77 49213513;8416186929782214883377 -77 4921351\
    2;9163784228109043915437 -77 49213511;4936934305069884776047 -77 49213509;2181744371903772\
    126745 -77 49213508;884489405787394859947 -76 49213507;8274942983313570341 -75 49213506;20\
    224503398281 -51 49208623;5216317022279 -50 49208591;-19182489853699 -51 49208589;41772963\
    86925 -49 49208588;-9139381049701 -51 49208585;11934631774153 -49 49208584;-6080402611925 \
    -51 49208557;-6679760304283 -51 49208556;71879327835 -42 49208553;-6430047999905 -50 49208\
    552;-208871735119 -47 49208495;3174289010939 -50 49208489;-106724493745261 -51 49208488;-2\
    545375491491 -50 49208487;-1465266449979 -49 49208485;-869950239167 -50 49208463;-21295914\
    018955 -50 49208456;10675996737567 -51 49208455;19525682435773 -51 49208453;3140682712219 \
    -50 49208393;794827878167 -49 49208392;-14984347996473 -51 49208389;-2460742053505 -50 492\
    08388;16016451604935 -51 49208335;-25522606171993 -51 49208333;-23932666523171 -51 4920833\
    2;146848109285 -44 49208331;-4838840075079 -51 49208329;-8371692638429 -51 49208328;228867\
    17374883 -51 49208327;1825656560367 -48 49208325;-2053598517 -38 49208324;-3514217298743 -\
    50 49208322;-766665947369 -48 49208321;-1719444218989 -49 49208320;-19680359659139 -51 492\
    06703;25352406499705 -51 49206701;-33466094787895 -51 49206669;-2301557234745 -49 49206639\
    \x3b3799352127909 -49 49206637;-2361771959563 -49 49206636;-2153417410757 -49 49206635;871\
    3823230801 -49 49206575;-4409077453393 -50 49206573;965537033821 -47 49206572;-20260746996\
    015 -51 49206571;-26595804993763 -51 49206511;-17930023990609 -51 49206509;-3530885293949 \
    -49 49206508;-134317860043 -46 49206507;10283278598203 -50 49206447;-18955014083275 -50 49\
    206445;20577032430059 -51 49206444;-10037843304793 -50 49206443;-1639166934821 -51 4920644\
    1;-348122774069 -48 49206439;-13567098745103 -51 49206437;-7728422364579 -51 49206415;-122\
    50811296325 -51 49206413;-11238755417147 -51 49206412;-16100103061599 -51 49206411;1582259\
    4123057 -51 49206409;-21301866733255 -51 49206407;10168259644875 -50 49206405;-16752677050\
    261 -51 49206404;7276464735351 -51 49206351;2647532934445 -48 49206349;11627612181843 -50 \
    49206348;2213351332253 -49 49206347;-209028717325 -47 49206345;-13251226005625 -51 4920634\
    3;-507993685319 -50 49206341;11886153458105 -50 49206340;-2718775639171 -50 49206338;-1773\
    7037899747 -51 49206287"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 1331).take 465) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.rows).drop
        307).take 465 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 307 465 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2724).take 178) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.rows.drop
        164).take 178 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 164 178
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 643
    (certificateNumeral% "495672302825927687598937583341154561293767851488107621727926090267801\
    5872633792556415898896164679946287019965629386276104716654471084165598440240031263071673\
    2521833170085125713380570186546586523934677855947378979632779444850705042769719093041772\
    093903808492881151196288117644367757312")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 1331).take 465)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2724).take 178)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1494152609599 -48 49206285;2046509893\
    799 -50 49206284;-1611710050263 -51 49206283;-2181752381643 -51 49206277;-850134335155 -4\
    7 49206276;39286063273 -50 49206274;-4861698871653664984099 -76 49205551;11211540295611184\
    863887 -77 49205549;-2227050044939740755755 -77 49205545;160545071742410930307 -75 4920551\
    7;-2663828886944834814883 -77 49205513;-167500455252865992941 -76 49205487;873315889258363\
    9172139 -77 49205485;-7110601967822902832503 -77 49205484;-1225247569817601754079 -77 4920\
    5483;-9742018689433653326245 -77 49205481;4990316078624422894051 -77 49205480;-79099682259\
    7219535603 -77 49205479;-2036376490932853447059 -76 49205423;396754123106926940207 -75 492\
    05417;-865382015941790064135 -75 49205416;-2981789996807575141445 -76 49205415;-1814981922\
    951026179163 -77 49205413;641064281127272910567 -75 49205391;254432642803876900359 -74 492\
    05385;-1141164992629711962187 -76 49205384;-1834085218493201716773 -77 49205383;1512067737\
    549533868525 -75 49205381;-2934741081135935268843 -77 49205380;-10135835533492406347805 -7\
    7 49205327;20243971851996371425123 -77 49205321;-1792519366373743947835 -75 49205320;32792\
    84626646760740591 -76 49205319;1062111084130503337599 -76 49205317;20649199672950780009 -7\
    1 49205316;4626361593787254624727 -76 49205314;3649092575989 -51 49204527;-1416932565495 -\
    51 49204463;-15532631175963 -50 49204461;6318678756477 -48 49204460;11048342129283 -51 492\
    04459;-48454551460367 -51 49204457;38158317737399 -50 49204456;24727175481261 -51 49204455\
    \x3b-2668814239013 -50 49204399;-52247677643893 -51 49204393;-29772978668987 -51 49204391;\
    -29565693091625 -51 49204389;3441790233537 -51 49204367;-68212769210519 -51 49204359;58526\
    3276805 -47 49204357;-394235641061 -51 49204239;-1963309580943 -50 49204237;1092491946675 \
    -46 49204235;-3121700478965 -51 49204233;673029900823 -50 49204231;-28000288585721 -50 492\
    04229;58956981701 -47 49204228;14794818637147 -51 49204225;307298776677 -47 49204224;-1364\
    847797919 -49 49201455;31638907488941 -51 49201453;359579656031 -46 49201449;3971210043283\
    3 -51 49201391;19433546567887 -51 49201389;-26349154106661 -50 49201388;-5264825407067 -5\
    1 49201387;-368618544030719 -51 49201385;49952674996349 -51 49201384;9513098442849 -51 492\
    01383;-6030412303359 -48 49201327;-131665978194167 -51 49201321;-476301887858325 -51 49201\
    319;-32231769295 -51 49201295;28410459346629 -49 49201289;1602451973075 -45 49201287;-2476\
    4843517941 -50 49201285;4861909259721 -47 49201284;20649950359027 -51 49200429;58512546243\
    383 -51 49200425;19852592617843 -51 49200365;-13663703335703 -51 49200364;-14930741180497 \
    -51 49200361;110166748260993 -52 49200360;12681884337809 -50 49200297;9672067363073 -51 49\
    200295;43949929744641 -52 49200293;-4809343507369 -51 49200201;11334604324807 -51 49200200\
    \x3b-35674195249 -46 49200197;9752870901995 -50 49200195;-3505778608691 -51 49200141;14130\
    880882595 -50 49200139;6729614869645 -51 49200137;829610569253 -51 49200135;1297451762960\
    1 -51 49200133;6424570733435 -49 49200130;3640765024141 -51 49200129;28965569647323 -51 49\
    200128;14637246155659 -51 46005743;-1380382650249 -49 46005679;-15979821460537 -50 4600561\
    5;-24101600927727 -51 46005613;-18906434794489 -51 46005611;-482154434283 -46 46005583;-74\
    67613105175 -49 46005581;-31345087955213 -51 46005579;18283758875911 -51 46005578;-3794017\
    648789 -51 46005551;5451607767461 -50 46005547;-8921848870005 -51 46005546;-1863526034952\
    5 -50 46005519;-5161710592041 -51 46005517;-4021499262401 -47 46005515;-29556215170853 -5\
    1 46005514;21924782331699 -51 46005513;-15743694249587 -51 46005512;31214037174337 -51 460\
    05455;16283598314415 -51 46005453;-37320780895973 -51 46005451;-4911145000021 -50 46005450\
    \x3b-3692950856281 -51 46005449;4781430795651 -49 46005448;5137743103119 -49 46005446;-128\
    02611560729 -51 46005423;-166029187327 -50 46005421;15719082889579 -51 46005419;3063011824\
    4149 -51 46005418;-12333113031083 -51 46005417;35774717190739 -51 46005416;8200711150751 -\
    50 46005414;10980912170769 -51 46005359;4644920764345 -49 46005357;-15072685672753 -51 460\
    05355;-2679061384041 -50 46005354;-2736380026161 -48 46005353;-1630912005853 -48 46005352;\
    -503063672421 -50 46005350;2529513336255 -50 46005327;-2397978302287 -51 46005325;18199916\
    36035 -49 46005323;-4233018268171 -49 46005322;19003478749127 -51 46005321;17107727649509 \
    -51 46005320;-181876667581 -50 46005318;16554400205949 -50 46005295;66535275709 -50 460052\
    93;5411230164691 -49 46005291;773784409337 -48 46005290;-4453681508537 -50 46005289;194049\
    56986887 -51 46005288;-1717010624991 -51 46005286;-19317767253 -41 46005263;-200734723626\
    7 -51 46005261;-20038926542363 -51 46005259;-8581445872889 -51 46005258;-1552015912857 -5\
    1 46005257;-7910899352223 -51 46005256;710796563087 -50 46005254;-2770916969277 -50 460047\
    19;-13162552281829 -50 46004655;-11475671810481 -50 46004591;-3828153692743 -48 46004589;-\
    8784610099547 -50 46004587;-75573450438099 -51 46004559;3546416887453 -49 46004557;-292621\
    66003045 -51 46004555;8417256703253 -49 46004554;-14633438364613 -50 46004527;175920733022\
    09 -51 46004523;-375925100475 -51 46004522;-48670996888819 -50 46004495;23507999112595 -5\
    1 46004493;-11031967983165 -49 46004491;10472473408115 -48 46004490;-974893162969 -47 4600\
    4489;25091197304525 -51 46004488;-90859456143715 -51 46004431;2289525671127 -48 46004429;4\
    9589181274327 -51 46004427;11530537904147 -49 46004426;33317628064739 -51 46004425;4367302\
    6690361 -50 46004424;20398857494683 -51 46004422;35928959162605 -51 46004399;1410686773703\
    9 -49 46004397;17537071202179 -51 46004395;16079922453283 -51 46004394;-4301251767287 -50 \
    46004393;49169243193045 -51 46004392;67833096458117 -51 46004390;68787090688365 -51 460043\
    35;18421669835775 -50 46004333;20794535124835 -50 46004331;9086318846477 -50 46004330;2947\
    096808127 -49 46004329;50053158728883 -51 46004328;44151131881745 -51 46004326;-9883439138\
    83 -50 46004303;14423480930643 -51 46004301;-8276479356589 -51 46004299;-2106519363669 -4\
    8 46004298;1686264507363 -51 46004297;-1189546795611 -50 46004296;-2372771255203 -51 46004\
    294;32680405400857 -50 46004271;152600181569 -50 46004269;2816172472155 -50 46004267;10708\
    41493449 -51 46004266;-65715324579 -48 46004265;-1374849470313 -51 46004264;2347799731881 \
    -51 46004262;-21857324163543 -50 46003631;-89494515822295 -51 46003629;-92030827895699 -5\
    1 46003565;-1395098102959 -48 46003563;-16295182101731 -51 46003375;-17708343161437 -49 46\
    003373;-5827109857115 -49 46003371;-8556779427751 -50 46003370;5993494025241 -51 46003365;\
    6905367931367 -50 46003343;-9383026793403 -48 46003341;-349558048277 -45 46003339;-7290998\
    453339 -51 46003338;21516845028121 -51 46003333;2482897138555 -48 46003332;163413743723 -4\
    8 46003311;33062006655501 -51 46003309;3958343588509 -51 46003307;-339397862365 -48 460033\
    06;-4969940344157 -51 46003305;5542864662059 -50 46003304;24256854612911 -51 46003301;4782\
    0998739 -49 46003300;27126766853867 -51 46003279;-20157744484993 -49 46003277;-57212671102\
    821 -51 46003275;-43732637025853 -51 46003274;38255435792759 -51 46003273;-21331041695469 \
    -51 46003272;26401920323003 -51 46003270;-55768235008685 -51 46003269;-21338491110737 -51 \
    46003268;27150171910349 -51 46003267;-3035790077979 -50 46003266;-2863561987405 -51 460032\
    13;-19745126068317 -51 46003211;-12542920465325 -51 46003205;6443770688681 -51 46003204;11\
    063890387611 -51 46003203;1003574090145 -48 46003202;-45698917042397 -51 46002607;18497168\
    626237 -50 46002605;-3938738951375 -46 46002541;75564488648651 -51 46002539;5574938875990\
    9 -50 46002351;-12454231017989 -49 46002349;283217981051593 -51 46002347;27926911812423 -5\
    1 46002346;114473363332461 -51 46002341;-15353403784553 -51 46002319;-33877369840343 -50 4\
    6002317;53676188555651 -51 46002315;-19795554140923 -49 46002314;50507394682425 -50 460023\
    09;-60722821896807 -51 46002308;20147242432433 -50 46002287;-13516444632939 -51 46002285;2\
    603915137787 -49 46002283;-11505928952107 -51 46002282;-593941893791 -48 46002281;-5160323\
    3315083 -51 46002280;-26629317378437 -50 46002277;755137643239 -46 46002276;2461210538183 \
    -46 46002255;94824115551407 -51 46002253;137636511890489 -51 46002251;18942527505821 -50 4\
    6002250;30266486122461 -51 46002249;-21555908030029 -51 46002248;22620238994719 -51 460022\
    46;43095442383301 -50 46002245;-67338618994745 -51 46002244;49368723314981 -51 46002243;34\
    322565588977 -51 46002242;18040347568067 -51 46001647;-18348595629937 -51 46001583;6071518\
    212991 -51 46001519;-30679929526567 -51 46001517;54374423073657 -51 46001515;2549278860958\
    5 -49 46001327;9756914897429 -49 46001325;60306348250609 -50 46001323;37200371681239 -50 4\
    6001322;-26428071498057 -51 46001317;-33847998699925 -51 46001295;-4749424082903 -49 46001\
    291;-10745356817029 -51 46001290;-27871743311137 -51 46001285;12376102422297 -49 46001263;\
    28611760414713 -51 46001261;6677315564627 -48 46001259;35372291018053 -50 46001258;-808940\
    3068849 -51 46001257;10149425609767 -49 46001256;-3706040079907 -50 46001253;-310205033654\
    59 -51 46001252;-17514428351517 -50 46001251;2036955279007 -46 46001199;20657856610057 -5\
    0 46001197;20053195209177 -50 46001195;5806630459677 -48 46001194;-27892509140151 -51 4600\
    1193;11584265782525 -48 46001192;3998944733499 -48 46001190;347901589397 -47 46001189;-337\
    72502590463 -51 46001188;3618450310545 -49 46001187;635502733681 -46 46001185;-52489692130\
    51 -51 46001167;-4627862546673 -50 46001165;786350815017 -48 46001163;1727305999609 -51 46\
    001157;-3891698443439 -50 46001156;522721578051 -50 46001155;-1863747706419 -49 46001153;-\
    991906626751122046830742979375 -102 46000623;-5485257145855203571079 -77 46000559;-2790676\
    538214363454381653748479 -103 46000495;3834665810160632642921 -76 46000493;665594862574376\
    6956631 -77 46000491;-11382562858082944289691328873 -101 46000303;4546382129115622038825 -\
    75 46000301;2494591749291464983511918437047 -102 46000299;-101616956758051191976443735758\
    5 -103 46000298;400481315181906185981953850665 -102 46000293;-3473735915760537058672416626\
    547 -103 46000271;-1402601104997068888125 -75 46000269;-7868348538166311158158599734917 -1\
    03 46000267;286078222322096111817324824915 -100 46000266;-2331793295959892338827 -76 46000\
    265;68959579013554828680659843657 -100 46000261;-3442588053870753005653 -77 46000260;-2525\
    748597805663819355876631483 -103 46000239;2477981193265322575129 -77 46000237;-53297508430\
    374734052970454823 -100 46000235;1108363927756072443475980842477 -103 46000234;-1396382043\
    0372829613043766129 -100 46000233;880592846234428231832301717117 -103 46000232;37100319990\
    3763418118809855637 -103 46000229;158957970257761142115613164733 -103 46000228;-6156287865\
    41527338210613273963 -102 46000227;-1318196499591644829176619243981 -103 46000175;18789026\
    64561102478549 -75 46000173;11823125833303974480751 -77 46000171;7674662728422482471469737\
    07995 -102 46000170;-671119874593307585515018828655 -102 46000169;813512923584744252470597\
    108303 -102 46000168;901543874241935350611 -75 46000166;1171733090341940797983357968357 -1\
    02 46000165;-30502075975920252979425384823 -98 46000164;-25344893905442085743246004185 -10\
    2 46000163;2455499891545206418963 -77 46000161;1022338359555 -51 45936111;-11338393452875 \
    -51 45936047;-42475542512213 -51 45935983;-6918845817923 -50 45935981;7299630393257 -51 45\
    935979;21258098613215 -51 45935951;-3059997747121 -49 45935949;-4844409759047 -51 45935947\
    \x3b-20143025620703 -51 45935887;-4635496246699 -50 45935885;-11473907872285 -50 45935883;\
    -44171917066083 -51 45935791;-32507153303737 -51 45935789;-15671183979509 -50 45935787;728\
    0808509107 -51 45935786;-12583024128847 -50 45935784;5451044608803 -49 45935781;-753970559\
    1617 -50 45935759;50008837061481 -51 45935755;461631882271 -50 45935754;7527555450491 -51 \
    45935752;-896835015299 -48 45935749;-64296479342785 -51 45935727;-3310542102393 -51 459357\
    25;-13336168782247 -51 45935723;-19526620457285 -50 45935722;-9477053109445 -50 45935720;-\
    3894285909965 -51 45935717;-48673109505 -50 45935716;-187715039915 -49 45935715;1412150825\
    7345 -50 45935663;8904966144487 -50 45935661;-4910014632355 -50 45935659;29868635538623 -5\
    1 45935658;-279640045693 -47 45935656;-2482715595163 -47 45935653;1375915322657 -48 459356\
    52;203759541755 -46 45935651;-34120592959 -45 45935649;-12665283290103 -51 45935631;157892\
    818511 -51 45935629;-5365115616539 -51 45935627;-20686114318265 -51 45935621;830961836091 \
    -46 45935620;-6895126168729 -49 45935619;-13358994877913 -51 45935617;-3403888508389193044\
    4579 -77 45935087;-1258598146793381276977 -75 45935023;1822627703293518861261 -75 45934959\
    \x3b-78339407300501 -51 45934957;-78505933867623 -51 45934955;-22249246977149856304487 -7\
    7 45934927;-4988331240249460164931 -77 45934925;42815237015602842150483 -76 45934923;-2380\
    500398224105013511 -76 45934922;25187476051421700645497 -77 45934895;77556833642483247474\
    1 -75 45934893;2066928008546876381337 -73 45934891;8777391499563618287215 -77 45934890;227\
    93983202639647531183 -77 45934889;5711435342155623870563 -75 45934863;61930961644904869647\
    51 -76 45934861;31747015274376392168577 -77 45934859;-239973384463982202405 -73 45934858;7\
    262961521268067850695 -76 45934857;4310557404970603728189 -76 45934856;8630772483842585359\
    523 -76 45934767;-1640151741164949675491 -77 45934765;47073950781760427981393 -77 45934763\
    \x3b-4000163842057256597723 -76 45934762;-336792814523680809503 -75 45934761;2245298218333\
    7681321535 -77 45934760;4619226025262238645785 -75 45934757;10444964992364938216235 -77 45\
    934735;17622746953222060399413 -77 45934733;19512554858785899061661 -77 45934731;217773931\
    65621379566833 -76 45934730;-5547855746334371995803 -76 45934729;7525258373327195268189 -7\
    5 45934728;11335229052391646760407 -76 45934725;-503539487982236851613 -74 45934724;170219\
    14881752779910815 -77 45934703;5042410276800119496237 -77 45934701;2151909856989876998209\
    5 -77 45934699;25412952501431218336361 -77 45934698;8416220743041048732041 -75 45934697;29\
    472976484661428817809 -77 45934696;-826215600782738915331 -74 45934693;6350982578372617784\
    201 -75 45934692;368823127957028786269 -72 45934691;33488109245008048440527 -77 45934639;-\
    34756047476237 -50 45934637;-50625248035093 -50 45934635;29327183035629437271917 -76 45934\
    634;11462085737435777771849 -77 45934633;19972572122634567369657 -77 45934632;167243271359\
    00136840645 -77 45934629;15169755721700422769967 -76 45934628;20272887639867611171173 -77 \
    45934627;26727496243655 -51 45934625;72063174475995909769603747005 -102 45932975;-28994856\
    497117688674118986577 -103 45932973;177815088083920520626252118481 -102 45932909;-50021344\
    11953239108356677894593 -103 45932717;8784905387399714115175205333705 -103 45932715;132917\
    29756582774499647 -77 45932714;4815702207658178063079 -76 45932709;-2138055338429292384149\
    141132231 -103 45932655;1971104051481460156163092183511 -103 45932653;-6664341316232857906\
    68649056605 -100 45932651;-564854420965128603267205739215 -103 45932650;-21498001499474050\
    78917500009487 -103 45932649;-1422211345672838614105206928359 -103 45932648;-2595465620836\
    545463690176500295 -102 45932645;-1724311890989894227588375195853 -103 45932644;2292343600\
    824546387312580456827 -103 45932643;30059994233573 -50 45611439;-1115362893271 -51 4561137\
    5;7881377850687 -49 45611343;-50074371596563 -51 45611341;13587377026583 -49 45611339;2050\
    07821905441 -51 45611338;5236168511191 -50 45611279;9733069327963 -51 45611277;27549607256\
    95 -49 45611275;12966890737789 -50 45611274;7459083370851 -49 45611272;34979125536269 -51 \
    45611247;-58225965560791 -51 45611245;4057059077175 -48 45611243;57003425144071 -49 456112\
    42;-3757245511055 -51 45611240;38642759742295 -50 45611239;94750430133395 -51 45611215;-23\
    741629484231 -51 45611210;-13848089991213 -48 45611208;9800506225813 -50 45611207;56553833\
    930257 -51 45611183;-11977821751911 -51 45611181;17265564786383 -51 45611179;1936403941400\
    9 -51 45611178;-422575263213 -46 45611176;3889525202633 -50 45611175;-53046030900513 -51 4\
    5611174;-15109757829927 -51 45611173;-3839462121883 -50 45611151;-15115902178109 -50 45611\
    149;-19171393005021 -51 45611147"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 1796).take 412) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.rows).drop
        260).take 412 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 260 412
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2902).take 191) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows).drop
        342).take 191 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 342 191 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 603
    (certificateNumeral% "573311390362081724937486123244996427232666689244651791829918796239648\
    8936871289650966623620922147853521813988883370267764434401535614582816345443454992387670\
    6039645108747332074221989887930625129135748724354584133287468865388861840355366456863877\
    56832219677201590725252926979495111874731784827504600064983040")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 1796).take 412)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 2902).take 191)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-38595101768203 -50 45611146;-4521141\
    2431169 -51 45611144;-51613860302303 -51 45611143;-40596159670377 -50 45611142;15080455312\
    67 -49 45611141;10417700490951 -49 45611140;6961151483159 -50 45611119;8111732887673 -51 4\
    5611117;20540369250933 -51 45611115;44475905321399 -51 45611114;7632901572421 -49 45611112\
    \x3b1098492678005 -45 45611111;-1886357511263 -50 45611110;2551008165685 -49 45611109;-371\
    27950736203 -51 45611108;5821126018991 -51 45611107;-24054631123333 -51 45611087;-54829841\
    008739 -51 45611085;2482016676591 -49 45611083;17366713116949 -49 45611082;20473332601455 \
    -51 45611080;8948356420183 -51 45611079;-7916040320009 -49 45611078;1099579033675 -47 4561\
    1077;9319765120163 -50 45611076;-2948326001793 -50 45611075;12786808274853 -51 45611074;80\
    52537655311 -51 45611055;-47519234967291 -51 45611050;-7550790902869 -51 45611048;-3990259\
    7141703 -51 45611047;-9786164863227 -50 45611045;-9000458888851 -51 45611044;501629054417 \
    -48 45611043;-2451803434389 -49 45611042;-36037230014161 -51 45610415;-31252355198369 -51 \
    45610413;-49268437506121 -51 45610351;-20377421323579 -50 45610349;-1348939456327 -47 4561\
    0347;14995728667695 -51 45610319;15083795997849 -50 45610317;-6882797172719 -50 45610315;-\
    1610950044997 -47 45610223;-35353816903255 -51 45610221;-20080335239173 -51 45610219;44354\
    53478151 -50 45610191;-1524039495371 -48 45610189;6023357777447 -51 45610187;-112993811289\
    9 -47 45610159;-23628221713607 -51 45610157;-35860390516663 -50 45610155;-33259066108475 -\
    51 45610154;-816007402399 -47 45610151;-920744422293 -51 45610150;22952949109539 -51 45610\
    149;6400860457219 -50 45610127;-27227596586151 -51 45610125;-77722784255053 -51 45610123;-\
    38387059352451 -51 45610122;-25385066794487 -51 45610119;11283526599443 -50 45610118;-2151\
    141291547 -51 45610117;1871465488371 -49 45610116;1083812703541 -47 45610093;3520200940098\
    7 -51 45610091;5118242374167 -50 45610090;16814818179199 -50 45610087;5723893588383 -50 45\
    610086;-2519018090459 -48 45610085;-130390087821 -46 45610084;-26525579232041 -51 45610063\
    \x3b-86712773418139 -51 45610061;-91833831214297 -51 45610059;-3304505751933 -50 45610058;\
    -1063376408733 -47 45610055;6902550228423 -51 45610054;19371127418833 -51 45610053;-426411\
    52406575 -51 45610052;-26938799754209 -51 45610051;-8282378980773 -50 45610050;14812134701\
    555 -51 45609999;3350527174227 -49 45609997;-13705906055917 -50 45609995;-23412868631459 -\
    50 45609989;-7838718673215 -51 45609988;7196749927157 -51 45609987;2668083641191 -50 45609\
    986;5970722898641094932463 -77 45609391;58104895600169 -51 45609389;-6273557245499 -49 456\
    09327;-128436677563879 -51 45609325;-16119814127917 -49 45609323;-139926557122902126135 -7\
    3 45609295;6455733402285410420773 -77 45609293;73086140684381 -50 45609291;-15051310492672\
    8824747 -75 45609290;-1490516391306507090621 -76 45609231;9254002384705583222777 -77 45609\
    229;-747181395277 -51 45609227;-4252400509109278946881 -76 45609226;-217948114004339292331\
    3 -75 45609224;24465706031629 -51 45609199;-28330119148918149013899 -77 45609197;394892303\
    35909 -51 45609195;4956591460913039897323 -75 45609194;-986434456877054334623 -77 45609192\
    \x3b56619382279681 -51 45609191;742320811318874346619 -75 45609167;38385899303525 -51 4560\
    9165;15345365177171 -49 45609163;-17166249325589623037577 -77 45609162;-598224074053573343\
    1139 -77 45609160;-11530407997040120508819 -77 45609159;5575821055056489553 -72 45609135;1\
    565286448762640993817 -76 45609133;-60712737625685 -50 45609131;2215515072091686509437 -7\
    6 45609130;-4058749761961459868383 -76 45609128;3717478948071475080311 -76 45609127;-54864\
    79983619179321 -69 45609126;-2293375781991401865163 -77 45609125;-3724215846615852370815 -\
    76 45609103;-942591924015163184369 -73 45609101;-124402507214919 -51 45609099;206788927253\
    9376899335 -76 45609098;-2268267568798934385613 -77 45609096;11819679414080407172803 -77 4\
    5609095;-1010867659852746864351 -76 45609094;-181589614909630530053 -77 45609093;983537350\
    389697979963 -74 45609092;167867945754211942819 -74 45609071;5308322775312374053335 -77 45\
    609069;59150649769273 -51 45609067;-1972142583089838063831 -77 45609066;-37769898909107481\
    58435 -76 45609064;12155089330972636020855 -77 45609063;997785220464029956667 -74 45609062\
    \x3b-2775557549919775511725 -76 45609061;-4776288791180702828217 -76 45609060;607594961958\
    84785569 -74 45609059;-718450021561 -49 45609039;-16254998868240298462757 -77 45609037;-11\
    1751447140601 -51 45609035;4903739668508602156267 -77 45609034;-3552627041770426266517 -7\
    7 45609032;35761127265709 -50 45609031;-886466648924052161539 -75 45609030;-30842330832430\
    67269533 -77 45609029;803095382917730116667 -76 45609028;4001045618850123642119 -77 456090\
    27;-37001454619665 -51 45609026;14637246155659 -51 45608431;-1380382650249 -49 45608367;-1\
    5979821460537 -50 45608303;-24101600927727 -51 45608301;-18906434794489 -51 45608299;-1280\
    2611560729 -51 45608271;-166029187327 -50 45608269;15719082889579 -51 45608267;10980912170\
    769 -51 45608207;4644920764345 -49 45608205;-15072685672753 -51 45608203;2529513336255 -5\
    0 45608175;-2397978302287 -51 45608173;1819991636035 -49 45608171;16554400205949 -50 45608\
    143;66535275709 -50 45608141;5411230164691 -49 45608139;-482154434283 -46 45608111;-746761\
    3105175 -49 45608109;-31345087955213 -51 45608107;30630118244149 -51 45608106;-26790613840\
    41 -50 45608104;-4233018268171 -49 45608103;773784409337 -48 45608102;18283758875911 -51 4\
    5608101;-3794017648789 -51 45608079;5451607767461 -50 45608075;-12333113031083 -51 4560807\
    4;-2736380026161 -48 45608072;19003478749127 -51 45608071;-4453681508537 -50 45608070;-892\
    1848870005 -51 45608069;-18635260349525 -50 45608047;-5161710592041 -51 45608045;-40214992\
    62401 -47 45608043;35774717190739 -51 45608042;-1630912005853 -48 45608040;17107727649509 \
    -51 45608039;19404956986887 -51 45608038;-29556215170853 -51 45608037;21924782331699 -51 4\
    5608036;-15743694249587 -51 45608035;31214037174337 -51 45607983;16283598314415 -51 456079\
    81;-37320780895973 -51 45607979;8200711150751 -50 45607978;-503063672421 -50 45607976;-181\
    876667581 -50 45607975;-1717010624991 -51 45607974;-4911145000021 -50 45607973;-3692950856\
    281 -51 45607972;4781430795651 -49 45607971;5137743103119 -49 45607969;-19317767253 -41 45\
    607951;-2007347236267 -51 45607949;-20038926542363 -51 45607947;-8581445872889 -51 4560794\
    1;-1552015912857 -51 45607940;-7910899352223 -51 45607939;710796563087 -50 45607937;-27709\
    16969277 -50 45607407;-186954027667 -45 45607343;-11475671810481 -50 45607279;-38281536927\
    43 -48 45607277;-8784610099547 -50 45607275;18176582981243 -51 45607247;15014056376889 -4\
    9 45607245;17537071202179 -51 45607243;-1854758607103 -47 45607242;39264856785149 -51 4560\
    7183;-41895549429021 -51 45607181;20794535124835 -50 45607179;5294873536899 -49 45607178;-\
    19283911397879 -51 45607176;-988343913883 -50 45607151;14683913855637 -49 45607149;-827647\
    9356589 -51 45607147;-24097119704123 -51 45607146;-45607525274237 -51 45607144;51064774842\
    075 -51 45607119;152600181569 -50 45607117;2816172472155 -50 45607115;-36507422758971 -51 \
    45607114;-41109716235529 -50 45607112;-1661628521223 -51 45607111;-27257134627083 -50 4560\
    7087;77360052913161 -51 45607085;-29262166003045 -51 45607083;-4868232313709 -50 45607082;\
    2796412360077 -51 45607080;-10622128983159 -50 45607079;7701002724327 -50 45607078;2210926\
    1561793 -50 45607077;-8392177838077 -49 45607055;-85952345714997 -51 45607053;175920733022\
    09 -51 45607051;42733278881765 -51 45607050;474836840055 -50 45607048;16939510809665 -51 4\
    5607047;-6582383568229 -48 45607046;15186923713827 -50 45607045;6260217744273 -51 45607044\
    \x3b-124742372742601 -51 45607023;23270337942847 -51 45607021;-11031967983165 -49 45607019\
    \x3b78977478259039 -51 45607018;28248273162721 -50 45607016;-18320874883273 -51 45607015;1\
    0009467744619 -51 45607014;89653015645561 -51 45607013;-19572251661119 -50 45607012;306094\
    35158557 -51 45607011;-94220443834937 -51 45606959;2289525671127 -48 45606957;495891812743\
    27 -51 45606955;14493130389515 -49 45606954;26666258937343 -51 45606952;13566234974841 -5\
    1 45606951;2347799731881 -51 45606950;47754476555083 -51 45606949;6676399025129 -49 456069\
    48;38628339179645 -50 45606947;20398857494683 -51 45606945;-19821622932127222221 -77 45605\
    295;-2345583221425994370115 -77 45605199;7361407866337993208817 -76 45605197;-552332401661\
    0497011581 -77 45605194;9768747103178933029027 -77 45605135;-2355314823916990925679 -76 45\
    605133;-7016154815130273994329 -76 45605130;-533614698261029162691 -77 45605128;5649724226\
    699322689423 -77 45605101;-932569885142110878551 -76 45605098;5945524537027839340561 -77 4\
    5605096;2833972826328704923189 -77 45605071;-2466736153571004347039 -76 45605066;-25409195\
    5899198170173 -74 45605064;6936502666433405360891 -77 45605063;911620252997463831083 -75 4\
    5605039;4368770169351818004141 -77 45605037;1518150771610902144053 -76 45605034;3173918285\
    691525365849 -77 45605032;-1902116360294950277207 -76 45605031;9215271756739188857631 -77 \
    45605030;-2500095878643634884903 -77 45605029;-344439945461872280799 -74 45605007;-1044254\
    3819775706715211 -77 45605005;-5314524885329873221269 -76 45605002;2128941822270521648355 \
    -75 45605000;753503219246494079887 -77 45604999;-1432943512418275635835 -75 45604998;-2872\
    859709418150882829 -76 45604997;6654894100458278945443 -77 45604996;248309826695968119581\
    9 -76 45604975;2861452401843869268135 -75 45604973;-1237281235336627389051 -73 45604970;-1\
    183755538938347797727 -74 45604968;3619657467675152351625 -77 45604967;-118059693808879089\
    0697 -74 45604966;15080786387693552209555 -77 45604965;-1274115219204750810107 -74 4560496\
    4;-10156764007335463229087 -77 45604963;-37796865175013 -51 45603247;-23816734891147 -51 4\
    5603181;19649363365287 -51 45602991;-63490259573 -42 45602989;2993176196249 -48 45602987;-\
    37622317787047 -51 45602986;35298635553431 -51 45602981;30849713747681 -51 45602959;-11669\
    712608933 -51 45602957;-16542421121271 -51 45602955;5780585787517 -51 45602954;-7088286217\
    51 -51 45602952;-36961051750069 -50 45602949;31085972878079 -51 45602948;-10224909244393 -\
    50 45602895;19530174427231 -50 45602893;15307307935589 -50 45602891;68155225783441 -51 456\
    02890;-30138482132515 -51 45602888;-8494144338177 -50 45602886;-2666970851457 -48 45602885\
    \x3b12935364778399 -51 45602884;-6139149907719 -51 45602882;-52845360720403 -51 45602863;-\
    18117142890065 -50 45602861;2554018647795 -50 45602859;-8686511493389 -50 45602858;4245111\
    5658183 -51 45602856;-10093320873269 -51 45602855;105412720413479 -51 45602854;92529973917\
    565 -51 45602853;-31035212469767 -50 45602852;5712087143451 -50 45602850;-6884529001657 -5\
    1 45602849;-121233238646625118115 -72 45595055;-3197750819093806087651 -76 45595053;-25021\
    80693115072601989 -76 45594989;-1377210240845781708543 -76 45594799;-563284684526950585622\
    3 -77 45594797;40438509053092209705 -71 45594795;-410447921163365241111 -74 45594794;-1177\
    39601314235824521 -77 45594789;1165070255176100032857 -74 45594735;1314011629008698915735 \
    -74 45594733;-819849270233700321473 -75 45594731;6228319065716681370077 -75 45594730;-1129\
    272144243882340599 -77 45594728;1542116893016926020549 -73 45594725;95593555357683714393 -\
    76 45594723;-8668484471652513891487 -76 45594701;3857897645967133601721 -77 45594698;-1306\
    951739809625213879 -77 45594696;-2445428129777836561183 -77 45594693;95075801714710288939 \
    -73 45594691;394016480214514046635 -77 45594671;-234190859286353883161 -73 45594669;532626\
    075347347246777 -74 45594667;2624432954379275389569 -76 45594666;537862122672901014759 -7\
    4 45594664;518830635074007216487 -75 45594663;4492538341093448222941 -77 45594662;46820667\
    63399214795563 -76 45594661;-1500865816713876333747 -76 45594659;680120188287490429621 -7\
    6 45594658;681257246850988415265 -76 45594657;13060275696719 -50 45545903;-15553588414799 \
    -51 45545839;20272971174079 -51 45545807;29237323830859 -50 45545805;27631516612921 -50 45\
    545803;3647194356245 -51 45545802;35367190249731 -51 45545743;13441260626099 -50 45545741;\
    3387107092597 -47 45545739;10357569012021 -51 45545738;69678402835533 -51 45545736;-220472\
    21893 -51 45545711;15345458142225 -51 45545709;5010353157161 -50 45545707;36654120327377 -\
    50 45545706;-248246928407 -43 45545704;13422206749579 -51 45545703;-1537253970593 -51 4554\
    5647;2554232146921 -50 45545645;6152658534809 -50 45545643;5588117011269 -47 45545642;3182\
    4732503247 -50 45545640;-8162877416557 -49 45545639;19840348012889 -50 45545637;4903553974\
    1735 -51 45545615;-3103396708497 -49 45545613;-4148474878673 -49 45545611;144004919484405 \
    -51 45545610;62188437388385 -51 45545608;-2351363691575 -46 45545607;86348944838697 -51 45\
    545605;-25520241849633 -51 45545604;2213003082851 -48 45545583;9210981114781 -51 45545581;\
    3472691582909 -50 45545579;10967526917607 -49 45545578;64199335226227 -51 45545576;-521921\
    0182343 -51 45545575;32109699672187 -51 45545573;73678918839203 -51 45545572;-93179813920\
    3 -50 45545571;-4079803522815 -49 45545551;-13849764890377 -51 45545549;770129672581 -51 4\
    5545547;-47968438236537 -50 45545546;-75768388989553 -51 45545544;-25540894281437 -51 4554\
    5543;-12932605239353 -50 45545541;-11502455383967 -50 45545540;-33572280183479 -51 4554553\
    9;865009289197 -50 45545538;66118824104353 -51 45545519;284568396572871 -51 45545514;85762\
    925967631 -50 45545512;-33654106500181 -50 45545511;52021533745995 -50 45545509;3816434376\
    6895 -51 45545508;6298536078383 -50 45545507;8301224346251 -49 45545506;-3001323164889 -5\
    1 45544879;-8964501312441 -50 45544877;-5108327387431 -48 45544815;-41047016203433 -50 455\
    44813;11244205533507 -50 45544811;-251556278677 -49 45544783;1992573666885 -50 45544781;-2\
    755430478003 -51 45544779;278144952639 -48 45544687;5521083467899 -51 45544685;-1870709341\
    373 -51 45544683;-5634353456071 -49 45544623;-4498427886667 -48 45544621;57862422447139 -5\
    1 45544619;12211544477005 -51 45544618;56347207635 -50 45544615;20727216966773 -51 4554461\
    3;4114956202943 -51 45544591;-92738712462157 -51 45544589;-604128492657 -50 45544587;-1735\
    9478931903 -51 45544586;-19895860708691 -50 45544583;25590155808725 -51 45544581;-95292589\
    61363 -51 45544580;-13754406069955 -50 45544557;12541413009939 -50 45544555;-125859558847\
    7 -47 45544554;-4092478710409 -51 45544551;-12487172870769 -50 45544549;-17432447050047 -5\
    1 45544548;28664722248417 -51 45544527;-7440436974629 -48 45544525;-6905494610763 -50 4554\
    4523;12187830912805 -50 45544522;839437505643 -50 45544519;1443632332231 -49 45544517;1688\
    4350442823 -51 45544516;-10197817613467 -51 45544515;599334201031 -50 45544514;94014454295\
    45 -51 45544463;-17385092965941 -50 45544461;-2242513301645 -48 45544459;-9210314149297 -5\
    0 45544453;-274073079721 -48 45544452;9233614951129 -49 45544451;18165653633889 -51 455444\
    50;-32541278451417 -51 45543855;29494306769565 -50 45543853;72923444629797 -51 45543791;-7\
    3328266675287 -51 45543789;13265336201823 -51 45543787;36828293737557 -49 45543759;7824600\
    9703021 -48 45543757;354174256020031 -51 45543755;-21267527319693 -51 45543754;-4674042751\
    447 -48 45543695;88682664553769 -50 45543693;350349994678891 -51 45543691;133632467344985 \
    -50 45543690;-14118805470627 -50 45543688;-17831370265159 -51 45543663;217720679570113 -5\
    0 45543661;50390102934673 -50 45543659;166019286433125 -51 45543658;38992095464763 -51 455\
    43656;-59740300673541 -51 45543655;48770594430703 -51 45543599;18377113267673 -49 45543597\
    \x3b114223323856945 -50 45543595;-78693988958171 -51 45543594;-113593268013441 -51 4554359\
    2;76409992726389 -51 45543591;21092755189039 -50 45543589;-7074494410065 -49 45543567"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 2208).take 474) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.rows).drop
        160).take 474 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 160 474 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3093).take 147) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows.drop 21).take
        147 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 21 147 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 621
    (certificateNumeral% "119845523057889219809743983536247543647043365165743907332594693398508\
    5129652441086522773060924123619752805056711680951766522413872793114716494154532504888190\
    7593692044408812848836572980064555789472377093862724715293384261257299296448590146348979\
    5352669809600215003927735671651292513144494336145251104864084010")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 2208).take 474)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3093).take 147)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-439579074429107 -51 45543565;-671235\
    18806333 -51 45543563;53267898496767 -49 45543562;-97445052723663 -51 45543560;-1637697772\
    78955 -51 45543559;52749443962561 -49 45543557;-46819294453049 -51 45543556;8830254603121 \
    -50 45543535;155801417767693 -51 45543533;17640874843407 -49 45543531;81378255590807 -50 4\
    5543530;35584547340677 -51 45543528;209329833925083 -51 45543527;134388858354785 -51 45543\
    525;45173668448005 -51 45543524;-14954752856525 -51 45543523;-56269491441903 -51 45543503;\
    -5207421210319 -51 45543501;-14717039264983 -48 45543499;176362964498289 -50 45543498;-118\
    390032806105 -51 45543496;98183924755831 -51 45543495;141385469178091 -51 45543493;2637391\
    677559 -49 45543492;-9729685019017 -49 45543491;-43042744998745 -50 45543490;-894945158222\
    95 -51 45542895;-21857324163543 -50 45542831;-28661738082729 -50 45542767;-34707351730241 \
    -51 45542765;-1395098102959 -48 45542763;-3644557957567 -50 45542735;2916937302579 -51 455\
    42733;-3490760449307 -51 45542731;163413743723 -48 45542671;19709717888335 -51 45542669;-9\
    529994313839 -51 45542667;36182330025597 -51 45542639;5988423889977 -51 45542637;-20754128\
    798849 -51 45542635;-73750309948327 -51 45542575;-9006066186597 -51 45542573;-198176789791\
    53 -51 45542571;-8556779427751 -50 45542570;-10724084011833 -50 45542568;-20655948790089 -\
    50 45542567;5993494025241 -51 45542565;6676144383583 -50 45542543;3372084475587 -49 455425\
    39;9366492562373 -50 45542538;-4969940344157 -51 45542536;43081185310099 -51 45542535;2425\
    6854612911 -51 45542533;-9383026793403 -48 45542511;6905367931367 -50 45542509;-3495580482\
    77 -45 45542507;-7290998453339 -51 45542506;5542864662059 -50 45542504;-21331041695469 -5\
    1 45542503;21516845028121 -51 45542501;47820998739 -49 45542500;2482897138555 -48 45542499\
    \x3b-86619401829949 -51 45542447;-4527781585865 -50 45542445;-9114635575993 -49 45542443;-\
    2420739445675 -51 45542442;-1206437379335 -49 45542440;26401920323003 -51 45542439;-557682\
    35008685 -51 45542437;27150171910349 -51 45542436;-21338491110737 -51 45542435;-3035790077\
    979 -50 45542433;-1024726357769 -46 45542415;29927681461203 -51 45542413;-19745126068317 -\
    51 45542411;-12542920465325 -51 45542405;11063890387611 -51 45542404;6443770688681 -51 455\
    42403;1003574090145 -48 45542401;18497168626237 -50 45541871;-12738008205489 -50 45541807;\
    -40002610686555 -50 45541743;-23017212535445 -50 45541741;75564488648651 -51 45541739;3478\
    6305169279 -51 45541711;-44507504402687 -51 45541709;7125332462619 -50 45541707;1438156180\
    3711 -51 45541706;79825505680797 -51 45541647;-18571445817039 -50 45541645;31582976907225 \
    -51 45541643;108341554880049 -51 45541642;61238783793775 -51 45541640;56834393384001 -50 4\
    5541615;-13256638335965 -50 45541613;9039466007421 -49 45541611;10500928983927 -50 4554161\
    0;-392842040301 -51 45541608;3990022688215 -49 45541551;1999467691379 -48 45541549;2689673\
    16126355 -51 45541547;34021512232539 -50 45541546;-1064754964305 -50 45541544;663118399911\
    9 -51 45541543;51618108600005 -50 45541541;-51011675987861 -51 45541519;2886476744003 -49 \
    45541517;-21167316356077 -51 45541515;32766329305861 -51 45541514;61162301973981 -51 45541\
    512;-22947940834499 -50 45541511;-34436025256837 -50 45541509;-22396988027445 -50 45541508\
    \x3b-41287977118025 -50 45541487;5867871617131 -51 45541485;53676188555651 -51 45541483;-1\
    0498945328205 -50 45541482;5741630386723 -48 45541480;-1543879272803 -46 45541479;57672611\
    552711 -50 45541477;56250743569177 -50 45541476;17480866142695 -50 45541475;1759629648998\
    3 -49 45541423;-17455024773073 -50 45541421;101478647860805 -51 45541419;195373301908197 -\
    51 45541418;16995589318839 -49 45541416;-43901760467045 -51 45541415;3636271681617 -51 455\
    41413;69213794287339 -51 45541412;58951683218417 -50 45541411;34322565588977 -51 45541409;\
    102339779050517 -51 45539759;-83016716467277 -51 45539663;-187979554204315 -51 45539661;16\
    825408183695 -49 45539658;-38302153282257 -51 45539599;-69412414656195 -51 45539597;-43517\
    839465175 -51 45539594;10814758695667 -50 45539592;25825021306681 -51 45539565;-8767887325\
    685 -48 45539562;-1984343767641 -50 45539560;97294392836199 -51 45539503;41937973429767 -5\
    0 45539501;-205253559695235 -51 45539498;11597780863843 -50 45539496;15132564869753 -51 45\
    539495;3633454738675 -51 45539493;-44829699995633 -51 45539471;-82977825940231 -51 4553946\
    9;42797796463583 -50 45539466;52706747758329 -51 45539464;-20280486195437 -50 45539463;138\
    57900079903 -50 45539461;20077243705161 -51 45539460;-48005816414553 -50 45539439;-1281184\
    78454091 -51 45539437;99008359951985 -51 45539434;-43249047984677 -50 45539432;-1681371819\
    287 -50 45539431;-32302753859055 -49 45539429;14252238550099 -49 45539428;56219529491619 -\
    51 45539427;-85512109077 -50 45537711;-3478719103635 -48 45537647;-10454947242637 -50 4553\
    7615;-11938166197605 -51 45537613;4543596606231 -50 45537611;10054943506861 -51 45537610;7\
    09082382799 -48 45537549;10827653725041 -50 45537547;-5424711034483 -49 45537546;822586665\
    3389 -51 45537519;-7273823624547 -51 45537517;-21031162954373 -51 45537515;-1750541265592\
    1 -51 45537514;954825404537 -50 45537512;37094762796949 -51 45537511;-5128216381737 -50 45\
    537455;-771478706353 -48 45537453;-7772716946109 -51 45537451;-102353341237 -51 45537450;1\
    507166358571 -48 45537448;-7663944666609 -50 45537447;19173493808801 -51 45537445;12005712\
    167245 -49 45537423;12185147415065 -51 45537421;10882637637859 -51 45537419;-484629415995\
    9 -49 45537418;2384769249247 -49 45537416;12115452880787 -49 45537415;-10628202581565 -50 \
    45537413;14329458308711 -50 45537412;14326125696273 -50 45537359;4464919348227 -50 4553735\
    7;1770156008745 -49 45537355;-29610472107073 -51 45537354;21722205910139 -51 45537352;8230\
    236876013 -51 45537351;1840137837701 -50 45537349;-6724382061629 -50 45537348;-15002348620\
    651 -49 45537346;-19613946912353 -51 45537327;-1930395011299 -51 45537322;343322820207 -4\
    8 45537320;-3701519600623 -50 45537319;2213709018763 -50 45537317;-7268504639777 -50 45537\
    316;3197028790725 -51 45537314;2292043286807 -48 45527471;-2755038094243 -50 45527407;1774\
    9580094165 -49 45527405;-3130304342363 -49 45527403;-26889204510765 -51 45527215;-18309140\
    050153 -51 45527213;-492109963627 -51 45527211;6810736225053 -51 45527210;5927972951279 -5\
    1 45527205;28506498749531 -50 45527149;-51774535685713 -51 45527147;-103508078555 -44 4552\
    7146;53117979235945 -51 45527141;50012928066189 -51 45527119;-4437876569197 -51 45527117;-\
    24003738829067 -51 45527115;-72561174699683 -51 45527114;3387238146417 -49 45527112;586256\
    68158697 -51 45527111;-36613205226453 -51 45527109;31109358003649 -51 45527107;34639913719\
    371 -51 45527106;-445573258813 -45 45481455;-56368246880477 -51 45481295;-78222779729147 -\
    51 45481293;23363966636033 -50 45481290;-26303372081931 -51 45481231;-8140501459349 -50 45\
    481229;35853373652347 -51 45481227;533127600081 -46 45481226;-12075139637949 -49 45481224;\
    -2244329805033 -46 45481167;2395216960101 -51 45481162;-3119748375299 -51 45481160;-291844\
    9332041 -49 45481158;-13551085100495 -50 45481103;27725923281961 -50 45481101;-95657784346\
    33 -49 45481099;-4228596966659 -50 45481098;23543469092591 -51 45481096;6820644371047 -51 \
    45481094;31878713928215 -51 45481039;-14793164147611 -50 45481037;29217992320249 -50 45481\
    035;15912078631755 -51 45481034;-8178899685303 -50 45481032;-9896595039723 -50 45481030;-1\
    462489560721 -50 45480975;10852960995853 -48 45480973;-3401700209753 -49 45480971;-7622848\
    2336119 -51 45480970;-28529479487241 -51 45480968;116555019313 -50 45480966;7585198656376\
    9 -51 45479407;20284809072403 -51 45479343;39752763390075 -49 45479341;23263466624481 -50 \
    45479279;31637832174915 -51 45479277;-22394849198279 -49 45479275;22636813579655 -51 45479\
    247;69164144052859 -51 45479245;57207223815883 -51 45479243;26009029832953 -51 45479242;-9\
    8311974787859 -51 45479183;28253408049105 -51 45479181;107878404255175 -51 45479179;-44610\
    951473227 -50 45479178;2164716761083 -47 45479176;54689788480499 -51 45479119;186760708997\
    159 -50 45479117;48151326893341 -51 45479115;13832587485919 -48 45479114;16541896052059 -5\
    0 45479112;22439493329387 -49 45479110;-23571841384743 -50 45479087;62110526618143 -51 454\
    79085;-59972687845951 -51 45479083;-742653967435 -44 45479082;-19936325953557 -51 45479080\
    \x3b-78629948336767 -51 45479078;-6272439514379 -49 45479077;-61763317110567 -51 45479055;\
    43583448609749 -51 45479053;-18021334011623 -49 45479051;33784116523107 -50 45479050;61342\
    748677913 -51 45479048;20156180532735 -50 45479046;-8048468283171 -49 45479045;22543568625\
    835 -51 45479044;1944387906369 -50 45479023;119765755494739 -51 45479021;82551172654397 -5\
    1 45479019;120958418744517 -51 45479018;-3528345026127 -51 45479016;132536423993369 -51 45\
    479014;-6201575227293 -51 45479013;24915047644105 -51 45479012;-15984599911665 -51 4547899\
    1;-21887559514651 -49 45478989;59482322731325 -51 45478987;-36194341289333 -50 45478986;53\
    311373462901 -51 45478984;9614271845107 -51 45478982;-68706222051199 -51 45478981;92494247\
    15325 -50 45478980;7656498261755 -51 45478979;-66318167743567 -51 45478978;-3802505981810\
    7 -51 45478927;18563680494617 -48 45478925;5719180866227 -48 45478923;-110819350472077 -5\
    1 45478922;-66870835937731 -51 45478920;18709650460963 -51 45478918;3270960500955 -49 4547\
    8917;17067973238925 -51 45478916;16372367603915 -51 45478915;10588194871031 -51 45478914;-\
    34095110243305 -51 45478383;-438131793740695703273 -72 45478223;-10558661941541225622991 -\
    76 45478221;9506005167313647763543 -76 45478218;7310399984365094440329 -77 45478159;-17509\
    677026986126027425 -77 45478157;-161468412428317 -51 45478155;-8064469730510738690727 -76 \
    45478154;17615054250799382694901 -77 45478152;-2516947021611375667965 -76 45478095;-326913\
    4828072194003631 -74 45478090;-17207216654614666972677 -77 45478088;-46286883770751 -51 45\
    478086;-7273242726458818328915 -77 45478031;-2529343930690289512361 -74 45478029;967136758\
    8750036768669 -77 45478027;-128028452921483885095 -70 45478026;886143174484295140275 -73 4\
    5478024;-2279428498456127073949 -75 45478022;610853584529536266375 -76 45478021;1535010444\
    8649991668767 -77 45478020;-401849482518263380109 -75 45477967;-4845203364310022641045 -7\
    6 45477965;1106536862216418301821 -76 45477963;-34794689595671399068947 -77 45477962;-2965\
    278319944485757701 -76 45477960;-1974954351912682314611 -74 45477958;117381203505002504595\
    5 -74 45477957;1108510241208890286307 -74 45477956;-1591893296716801031311 -77 45477955;10\
    77594071689494892997 -76 45477954;565186355117 -48 45473263;-56828560234507 -50 45473199;1\
    9675774083481 -50 45473197;-13173596097901 -49 45473135;-215733369550071 -51 45473133;-778\
    0948759265 -48 45473131;-148922608818397 -51 45473103;-53388478484851 -51 45473101;-452098\
    16233297 -51 45473099;45419619979421 -51 45473098;21029120549565 -50 45473039;521177682970\
    31 -49 45473037;19063339126371 -51 45473035;-65597287899273 -50 45473034;118835577972003 -\
    51 45473032;-176280773963929 -51 45472975;82369045962583 -51 45472973;-124653783549495 -5\
    1 45472971;56135078153315 -51 45472970;51763079136177 -51 45472968;-18274633660413 -50 454\
    72966;-46912019922055 -51 45472943;15729064665377 -51 45472941;-32780737290789 -51 4547293\
    9;-63621876346175 -51 45472938;14151914115443 -51 45472936;-13972472341973 -49 45472934;40\
    374892416225 -51 45472911;10139945143875 -49 45472909;-183757131268727 -51 45472907;182676\
    8164911 -50 45472906;21950697199003 -51 45472904;-79139205252469 -51 45472902;-27871743311\
    137 -51 45472901;-26428071498057 -51 45472900;-40545348861723 -51 45472847;-1534550336343 \
    -50 45472845;-11224656318973 -50 45472843;10260266877113 -51 45472842;58363352962539 -50 4\
    5472840;-12986468037907 -51 45472838;-31020503365459 -51 45472837;-3706040079907 -50 45472\
    836;-17514428351517 -50 45472834;-936706671585 -48 45472815;-67545744569573 -51 45472813;-\
    30280570241799 -51 45472811;-18540564977305 -50 45472810;16761962113295 -50 45472808;-7037\
    3248681125 -51 45472806;-3891698443439 -50 45472805;1727305999609 -51 45472804;52272157805\
    1 -50 45472802;-9190521869751 -51 45472783;16127721750399 -50 45472781;-12341117383833 -5\
    0 45472779;-25534142486289 -50 45472778;46300189215045 -50 45472776;-25818701898817 -49 45\
    472774;-33772502590463 -51 45472773;347901589397 -47 45472772;3618450310545 -49 45472770;-\
    1863747706419 -49 45472769;635502733681 -46 45472768;-294295188860621 -51 45472239;-270613\
    053379425 -50 45472175;55037025095275 -51 45472173;-13047411210925 -51 45472111;-119621396\
    696411 -51 45472109;-1154844992835 -47 45472107;-216468974389835 -51 45472079;-42231763039\
    6423 -51 45472077;2750667792057 -51 45472075;4342200160705 -48 45472074;-318426231026767 -\
    51 45472015;-87723166794271 -50 45472013;10716323733727 -47 45472011;-217491195726003 -51 \
    45472010;-79522465093083 -50 45472008;-152570023948667 -50 45471951;-104356358032995 -50 4\
    5471949;191085756699223 -51 45471947;-54120011246255 -50 45471946;55325824453257 -51 45471\
    944;46233506372813 -51 45471942;-15757239857883 -48 45471919;-193753400487879 -50 45471917\
    \x3b2752312926983 -50 45471915;-56011636368929 -50 45471914;-127081087927053 -51 45471912;\
    27972642777039 -51 45471910;6665420506431 -47 45471909;-25391947535275 -49 45471887;-98706\
    11566547 -51 45471885;-15923074800917 -49 45471883;-49002728079961 -50 45471882;-409736634\
    28175 -51 45471880;-74192059315485 -50 45471878;-111327950218757 -51 45471877;-90901349671\
    813 -51 45471823;-85581671726253 -50 45471821;-13414988989643 -48 45471819;-3539175670555\
    7 -49 45471818;29742275438917 -51 45471816;-88166806684625 -51 45471814;11500024183045 -5\
    0 45471813;-6411012810965 -50 45471812;-12378833196793 -47 45471791;-45107158383903 -50 45\
    471789;-167798363367507 -51 45471787;-9847386131019 -48 45471786;-46119769746661 -50 45471\
    784;-24005817713873 -50 45471782;13746646946083 -50 45471781;-7210819835033 -49 45471780;6\
    600516997387 -50 45471778;3213644571277 -51 45471777;9190525055875188096509 -76 45471151;7\
    331307011308895240117 -76 45471149;6891893734871322163043 -76 45471085;-955501855764666550\
    5041 -77 45471083;33125554471670736473455 -77 45470895;5648098143599957700451 -77 45470893\
    \x3b-2963466067086287470331 -76 45470891;-31282332241101 -50 45470890;-10357874220477 -50 \
    45470885;1343541286994379691217 -77 45470863;2683603740026486096431 -74 45470861;-25724526\
    517489841047847 -77 45470859;-6644601300724708287155 -76 45470858;19229180780857655053905 \
    -77 45470856;36858041079534773898265 -77 45470853;6573236509466128821901 -76 45470852;8720\
    210718644241454151 -76 45470799;1282508474386195528985 -72 45470797;-144871929599615209961\
    17 -77 45470795;-14191930525615788658685 -77 45470794;-24988120082645262019659 -77 4547079\
    2;-1525133872258275019435 -76 45470790;-654994781590601710873 -77 45470789;381817558837094\
    85261841 -77 45470788;2679117505234632013689 -77 45470786;14205816214161620675653 -76 4547\
    0733;-960086348287101988161 -75 45470731;4403280632317742477559 -77 45470725;1731093641202\
    3012541577 -77 45470724;9435218067326453038773 -77 45470722;1165740650309862962731 -76 454\
    70720;8504615151856137589123 -77 45470127;-25451139859516034723483 -77 45470125;2778501730\
    7648113032421 -77 45470061;19589865874938974193875 -77 45470059;-15310205782479721667221 -\
    77 45469871;10113492152976724205481 -76 45469869"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 2682).take 490) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.rows).drop
        122).take 490 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 122 490 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3240).take 45) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows.drop
        168).take 45 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 168 45 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 535
    (certificateNumeral% "158780342118113951645974400718289860394328459946083130843421066658760\
    62154778067445661450922768236352528057180727174834482559387950029376168")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 2682).take 490)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3240).take 45)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5033209875488595308377 -75 45469867;\
    -8277682108945128901485 -77 45469866;2965950698994685171351 -75 45469861;-1617522569131193\
    1917871 -76 45469839;-8548184619310772736163 -74 45469837;-41715055686783691316127 -77 454\
    69835;1882665242241144663531 -74 45469834;-36826891765565 -49 45469832;-473548032421283202\
    78441 -77 45469829;912683678370004125335 -74 45469828;18162633168405517057013 -77 45469775\
    \x3b702053953898195550249 -73 45469773;612153570108800004289 -74 45469771;1332809886892337\
    3873131 -77 45469770;-18050583879718962796679 -77 45469768;-441034584283750873149 -73 4546\
    9766;-6710219853547821370831 -75 45469765;-3003433548644396150193 -75 45469764;-4644093501\
    175625049183 -76 45469762;-2896223608559 -50 45469167;-4293547817677 -51 45469007;-1026526\
    64457057 -51 45469005;136280531580111 -51 45469002;111464265629611 -51 45468943;9887702776\
    5497 -51 45468941;8566928027219 -50 45468939;-77052166865315 -51 45468938;-69743531049131 \
    -51 45468936;43815299413277 -51 45468879;133595508363375 -50 45468874;110806931130989 -51 \
    45468872;9334953005645 -48 45468870;-25940648854647 -50 45468815;-6442700091539 -51 454688\
    13;-16011747022175 -49 45468811;-1514625206389 -46 45468810;2366861583387 -51 45468808;-14\
    878233015331 -49 45468806;-19356397149413 -50 45468687;8476605282939 -49 45468685;32634640\
    36355 -50 45468683;-1051231570663 -48 45468682;-54138185481463 -51 45468680;-4719519756021\
    1 -51 45468678;-9480681264633 -50 45413807;-31736001967189 -50 45413805;-40313003216919 -5\
    1 45413743;15098042113951 -51 45413741;29558061148583 -51 45413739;4730004624635 -51 45413\
    711;13135122082727 -50 45413709;1386351395333 -48 45413707;-7224774188769 -50 45413551;-21\
    603525525779 -50 45413549;-9194662696561 -48 45413547;-1189125412443 -51 45413546;-8833317\
    9839341 -51 45413541;-36807791265161 -51 45413519;-23291299039533 -51 45413517;-2858079532\
    605 -47 45413515;6529906100991 -50 45413514;-110036696022867 -51 45413509;-50906101049905 \
    -51 45413508;-417050995643 -50 45413485;24851067504359 -51 45413483;28046301913 -51 454134\
    82;20527616188217 -49 45413477;7663782563815 -51 45413476;-14422814980875 -49 45413455;538\
    49202353231 -51 45413453;-1609556480709 -49 45413451;6676934112049 -50 45413450;-272080422\
    32971 -49 45413445;-87171919139229 -51 45413444;-4277208200749 -51 45413443;-1344205004353\
    7 -50 45413442;-60452149425387 -50 45413391;-1707885422613 -50 45413389;-44634285851089 -5\
    0 45413387;-110013925889255 -51 45413381;-81812739791963 -50 45413380;32462547409025 -51 4\
    5413379;-32341078354181 -51 45413378;84157312186711 -51 45412687;14966149308691 -51 454126\
    85;55008714790567 -50 45412682;-8117652093041 -50 45412623;9541187321603 -51 45412621;5360\
    178542017 -49 45412618;16132446231959 -49 45412616;-25609471379867 -51 45412495;-124363300\
    0169 -51 45412493;63897624868705 -50 45412491;80385567939183 -50 45412490;32904439412679 -\
    51 45412488;7147732152397 -49 45412485;86050013778029 -51 45412484;-5245224396243 -51 4541\
    2431;-68249188241 -48 45412429;13733685428597 -49 45412427;50037411747689 -50 45412426;-44\
    85515003933 -51 45412424;-56848345454069 -51 45412421;41931090941267 -50 45412420;30053498\
    131433 -50 45412419;14087965339245 -50 45412418;1022338359555 -51 45407727;21258098613215 \
    -51 45407663;-20143025620703 -51 45407599;-11338393452875 -51 45407567;-3059997747121 -49 \
    45407565;-4635496246699 -50 45407563;-42475542512213 -51 45407503;-4844409759047 -51 45407\
    501;-11473907872285 -50 45407499;-6918845817923 -50 45407498;7299630393257 -51 45407496;-7\
    539705591617 -50 45407407;461631882271 -50 45407405;7527555450491 -51 45407403;50008837061\
    481 -51 45407400;-44171917066083 -51 45407375;7280808509107 -51 45407373;-12583024128847 -\
    50 45407371;-32507153303737 -51 45407370;-15671183979509 -50 45407368;-896835015299 -48 45\
    407365;5451044608803 -49 45407364;-64296479342785 -51 45407311;-19526620457285 -50 4540730\
    9;-9477053109445 -50 45407307;-3310542102393 -51 45407306;-13336168782247 -51 45407304;-48\
    673109505 -50 45407301;-3894285909965 -51 45407300;-187715039915 -49 45407298;-12665283290\
    103 -51 45407279;157892818511 -51 45407274;-5365115616539 -51 45407272;830961836091 -46 45\
    407269;-20686114318265 -51 45407268;-6895126168729 -49 45407266;14121508257345 -50 4540724\
    7;29868635538623 -51 45407245;-279640045693 -47 45407243;8904966144487 -50 45407242;-49100\
    14632355 -50 45407240;1375915322657 -48 45407237;-2482715595163 -47 45407236;203759541755 \
    -46 45407234;-13358994877913 -51 45407233;-34120592959 -45 45407232;18537768353919 -49 454\
    05679;50246297903245 -50 45405615;-12653805087087 -51 45405613;-131491600239745 -50 454055\
    51;-12104188463697 -50 45405549;-39196955093175 -50 45405547;-2242289127307 -48 45405519;-\
    6475069604741 -47 45405517;-16343633551751 -49 45405515;-303030919027713 -50 45405455;-336\
    056290003677 -51 45405453;-95577518219379 -51 45405451;-1136592847477 -44 45405450;-155073\
    50504555 -51 45405448;-92265341572313 -50 45405359;-16602327277109 -51 45405357;3045324148\
    48851 -51 45405355;-1272869232425 -50 45405354;-101379633554879 -49 45405352;-478108414744\
    93 -49 45405349;-426467218460677 -51 45405327;-115325284933475 -51 45405325;7412832065792\
    5 -50 45405323;-117473812951465 -51 45405322;17694679471687 -51 45405320;57512442286971 -5\
    0 45405317;-161403433852139 -51 45405316;-256483124965917 -51 45405263;17097446342065 -51 \
    45405261;210096148524537 -51 45405259;-107778088096723 -51 45405258;-604842089219559 -51 4\
    5405256;-82648953849301 -49 45405253;153131415102535 -50 45405252;-38780475215867 -51 4540\
    5250;-489426964380461 -51 45405199;-206784791297671 -50 45405197;-187956119909531 -51 4540\
    5195;-13916319949791 -51 45405194;-11873257197829 -47 45405192;-604330739839299 -51 454051\
    89;-96305309944911 -51 45405188;-927556367360879 -51 45405186;47257393841007 -51 45405184;\
    8134797282297 -50 45404589;-2020315353003 -51 45404429;-72651063744295 -50 45404335;-23131\
    5409772529 -51 45404333;-118222966636907 -51 45404330;403885526277339 -51 45404328;-550052\
    87757975 -51 45404325;24793288337321 -50 45404303;-81179032787071 -50 45404301;-2319902665\
    73957 -51 45404299;-6593225699103 -50 45404298;199589935542123 -51 45404296;-4967522071565\
    9 -49 45404293;124423828900047 -51 45404292;-258172958244287 -51 45404237;-16693366881391 \
    -51 45404232;-87496552017519 -49 45404229;-246809675776619 -50 45404228;-54872590603113 -5\
    0 45404226;-31252355198369 -51 45346287;-5869638018463 -51 45346127;14995728667695 -51 453\
    46125;-26473579305063 -50 45346031;-305917961821 -47 45346029;6023357777447 -51 45346027;-\
    49268437506121 -51 45346026;-1348939456327 -47 45346023;-35353816903255 -51 45345999;-1610\
    950044997 -47 45345994;-20080335239173 -51 45345991;-6287218456951 -51 45345935;-332590661\
    08475 -51 45345933;17140632489347 -50 45345931;-3921262529025 -50 45345930;-3767062116035 \
    -47 45345927;10286758960007 -50 45345926;-2519018090459 -48 45345925;22952949109539 -51 45\
    345924;-27227596586151 -51 45345903;-25585338438013 -51 45345898;-55155731056167 -51 45345\
    895;-25385066794487 -51 45345894;-6323624101819 -51 45345892;1871465488371 -49 45345891;-7\
    3310664721231 -51 45345807;8203123197689 -51 45345805;-20509261883411 -51 45345803;-265255\
    79232041 -51 45345802;-91833831214297 -51 45345799;-1063376408733 -47 45345798;-7376453701\
    7127 -51 45345797;13283938672995 -50 45345796;-25239935539895 -50 45345795;2668083641191 -\
    50 45345793;-8282378980773 -50 45345792;9002673460417 -50 45344175;58104895600169 -51 4534\
    4173;38385899303525 -51 45344109;-8558986930007 -48 45344077;-2063502349097 -48 45344075;3\
    7563525696037 -50 45343951;-128436677563879 -51 45343949;15345365177171 -49 45343947;-3853\
    2099222533 -51 45343946;9483960590713 -51 45343943;-16119814127917 -49 45343942;2219588919\
    6509 -50 45343917;76076787951763 -51 45343915;77395667113883 -51 45343910;-12078503344047 \
    -47 45343855;-20602823424579 -49 45343853;23699694359921 -51 45343851;-19959798486755 -51 \
    45343850;-102912493959949 -51 45343847;-76599372798889 -50 45343846;19928439087629 -51 453\
    43845;-432809902021 -44 45343844;-32489030626753 -51 45343843;-11906975453887 -50 45343757\
    \x3b41694266796989 -51 45343755;-10954034087627 -50 45343754;-56012355911739 -50 45343750;\
    17041402078645 -50 45343749;-107557517001495 -51 45343747;-36585110270691 -51 45343744;787\
    6993903937 -51 45087151;-43758534577 -47 45087085;5087823427141 -50 45086991;349271421085\
    7 -50 45086989;11608079301143 -50 45086987;37816317649703 -51 45086985;77122637394369 -50 \
    45086984;27175013191629 -51 45086927;2276404117227 -50 45086925;-13692514253607 -51 450869\
    23;-19087364129811 -50 45086921;40073699115271 -49 45086920;101485540067 -48 45086919;3360\
    4936676515 -51 45086918;-9152490391239 -50 45086893;290011564415 -45 45086891;-24213197215\
    189 -49 45086888;-26159118450979 -51 45086886;17501663525241 -50 45086885;25867416533973 -\
    51 45086831;23024236440443 -51 45086829;-12836131113211 -51 45086827;71077003180693 -51 45\
    086825;74019683132161 -51 45086824;19250863933921 -51 45086823;1392824722093 -47 45086822;\
    -12665767345157 -51 45086821;1703076899373 -50 45086820;3717351623435 -49 45086819;-168172\
    71806365 -51 45086767;-14969714836659 -51 45086765;-6915365637437 -51 45086763;84753908699\
    823 -51 45086761;62843435682381 -51 45086760;8823871200501 -50 45086759;895150189931 -49 4\
    5086758;-651349544263 -51 45086757;7035850891227 -50 45086756;8025906623093 -51 45086755;-\
    4198959626257 -51 45086754;1915910925669 -50 45086753;-3256866871675 -49 45084143;-4410052\
    8350971 -51 45084079;-29360365239683 -51 45084015;-42565578981607 -51 45084013;34911795768\
    7 -48 45084011;6903832854753 -49 45083919;-9245320746207 -50 45083917;26259885391419 -51 4\
    5083915;21608660369691 -50 45083887;-6570327591029 -51 45083885;21752134769101 -51 4508388\
    3;-1986198906665 -50 45083855;-153044656989 -46 45083853;3946979093375 -50 45083851;227386\
    1897023 -50 45083823;4230795746699 -51 45083821;26494276688981 -51 45083819;-719264144211\
    7 -51 45083816;7045662274051 -50 45083815;25428816974781 -51 45083814;24140564387681 -51 4\
    5083813;34165566399723 -51 45083791;-3370833484591 -49 45083787;6817790134969 -51 45083784\
    \x3b15302767098295 -51 45083783;-3476862814133 -51 45083782;-9885243118287 -51 45083781;-1\
    4609999328203 -50 45083759;-1845635488377 -49 45083757;-47375425330857 -51 45083755;-32196\
    9378945 -46 45083752;-5097704842949 -51 45083751;13074924619277 -51 45083750;-377711201485\
    35 -51 45083749;-20141065143557 -51 45083748;-36387464216735 -51 45083747;-50222557107105 \
    -51 45083695;-3037601657785 -51 45083693;-37038893504775 -51 45083691;-2450408635103 -49 4\
    5083688;6280595609997 -49 45083687;6381869474315 -49 45083686;1532316903389 -51 45083685;-\
    3824337502231 -51 45083684;-5255503775219 -48 45083683;5426468807585 -50 45083681;11357712\
    19385 -51 45083663;-27670202282589 -51 45083661;20767248070581 -51 45083659;1643345277232\
    3 -51 45083653;-573395654977 -49 45083652;1845312879873 -50 45083651;-244507657995 -49 450\
    83649;-153251089525 -43 45083119;-74542716160645 -51 45083055;-26054066734643 -49 45082991\
    \x3b-18091654533557 -49 45082989;10617641190257 -50 45082987;-78031238008603 -51 45082927;\
    13333978350425 -51 45082925;-263540630598977 -51 45082923;-25090247692407 -51 45082895;-38\
    392484578717 -51 45082893;-50683367675517 -50 45082891;38462451881863 -51 45082889;2305135\
    0419759 -49 45082888;-4737053875029 -51 45082863;-16483567839923 -51 45082861;218832713885\
    91 -51 45082859;-10095929252303 -50 45082857;-23487982668813 -50 45082856;83630884504553 -\
    51 45082831;-66841166415431 -51 45082829;14964515002155 -50 45082827;-83273443117907 -50 4\
    5082825;81239790765807 -50 45082824;18089504152603 -51 45082823;37217350389575 -51 4508282\
    2;-23418929108955 -51 45082799;-64552029207513 -51 45082797;13956857803875 -50 45082795;93\
    03385230683 -50 45082793;52348118798927 -51 45082792;16668482483461 -50 45082791;791698039\
    37503 -51 45082790;-3534648365431 -48 45082789;-18849814788877 -50 45082767;-271144466780\
    9 -50 45082765;7407236769139 -51 45082763;-1254827432751 -49 45082760;19221702771097 -51 4\
    5082759;23468965953853 -51 45082758;35074088147463 -51 45082757;-10736037243147 -49 450827\
    35;6616633628493 -51 45082733;-3979848985101 -50 45082731;-1733492366521 -46 45082729;1109\
    3160261125 -48 45082728;2388854623583 -51 45082727;7004126871341 -51 45082726;-53646901880\
    119 -51 45082725;7736992363159 -49 45082724;-18217253537913 -51 45082723;-44583905657319 -\
    51 45082671;3118805365777 -49 45082669;-50000504865503 -51 45082667;2539693918779 -46 4508\
    2665;43506211251483 -50 45082664;7575030891469 -51 45082663;7848115076791 -49 45082662;-14\
    317392195655 -48 45082661;48545791496513 -51 45082660;-16446437878919 -50 45082659;-335663\
    7580361 -49 45082657;10968357604923 -50 45070767;-755029913121 -51 45070701;5578125938239 \
    -50 45070639;7481873027319 -50 45070635;17478868661093 -50 45070607;-27438384594571 -50 45\
    070605;-2683867857877 -49 45070603;-18486953123523 -50 45070601;35677139907629 -50 4507060\
    0;-1563734439965 -49 45070573;846156175759 -51 45070569;-2823049482379 -49 45070568;600987\
    0558073 -51 45070543;-15961209208291 -51 45070541;1008382640289 -49 45070539;-376400108639\
    21 -51 45070537;17285636803955 -51 45070536;-24920433787055 -51 45070535;18768598600199 -5\
    1 45070534;10389526191511 -50 45070511;-12067441352189 -51 45070509;3768012033455 -51 4507\
    0507;6692127864919 -51 45070505;11071722121685 -49 45070504;-7202120979223 -51 45070503;56\
    24564625035 -48 45070502;13035036396335 -51 45070501;-977972480933 -48 45070447;-133243116\
    6351 -51 45070445;-2661639202369 -50 45070443;-3230944949423 -48 45070441;-288779923961 -4\
    9 45070440;-9701445432203 -49 45070439;-15675618281913 -51 45070438;-17298019459845 -50 45\
    070437;-8885067298729 -51 45070435;9951498618171 -50 45070413;-8693831423919 -51 45070409;\
    -1577203723719 -51 45070408;22480644338669 -51 45070406;10044842417067 -50 45070405;-16802\
    967221477 -51 45070403;1194729968445 -46 45070383;-479059510881 -51 45070381;-133566318243\
    41 -51 45070379;-877919808025 -50 45070377;53406764183515 -51 45070376;5883399550331 -49 4\
    5070375;2666260368781 -49 45070374;612253227263 -48 45070373;44174066156055 -51 45070371;1\
    4670795375097 -51 45070370;1123812111599 -48 45070369;-18125878150573 -50 45067759;-176602\
    698167393 -51 45067695;23363966636033 -50 45067693;-13276652922083 -51 45067631;-102751093\
    534991 -51 45067629;-183590314203 -50 45067627;-13551085100495 -50 45067567;2772592328196\
    1 -50 45067565;-9565778434633 -49 45067563;-8330062999977 -51 45067535;-142829861834557 -5\
    1 45067533;-23703895405799 -51 45067531;-102685660310211 -51 45067503;-7795101889313 -48 4\
    5067501;-1929984320583 -50 45067499;-50522472135519 -51 45067471;-10001766738887 -48 45067\
    469;13032666262617 -50 45067467;-44802339046807 -50 45067439;-13912289796387 -48 45067437;\
    -92955584891403 -51 45067435;-4228596966659 -50 45067433;6402942457389 -51 45067432"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 3172).take 509) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.rows).drop
        100).take 509 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 100 509
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3285).take 58) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows.drop
        213).take 58 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 213 58 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 567
    (certificateNumeral% "663665120586112688106352082855901504084253808719951376229749446672970\
    0541883962185714353619501255849082817344471442455277173029945266401418562431770346840540\
    1933876711114572270575685111629415868384926722652460998685580282355459219644965530857818\
    592400338059264")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 3172).take 509)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3285).take 58)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "27193477872339 -51 45067431;300711662\
    83755 -49 45067430;30173170905397 -51 45067429;-3009915265937 -49 45067375;-5451470680103 \
    -48 45067373;-1341322443633 -47 45067371;23543469092591 -51 45067369;45260018258881 -51 45\
    067368;-87614196755913 -51 45067367;-66739472726703 -51 45067366;-6836751203877 -50 450673\
    65;-64162417014051 -51 45067363;-79818995651701 -50 45067311;-111932535331 -49 45067309;-8\
    2971188170015 -51 45067307;6820644371047 -51 45067305;-7044204477275 -51 45067304;34920552\
    45961 -51 45067303;-11340217292515 -50 45067302;10762568722091 -50 45067301;-2834895603513\
    3 -51 45067299;-31747111796471 -51 45067297;-15718484616447 -51 45067279;-14320357609409 -\
    49 45067277;-9579570297685 -50 45067275;-59961914211349 -51 45067269;-2148627337631 -46 45\
    067267;-11788469416821 -51 45067265;37848277722803 -50 45066735;-181904300185031 -51 45066\
    671;26009029832953 -51 45066669;28558534318357 -50 45066607;50685988685541 -51 45066605;31\
    69338376139 -48 45066603;-18068329509553 -50 45066543;178237137223 -50 45066541;-244435038\
    5905 -51 45066539;48445369160521 -51 45066511;-163290502512269 -51 45066509;3051674313821\
    1 -51 45066507;-9468815517231 -49 45066505;76193662649769 -51 45066504;19001929599247 -50 \
    45066479;-30869461440417 -50 45066477;2122761636827 -49 45066475;29036235224799 -51 450664\
    73;-3678881761925 -51 45066472;-9608196992225 -51 45066447;1654629026655 -47 45066445;3885\
    954071485 -50 45066443;-16336025860273 -51 45066441;10119800543617 -49 45066440;4642353596\
    043 -50 45066439;5195628534463 -48 45066438;37157270037137 -51 45066415;-7456395551743 -4\
    8 45066413;-8674435339145 -48 45066411;24792454916039 -51 45066409;3374124648191 -51 45066\
    408;15958062423531 -48 45066407;282295995585455 -51 45066406;-57575229137127 -51 45066405;\
    -101664102193389 -51 45066351;-174667267580861 -51 45066349;54458664097327 -51 45066347;-7\
    2829907503755 -51 45066345;158849417883283 -51 45066344;12038239426243 -50 45066343;727317\
    98158889 -51 45066342;-38932781708931 -51 45066341;-88499396451479 -51 45066339;-870783696\
    3987 -51 45066287;-171493736576765 -51 45066285;47284023499855 -51 45066283;-4100053621137\
    1 -50 45066281;16247643715171 -50 45066280;23393988599 -51 45066279;27405435143791 -49 450\
    66278;-13404597864539 -49 45066277;-28949630927041 -51 45066275;-10616703440969 -49 450662\
    73;-5862790170417 -50 44955055;-20227615918607 -49 44954991;-7575601113271 -50 44954989;49\
    925806537713 -51 44954987;26516531929975 -51 44954927;-3522884103503 -50 44954925;10468513\
    146375 -51 44954923;21009096572027 -50 44954893;-235790491295 -50 44954891;-1098552761713\
    5 -50 44954889;5679957939167 -50 44954831;-42560802024187 -51 44954829;63352087275437 -50 \
    44954827;2514072327337 -50 44954825;-31479847522827 -51 44954824;19644209912321 -51 449548\
    22;1049192924067 -51 44954799;64492172771 -46 44954797;-55952255073307 -51 44954795;-54885\
    05634891 -50 44954793;13929016559383 -51 44954792;22202619539379 -51 44954790;-37022681491\
    49 -51 44954789;1866312160949 -49 44954767;-64586254737301 -51 44954763;-711587641717 -49 \
    44954761;-9351080500781 -51 44954760;28613818865087 -49 44954758;-1522299660143 -48 449547\
    57;32609189816195 -51 44954733;-4036659962323 -51 44954731;2806355582751 -47 44954729;-179\
    65561916899 -51 44954726;2954789888737 -50 44954725;-312689777793 -49 44954724;-2435035782\
    477 -50 44954703;30777550793557 -51 44954701;-29453833601481 -51 44954699;34812101812853 -\
    51 44954697;-16376677663045 -51 44954696;63064631691011 -51 44954694;-2451303710193 -49 44\
    954693;-3033424582321 -51 44954692;11165577871453 -51 44954691;-406961237089 -50 44954690;\
    -1615566784555 -48 44954639;22052582724187 -51 44954637;2565294919151 -51 44954635;2654261\
    146043 -49 44954633;-5635446595069 -51 44954632;-1538617298221 -51 44954630;-593256338526\
    9 -50 44954629;-84694201639 -49 44954628;3329101585327 -50 44954627;-2297683208703 -51 449\
    54626;-2247122408591 -49 44954624;-18520056491487 -51 44948975;24258277703401 -51 44948847\
    \x3b-12898776625895 -51 44948783;6473381986939 -50 44948779;-29478876321299 -51 44948751;2\
    2637987648577 -51 44948747;-22547654179457 -51 44948745;-4585025382855 -49 44948744;300469\
    7146825 -51 44948687;6215406106939 -51 44948681;-2169258375187 -51 44948680;-1046022388780\
    3 -51 44948655;-6118965269679 -49 44948651;32323714469655 -51 44948649;-2615398137909 -48 \
    44948648;5275459849201 -49 44948646;-7737387863227 -50 44948645;-285238754193 -46 44948623\
    \x3b11325726514291 -51 44948619;-16553407565529 -51 44948616;-7191347038975 -51 44948614;-\
    16080746468285 -50 44948613;212504081007 -50 44948559;16201569546033 -50 44948555;32103244\
    6711 -48 44948553;-39460051134091 -51 44948552;9173623548437 -50 44948550;9955466400539 -5\
    1 44948549;554590768603 -51 44948548;-474862624679 -48 44948546;27337192953119 -51 4494852\
    7;-118522330707 -45 44948521;-485287406571 -51 44948520;5855785672773 -51 44948517;1255443\
    3283843 -51 44948516;-1228110794733 -50 44948514;-249382880381 -50 44948495;-168266495645 \
    -50 44948491;13361892182031 -51 44948489;19655582133453 -51 44948488;33184767726009 -51 44\
    948486;31726279091815 -51 44948485;3693969639055 -51 44948484;36614141983241 -51 44948482;\
    12561775031387 -51 44948481;25964508148987 -51 44948480;2293335379135622799841 -74 4494692\
    7;-17216314879531552336545 -77 44946863;47953188693489 -51 44946861;187074857431954188837\
    9 -76 44946799;9116379231337469325721 -76 44946797;-2178209014005886057267 -75 44946795;66\
    43798008694191663165 -77 44946735;-2541370070649 -47 44946733;667731718954692256813 -75 44\
    946731;202301860684003737679 -72 44946703;-23166836110626990226509 -77 44946701;9732566578\
    8655763983 -74 44946699;7743719588571370740801 -77 44946697;11011141507197253745471 -77 44\
    946696;-409952963022473697795 -76 44946639;-1050689357254509154097 -75 44946637;1206207998\
    57199141451 -72 44946635;-176464420716590515389 -72 44946633;-454847753845825865369 -76 44\
    946632;-4714438248467061098665 -77 44946630;-3804778966753105680607 -77 44946607;-68212995\
    67054811063553 -77 44946605;398926664248256746383 -76 44946603;362138129329438262399 -77 4\
    4946601;3244082435807180657495 -76 44946600;-4225684936719306719615 -77 44946598;-59940462\
    16440102402221 -76 44946597;479875698512773866847 -76 44946575;-117166549378475 -51 449465\
    73;1908626285101527807867 -74 44946571;-2920219310357 -49 44946569;8328652550914003138609 \
    -77 44946568;-1132558249137029793397 -74 44946566;-1221967649671745136001 -74 44946565;-17\
    70857224723 -49 44946564;23077011312206977156355 -77 44946511;-12458316165583094113159 -7\
    7 44946509;-374267966903648589713 -74 44946507;1320864785480567371859 -75 44946505;1716468\
    1279724833305003 -77 44946504;-1508692088352256307499 -74 44946502;-860522837240453588639 \
    -76 44946501;-578105549062511338373 -76 44946500;10017874238948464456847 -77 44946498;4502\
    764466312856429881 -75 44946447;211298682768512237481 -73 44946445;-280805972120665123274\
    1 -77 44946443;446355661214837149945 -74 44946441;2105224670113515034007 -77 44946440;-126\
    0142443269060822481 -77 44946438;-5439569303708242891073 -75 44946437;40797083978719661931\
    9 -77 44946436;-5345687600469860144563 -77 44946434;-783980710964907628499 -75 44946432;12\
    9447314688067 -50 44945903;-224164610335819 -51 44945839;-34095110243305 -51 44945837;-108\
    080015683375 -51 44945775;55401191658237 -50 44945773;76630766203833 -51 44945771;-2439357\
    9317371 -50 44945711;6352166342035 -50 44945709;-75484253393827 -51 44945707;-117133603662\
    873 -51 44945679;-56166605728329 -51 44945677;-86570373696951 -51 44945675;-3592499456812\
    5 -51 44945615;-101799603180615 -51 44945613;-21972429148799 -50 44945611;-85975070930533 \
    -50 44945583;-157327343169311 -51 44945581;-71735297891505 -51 44945579;-52949226259483 -4\
    9 44945577;-266267520228333 -51 44945576;-100896598803559 -50 44945574;23837385371355 -51 \
    44945551;-5433728749573 -47 44945549;-161468412428317 -51 44945547;-37933367183223 -50 449\
    45545;-42355794625603 -50 44945544;-23679067297201 -49 44945542;-143427021340921 -51 44945\
    541;-10611420946331 -49 44945540;-6124972291645 -50 44945487;-54370347829905 -49 44945485;\
    2662822067535 -49 44945483;-145787990162311 -51 44945481;-52048985836947 -49 44945480;-138\
    976047502279 -51 44945478;-274789616267365 -51 44945477;-223479228201311 -51 44945476;-462\
    86883770751 -51 44945474;965537033821 -47 44938671;-4409077453393 -50 44938607;-3346609478\
    7895 -51 44938605;25352406499705 -51 44938603;8713823230801 -49 44938543;-19680359659139 -\
    51 44938539;-3530885293949 -49 44938509;-17930023990609 -51 44938507;-26595804993763 -51 4\
    4938505;-20260746996015 -51 44938447;-2361771959563 -49 44938445;3799352127909 -49 4493844\
    3;-2301557234745 -49 44938441;-134317860043 -46 44938440;-2153417410757 -49 44938438;-1639\
    166934821 -51 44938415;20577032430059 -51 44938413;-18955014083275 -50 44938411;1028327859\
    8203 -50 44938409;-348122774069 -48 44938408;-10037843304793 -50 44938406;-13567098745103 \
    -51 44938405;2046509893799 -50 44938349;1494152609599 -48 44938347;-17737037899747 -51 449\
    38345;-1611710050263 -51 44938342;-2181752381643 -51 44938341;15822594123057 -51 44938319;\
    -11238755417147 -51 44938317;-12250811296325 -51 44938315;-7728422364579 -51 44938313;-213\
    01866733255 -51 44938312;-16100103061599 -51 44938310;10168259644875 -50 44938309;-8501343\
    35155 -47 44938307;-16752677050261 -51 44938306;-209028717325 -47 44938255;11627612181843 \
    -50 44938253;2647532934445 -48 44938251;7276464735351 -51 44938249;-13251226005625 -51 449\
    38248;2213351332253 -49 44938246;-507993685319 -50 44938245;39286063273 -50 44938243;11886\
    153458105 -50 44938242;-2718775639171 -50 44938240;-2471969888277 -49 44932591;-6532010611\
    065 -50 44932527;-31865260931901 -51 44932463;-26444322611181 -50 44932399;-6362187634617\
    5 -51 44932397;-9897003222243 -49 44932395;45419619979421 -51 44932393;-5127182799167 -49 \
    44932367;33149610447055 -51 44932365;50551161802679 -50 44932363;-7477456908521 -50 449323\
    61;2230088952825 -48 44932360;-13666066628651 -49 44932303;-108894177171897 -51 44932297;4\
    6943232524677 -50 44932296;-51243747064713 -50 44932271;13237210741203 -50 44932269;115244\
    574651531 -51 44932267;14176425748213 -50 44932265;20993897185015 -50 44932264;32456436329\
    397 -51 44932262;4245730282449 -48 44932261;4971716603311 -50 44932175;-6172833555485 -49 \
    44932173;25157354660795 -51 44932171;-15444146032705 -49 44932169;87685320135879 -51 44932\
    168;-53856670709515 -51 44932166;-19112585835055 -48 44932165;-8053958269359 -50 44932162;\
    -18913090924473 -50 44932143;-32646169117599 -50 44932137;1052898604947 -49 44932136;-2283\
    9643967945 -51 44932133;353453764729 -49 44932130;-87796297062261 -51 44932111;-2799738022\
    7741 -51 44932109;70878650709639 -51 44932107;-542723762745 -45 44932105;-1079772679381 -4\
    7 44932104;-112324654710217 -51 44932102;94782320498661 -50 44932101;-68523377206649 -51 4\
    4932098;-66340717506049 -51 44932097;-34349898274019 -51 44932096;-9436615045855 -47 44866\
    991;-131471363963031 -50 44866989;-35817436675145 -50 44866925;-9857071554653 -46 44866831\
    \x3b-288048816414043 -51 44866829;-3240494313511 -47 44866827;-58960502989505 -51 44866825\
    \x3b-37021601176981 -51 44866824;-674674592432571 -51 44866733;-20655890916983 -48 4486673\
    1;-11115206291077 -46 44866728;-20804885649511 -48 44866607;-72697197598671 -51 44866605;-\
    31806800937657 -50 44866603;73665759575217 -51 44866601;66407889939885 -51 44866600;-65969\
    417500611 -50 44866597;-20258666315827 -49 44866594;30860334568807 -51 44866593;-257025822\
    653475 -50 44866573;-86884072969015 -51 44866571;-101577099082677 -51 44866568;-2401100139\
    4693 -49 44866565;-5621707527935 -48 44866561;-31848537721093 -50 44866560;44246284876393 \
    -51 43514287;1998524030005 -49 43514191;-40254591960591 -50 43514189;126087154274309 -51 4\
    3514186;5236168511191 -50 43514095;-47369384949921 -50 43514093;50511949783637 -50 4351409\
    0;6931253916125 -50 43514088;7459083370851 -49 43514087;15115071272729 -49 43514063;-16150\
    496011805 -51 43514058;-17167510204137 -51 43514055;9358952548493 -51 43514031;-2575339124\
    619 -49 43514029;-1879890896355 -50 43514026;-35578198774609 -51 43514023;-46804737474059 \
    -51 43514022;-217816258033 -47 43514021;-6473356177311 -50 43513999;-9933002799855 -50 435\
    13997;-7483357627439 -49 43513994;-47647835328555 -51 43513991;-37343405723799 -50 4351399\
    0;1647882013231 -49 43513989;-3045864051497 -50 43513988;6961151483159 -50 43513935;-25614\
    281176159 -50 43513933;65611005597271 -51 43513930;85872244557509 -51 43513928;76329015724\
    21 -49 43513927;-11910140874973 -50 43513926;32932482568535 -51 43513925;-8326856685607 -5\
    1 43513924;-2143313246089 -50 43513923;5821126018991 -51 43513922;2960056832017 -51 435139\
    03;-25440453256447 -50 43513898;-15252567140915 -49 43513895;-4675538110529 -49 43513893;-\
    211802945447 -46 43513892;-7887937530725 -50 43513890;8849971345693538482159 -77 43512239;\
    -129685785310281733525 -73 43511983;383944897887190590551 -77 43511981;5770118929452093346\
    53 -76 43511978;-12687706512528714882679 -77 43511973;-1343162459717742994057 -76 43511951\
    \x3b30562732590092315407 -73 43511949;-69116288469102217081 -76 43511946;-2397749129977549\
    43199 -76 43511942;-9547683694826748858439 -76 43511941;119643180112637699643 -74 43511940\
    \x3b-819044608289659319345 -76 43511887;-1088371582407738861359 -72 43511885;-243099692081\
    7097607727 -75 43511882;5858842415098531612273 -76 43511880;-3776989890910748158435 -76 43\
    511879;-2697289342812410316191 -76 43511878;-20567893831732424354765 -77 43511877;-1076430\
    0039133421474041 -76 43511876;1240790316394396498893 -74 43511875;-2057962147651623352175 \
    -75 43511874;7180023396485 -50 43506095;24687935743333 -51 43505839;45422009181987 -51 435\
    05837;-25816387080701 -51 43505834;-9563320701537 -50 43505829;40010339868823 -51 43505807\
    \x3b-85952345714997 -51 43505805;46943679359373 -51 43505802;7626623151151 -50 43505800;33\
    26326412003 -50 43505797;6260217744273 -51 43505796;-27400378964963 -51 43505743;-14533697\
    129387 -51 43505741;44139399021199 -51 43505738;-68075127241251 -51 43505736;284607930373\
    3 -49 43505734;-15317097189165 -50 43505733;-25207841235957 -51 43505732;344889865877 -47 \
    43505730;-82099876791793 -51 43505711;-1845139618951 -47 43505709;-12618400116467 -50 4350\
    5706;2550146338823 -50 43505704;-8742436472201 -50 43505703;6443387596559 -51 43505702;228\
    11819086091 -51 43505701;-13054889309615 -49 43505700;-46154403746245 -50 43505698;-192839\
    11397879 -51 43505697;-159392450153446081195 -73 43497903;3281061933051477209859846863301 \
    -104 43497901;-2693888688907121068329 -77 43497647;-84895653827948540215610673545 -100 434\
    97645;9607918029352960500875891819 -99 43497642;1581034680664439819835304794063 -103 43497\
    637;1599239097656233584783 -77 43497551;1151504381640363232879332311947 -102 43497549;1053\
    591230669955074555356489587 -103 43497546;1620497155318711113206928875169 -103 43497544;-1\
    2901651592748771045669 -77 43497543;4425665179186014556626997857 -98 43497541;182400948175\
    9515296487869848201 -102 43497539;-2232200636884851564961 -76 43497538;-205093048804462073\
    0381 -77 43497519;234037438645118629352925133491 -102 43497517;807037837138995581545233932\
    823 -102 43497514;2259694509278901712557444187753 -103 43497511;73126894912037006556610183\
    0811 -103 43497510;371536620548520905706271146199 -103 43497509;67313503371914260293925338\
    4313 -103 43497506;4389985439256201924779242516423 -104 43497505;22136806955067 -51 434487\
    51;-1973083260913 -49 43448655;124024163151 -48 43448653;-44663358615587 -51 43448650;3536\
    7190249731 -51 43448559;335640699479 -45 43448557;894377962085 -51 43448554;-5120710734074\
    1 -51 43448552"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 3681).take 486) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.rows).drop
        97).take 486 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 97 486 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3343).take 131) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows.drop
        271).take 131 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 271 131 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 617
    (certificateNumeral% "119845294636809594848531462002426456305084204964354669443726817763359\
    8122725802959891858996194400624161644799931830492773809241542598610694730665280048445540\
    9301377813591610364248541250248798845094098804313042082686558369675527640011364996379521\
    1194225122853540842068633813636089681883874398648511646079647744")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 3681).take 486)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3343).take 131)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "69678402835533 -51 43448551;229698304\
    96535 -51 43448495;9599529583919 -51 43448493;106881626189453 -51 43448490;26045023050097 \
    -50 43448487;41497145318023 -51 43448485;2213003082851 -48 43448399;-5934271537935 -50 434\
    48397;1200642111667 -46 43448394;-61951769762393 -51 43448392;64199335226227 -51 43448391;\
    1056494520539 -46 43448389;-8058466236169 -51 43448387;-931798139203 -50 43448386;11231080\
    8874951 -51 43448367;-7055844266153 -51 43448365;409771200705811 -51 43448362;124144246820\
    949 -51 43448359;173874320148107 -51 43448357;57393989068817 -51 43448356;89239033721239 -\
    51 43448354;-1430267125603 -46 43448353;20222900631419 -51 43440559;-1842914226253 -46 434\
    40463;12682970283981 -51 43440461;14381561803711 -51 43440458;-1544952490893 -49 43440397;\
    10500928983927 -50 43440394;39531020815931 -51 43440367;10476980034473 -51 43440365;108341\
    554880049 -51 43440362;-392842040301 -51 43440360;61238783793775 -51 43440359;214663503453\
    7 -49 43440303;-1743475579411 -51 43440301;40116112652655 -51 43440298;-259581588949 -50 4\
    3440296;-10606798695119 -50 43440295;-11237146132451 -51 43440293;-3705303638841 -49 43440\
    207;5305318850421 -49 43440205;29092162953641 -50 43440202;-27848228699667 -51 43440200;97\
    536276408867 -51 43440199;3582608435143 -49 43440197;95684554182197 -51 43440194;-64943749\
    661653 -50 43440175;2886476744003 -49 43440173;14249683737073 -47 43440170;-2734901768798\
    7 -49 43440168;50303948949195 -50 43440167;-98168028841785 -51 43440165;9922535486179 -50 \
    43440164;273579067986285 -51 43440162;-22396988027445 -50 43440161;-9071286688785 -50 4343\
    2367;2267743717521 -48 43432271;-131835685422125 -51 43432269;-13815377063135 -51 43432266\
    \x3b-4674042751447 -48 43432175;4610203554737 -50 43432173;87749602917413 -50 43432170;-34\
    228569978493 -50 43432168;-14118805470627 -50 43432167;14797072774545 -50 43432111;-879169\
    80043963 -51 43432109;-9058100494315 -48 43432106;-98261532928449 -51 43432103;-2392435215\
    0637 -51 43432101;8830254603121 -50 43432015;-25739751139859 -51 43432013;51506035800925 -\
    50 43432010;241335770895563 -51 43432008;35584547340677 -51 43432007;6598109317817 -51 434\
    32005;-4258440815233 -51 43432003;-14954752856525 -51 43432002;32930845648215 -51 43431983\
    \x3b-25648599687551 -50 43431981;31403572658441 -49 43431978;62153183445021 -50 43431975;-\
    1427436530965 -50 43431973;72598865531661 -51 43431970;-2950817237367 -48 43431969;8162937\
    7242465 -51 43252143;-744028416445 -46 43252045;1063410446969 -51 43252042;11569680946953 \
    -49 43251919;-2031372671931 -49 43251917;86901890136317 -50 43251914;-4533806328459 -50 43\
    251911;20500452445375 -51 43251910;17028045819647 -51 43251885;31875292203719 -51 43251882\
    \x3b24126818833905 -51 43251878;22543568625835 -51 43251877;-47708091053063 -50 43251823;3\
    8591618179773 -51 43251821;22778202939995 -51 43251818;-32084499182179 -50 43251815;434658\
    041381 -48 43251814;-7278825488579 -51 43251813;-6201575227293 -51 43251812;-627243951437\
    9 -49 43251811;27595463672029 -51 43251759;293795713061 -49 43251757;43561645130197 -51 43\
    251754;88899226467633 -51 43251751;-4773437831857 -48 43251750;35566822669575 -51 43251749\
    \x3b20740340265575 -51 43251748;-13083463611821 -49 43251747;10588194871031 -51 43251746;-\
    66318167743567 -51 43251745;-8964501312441 -50 43249135;1992573666885 -50 43249071;-300132\
    3164889 -51 43248975;-251556278677 -49 43248973;-41047016203433 -50 43248879;-275543047800\
    3 -51 43248877;-5108327387431 -48 43248874;11244205533507 -50 43248871;5521083467899 -51 4\
    3248847;278144952639 -48 43248842;-1870709341373 -51 43248839;-13754406069955 -50 43248815\
    \x3b-1258595588477 -47 43248813;12541413009939 -50 43248807;-4092478710409 -51 43248806;-4\
    498427886667 -48 43248783;12211544477005 -51 43248781;-5634353456071 -49 43248778;57862422\
    447139 -51 43248775;56347207635 -50 43248774;-12487172870769 -50 43248773;20727216966773 -\
    51 43248772;-92738712462157 -51 43248751;-17359478931903 -51 43248749;4114956202943 -51 43\
    248746;-604128492657 -50 43248743;-19895860708691 -50 43248742;-17432447050047 -51 4324874\
    1;25590155808725 -51 43248740;-9529258961363 -51 43248739;-17385092965941 -50 43248687;940\
    1445429545 -51 43248682;-2242513301645 -48 43248679;9233614951129 -49 43248677;-9210314149\
    297 -50 43248676;-274073079721 -48 43248675;-7440436974629 -48 43248655;12187830912805 -5\
    0 43248653;28664722248417 -51 43248650;-6905494610763 -50 43248647;839437505643 -50 432486\
    46;-10197817613467 -51 43248645;1443632332231 -49 43248644;16884350442823 -51 43248643;181\
    65653633889 -51 43248641;599334201031 -50 43248640;5708207590025251691713 -77 43248047;-52\
    09175028795648152817 -77 43247951;4749863012100153188991 -76 43247949;-8622100171497208095\
    93 -77 43247946;-10442543819775706715211 -77 43247855;3402757752840714764679 -76 43247853;\
    -6317949595833761544393 -76 43247850;6654894100458278945443 -77 43247847;-2849492922412005\
    345285 -77 43247823;10675196264111086447583 -77 43247821;15830198469378519787845 -77 43247\
    818;-13117497132011549453789 -77 43247815;2582084098305703951019 -76 43247814;694617603988\
    3606477071 -77 43247791;-507655286146485552925 -75 43247789;3004695956152839519667 -75 432\
    47786;-3374773130585424554859 -77 43247783;-4315492741778139582483 -77 43247782;-449731005\
    6046125119227 -77 43247781;8953363019403890014701 -76 43247759;-12834653929738812571197 -7\
    7 43247754;3949155316240116542565 -77 43247751;9111064550512893377407 -77 43247750;-307318\
    5595247206303045 -77 43247749;-10678265324435111941589 -76 43247727;-98495487180611375588\
    5 -77 43247725;9236590139101039874873 -76 43247722;-8131971436093523133983 -77 43247719;13\
    02301726165180051101 -74 43247718;-231985321130183510083 -73 43247717;41769660190241229148\
    5 -74 43247716;14324090488085619776413 -77 43247715;-6829367493124967528241 -76 43247663;1\
    4140431563901730383471 -77 43247661;-537288746138111116743 -75 43247658;431533572625542676\
    9807 -76 43247655;391724645320390353921 -76 43247654;-1569297849375318669191 -77 43247653;\
    2176815620155519154625 -76 43247652;8565806458169599552199 -77 43247651;162157344511796062\
    3303 -77 43247649;244908816653967 -51 43247023;29494306769565 -50 43247021;58287800949221 \
    -50 43246765;-187921709631241 -50 43246703;282470775954001 -51 43246701;-119720365859029 -\
    51 43246698;-836313282727 -50 43246695;81189353750779 -51 43246694;9557200500723 -50 43246\
    693;13945032803795 -48 43246692;68165529785159 -51 43246691;13081184600895 -48 43246605;-1\
    5223657806845 -48 43246597;-218075210840125 -51 43246595;-72051468118805 -51 43246592;4582\
    820153945460908537 -75 43235759;-11403974358039123415727 -76 43235757;-5173312959108705676\
    5 -75 43235663;6762867941557991188827 -77 43235661;-6441408405824385903035 -77 43235658;-2\
    663828886944834814883 -77 43235567;8370689990074235102815 -76 43235565;9187159587015033585\
    667 -77 43235562;-2227050044939740755755 -77 43235559;-309905827218818203723 -76 43235535;\
    3365220087502961952157 -75 43235533;-17614088590902043879223 -77 43235530;2727750998721877\
    2241585 -77 43235527;-8669165596856565377497 -77 43235526;8393173639992517415561 -77 43235\
    503;571788028698913889957 -77 43235501;-4868540741639322126811 -77 43235498;58300305104889\
    97597121 -76 43235495;-7284559804510186330411 -77 43235494;-218538657997590495797 -73 4323\
    5493;-31282332241101 -50 43235439;9884596610545667833453 -76 43235437;-2345584957200723300\
    7929 -77 43235434;-8778515583177396271351 -76 43235431;-5511026838825802566683 -75 4323543\
    0;-5265381160902418354783 -76 43235429;-10357874220477 -50 43235427;499031607862442289405\
    1 -77 43235407;-18493200233789462155999 -77 43235405;-1396025528165849815201 -76 43235402;\
    -9742018689433653326245 -77 43235399;17643298414242057211305 -77 43235398;-318863107074436\
    5497661 -77 43235397;1242151706853205972565 -76 43235395;-790996822597219535603 -77 432353\
    94;418529531556296757189 -75 43235375;-2969242398104585967891 -77 43235373;-96307764591541\
    25563239 -77 43235370;9599086823130086373169 -77 43235367;-367037457988299586743 -76 43235\
    366;9729714690004132910485 -77 43235365;-7320042445365787786453 -75 43235363;-698526885084\
    3681776623 -77 43235362;-1978448104049236765199 -77 43235361;102339779050517 -51 43233711;\
    97294392836199 -51 43233615;41937973429767 -50 43233613;3633454738675 -51 43233610;-480058\
    16414553 -50 43233519;-128118478454091 -51 43233517;-32302753859055 -49 43233514;562195294\
    91619 -51 43233511;-44829699995633 -51 43233487;-82977825940231 -51 43233485;1385790007990\
    3 -50 43233482;14252238550099 -49 43233479;20077243705161 -51 43233478;-83016716467277 -5\
    1 43233455;-187979554204315 -51 43233453;-205253559695235 -51 43233450;99008359951985 -51 \
    43233447;42797796463583 -50 43233446;16825408183695 -49 43233445;25825021306681 -51 432333\
    89;15132564869753 -51 43233386;-1681371819287 -50 43233383;-20280486195437 -50 43233382;-8\
    767887325685 -48 43233381;-38302153282257 -51 43233359;-69412414656195 -51 43233357;115977\
    80863843 -50 43233354;-43249047984677 -50 43233351;52706747758329 -51 43233350;-4351783946\
    5175 -51 43233349;-1984343767641 -50 43233347;10814758695667 -50 43233346;2458692823101713\
    341841 -73 43231663;52334435190453116490135 -77 43231407;111795207764096632101 -77 4323140\
    5;-4320543831651014758563 -74 43231402;-793343681671440562659 -77 43231397;-82776821089451\
    28901485 -77 43231343;20897740416955302737409 -77 43231341;20919910883320585866683 -77 432\
    31338;1360856900008219612569 -77 43231335;-9870733506816906034743 -77 43231333;29659506989\
    94685171351 -75 43231331;22423762655899543283119 -77 43231279;14893519743132600691369 -76 \
    43231277;2994458764842275212551 -75 43231274;8767020686447759551343 -77 43231271;644919397\
    408649461469 -75 43231270;6974804915792976108969 -76 43231269;-732340687722684052885 -74 4\
    3231267;6689498831019529175061 -77 43231265;13135122082727 -50 43120047;-31736001967189 -5\
    0 43120045;4730004624635 -51 43119951;-9480681264633 -50 43119949;1386351395333 -48 431198\
    23;15098042113951 -51 43119821;-40313003216919 -51 43119818;29558061148583 -51 43119814;28\
    046301913 -51 43119791;-417050995643 -50 43119789;24851067504359 -51 43119782;652990610099\
    1 -50 43119759;-23291299039533 -51 43119757;-36807791265161 -51 43119754;-2858079532605 -4\
    7 43119750;7663782563815 -51 43119749;-50906101049905 -51 43119748;-1189125412443 -51 4311\
    9695;-2913926368549 -47 43119693;-16919230903539 -48 43119690;-81412936637333 -50 43119686\
    \x3b114573012161893 -51 43119685;-273662175606793 -51 43119684;-110013925889255 -51 431196\
    83;-88333179839341 -51 43119682;6676934112049 -50 43119631;53849202353231 -51 43119629;-14\
    422814980875 -49 43119626;-1609556480709 -49 43119622;-4277208200749 -51 43119621;-8717191\
    9139229 -51 43119620;-141173247286065 -51 43119618;-13442050043537 -50 43119616;1496614930\
    8691 -51 43111855;55008714790567 -50 43111853;55076975067115 -50 43111759;-25996637947519 \
    -51 43111757;9541187321603 -51 43111631;5360178542017 -49 43111629;-8117652093041 -50 4311\
    1626;16132446231959 -49 43111622;-42282516973673 -51 43111599;631233332373 -49 43111597;-4\
    485515003933 -51 43111590;40828396430643 -49 43111567;-5376005442261 -48 43111565;23991814\
    246587 -51 43111562;63897624868705 -50 43111558;-20207641594003 -51 43111557;6722522940913\
    7 -50 43111556;41764410537919 -51 43111503;-1271224922103 -50 43111501;-24800642813227 -5\
    0 43111498;32904439412679 -51 43111494;466374958211 -50 43111493;7147732152397 -49 4311149\
    2;-48400445040245 -51 43111490;48774945082943 -50 43111439;41736523467745 -51 43111437;-52\
    45224396243 -51 43111434;13733685428597 -49 43111430;30053498131433 -50 43111429;259154474\
    8941 -46 43111428;-18320351930033 -50 43111426;14087965339245 -50 43111424;-163724982267 -\
    49 42989999;1577044648747 -51 42989775;2321021294717 -48 42989773;-398993594547 -46 429897\
    69;530843568319 -51 42989767;45698251268369 -51 42989766;-1118994335547 -48 42989741;-5528\
    692049911 -49 42989734;1922614803053 -49 42989615;1665703713341 -50 42989613;1678879181633\
    7 -51 42989609;3779171708719 -49 42989607;12079502016803 -51 42989606;-20263702642255 -51 \
    42973615;371616697935 -50 42973487;13333978350425 -51 42973423;62078165968283 -50 42973421\
    \x3b13098351708875 -51 42973417;-11515913969159 -48 42973416;-2873739550403 -51 42973391;-\
    2136054641387 -48 42973389;-4066429334987 -48 42973385;54749139021683 -51 42973383;5851130\
    142521 -51 42973382;-4039177808243 -51 42973359;2464492918397 -50 42973351;-16458032111 -4\
    3 42973350;-2711444667809 -50 42973263;23328769362853 -51 42973256;-12288049134637 -50 429\
    73254;218706283285 -45 42973231;-8563440598929 -50 42973223;20300195825119 -50 42973222;43\
    44672939183862163691 -77 41671055;-61900289410690628057 -73 41671052;34650267353725867410\
    5 -74 41671020;1912998372906855951359 -77 41670796;-4600851385861777447941 -77 41670795;-6\
    162200818277384463385 -77 41670794;-74045330322917197081 -76 41670793;-1050944224253376529\
    5061 -77 41670789;12669250806812805158639 -77 41670788;-229337131112185819411 -73 41670703\
    \x3b1249190832519264533415 -77 41670700;-22667890334348337955 -73 41670699;-13889277043783\
    25581379 -74 41670697;-660629615676573156261 -77 41670695;-1418042370669162179319 -77 4167\
    0694;-14405736430874662414503 -77 41670692;-3626380146281790987649 -77 41670690;-137655885\
    8480709044971 -75 41670689;-669080941946929901977 -76 41539983;-9817610382384697927749 -7\
    7 41539980;2678815840185937380435 -77 41539948;7771192303074987601135 -77 41539887;4388936\
    403292520463425 -77 41539884;11270899015449954673411 -77 41539883;2947372805707172821853 -\
    75 41539882;923164886798824280745 -75 41539881;858035244123994622529 -76 41539791;54037024\
    9165777542249 -73 41539788;2250265585497207891023 -77 41539787;-4757066568086736673453 -7\
    7 41539785;-643374400737106991145 -77 41539782;3991659632141993194923 -76 41539727;1897132\
    373044089399183 -76 41539724;2053268116090903048213 -75 41539723;5210591549890244553069 -7\
    5 41539722;-14589063690350537020393 -77 41539721;4665117269620438122825 -77 41539718;77564\
    61659629071035 -69 41539717;2468027071856887622895 -76 41539716;5706760907552684008333 -7\
    7 41539660;7083182854448996638693 -77 41539657;-826269916947176358621 -77 41539654;4944690\
    922214644906401 -77 41539652;-197117512525379418391 -76 41539631;-7485007457705607884273 -\
    77 41539628;35153593100360206601 -71 41539627;-716691065897782078953 -77 41539625;-1362466\
    329343091175617 -75 41539622;-4448896323561264675411 -76 41539620;302688555122669681033 -7\
    6 41539618;-3033597341550092862297 -76 41539617;-229928674122022534521 -74 41535855;-21884\
    360355050045417 -70 41535852;4689348907699953532293 -76 41535851;-1820444705823464184353 -\
    77 41535631;33396147317765797781365 -77 41535627;1025493614496125187619 -77 41535626;-2816\
    914749434586368865 -76 41535625;-3241827649466455971699 -77 41535621;371615098330387698217\
    7 -77 41535620;4764331304258077162795 -77 41535535;13251600610387503671483 -76 41535531;16\
    560525949244712197899 -77 41535529;4605236533701818741373 -76 41535526;3867494280534240504\
    923 -75 41535524;11270312877003688973923 -77 41535521;73804980828753 -52 40892780;70464296\
    96841 -51 40892715;105502777077975 -51 40892713;-200252243611 -48 40892623;11648465267451 \
    -51 40892619;126635668276101 -51 40892617;77539291051631 -50 40892615;107846674034253 -52 \
    40892614;-69429351017 -44 40892587;-5709931389795 -50 40892585;-16068818195213 -50 4089258\
    2;88523766067635 -52 40892581;-4071572559039 -50 40892555;4016567932747 -48 40892553;10360\
    421920005 -49 40892550;13496269769117 -51 40892549;49265981527485 -52 40892548;-1747488675\
    821 -49 40892463;-6305225328125 -51 40892459;40318435175003 -51 40892457;17638107722581 -5\
    0 40892455;698087053205 -48 40892454;-17662913326847 -51 40892453;14241423832505 -51 40892\
    452;46988818339127 -52 40892450;25564795709855 -52 40892449;1519690614821 -51 40884588;-50\
    897169256655 -51 40884524;2642761854501 -49 40884523;17988028767759 -49 40884521;-20295460\
    343911 -51 40884491;-61772216227251 -51 40884489;-22120013571937 -50 40884431;-11407086322\
    765 -49 40884428;-3549754761219 -50 40884427;104287990645309 -51 40884425;-24084488501157 \
    -50 40884424"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 4167).take 442) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows).drop
        71).take 442 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 71 442 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3474).take 104) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows.drop
        402).take 104 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 402 104 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 546
    (certificateNumeral% "257435539498411889768801215546373504757785378883711250295629036989945\
    9646320666793525645930829183696146816773641450340160154248485191502835073492131341467485\
    2242845442036586768553333579259740104807676221626868698413987746275020854631708647085133\
    0362089154124655687527398872429606152746705545")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 4167).take 442)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3474).take 104)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9573940948529 -49 40884423;145534892\
    55441 -51 40884422;-12212670446073 -51 40884396;3012577301475 -50 40884395;17472846521007 \
    -50 40884393;1162057282667 -51 40884392;6966787543895 -49 40884390;2020417432695 -49 40884\
    389;-15804009697733 -51 40884364;196242247191 -46 40884363;12357170060845 -51 40884361;-36\
    84711752261 -50 40884360;-21510442036987 -50 40884358;228740270027 -50 40884357;-504933233\
    9017 -49 40884356;-15447902862527 -51 40884271;-21555052813717 -51 40884268;7937414561689 \
    -50 40884267;105755715767795 -51 40884265;-369756027433 -46 40884264;14783033047195 -51 40\
    884263;51100586104443 -50 40884262;15734640750005 -51 40884261;24189928683951 -51 40884260\
    \x3b8465361902975 -51 40884258;-2458738022459 -49 40884257;174000003539993 -52 40880492;-8\
    2859986443015 -51 40880427;19264753602591 -49 40880425;51474206653101 -51 40880364;-273954\
    14824861 -50 40880361;106396368467979 -52 40880360;14249156087497 -50 40880331;82767396582\
    3 -51 40880329;-14044074063831 -51 40880327;43865600451209 -51 40880326;8827181726725 -51 \
    40880299;7527117678081 -51 40880297;6105660841393 -51 40880295;20809410951369 -50 40880294\
    \x3b86283385003251 -52 40880293;4250462305279 -47 40880267;-50709390600533 -51 40880265;51\
    724072811959 -51 40880263;-7112541192919 -50 40880262;-14308902929443 -51 40880261;2373855\
    2759713 -50 40880260;-25516276075913 -51 40880171;106849343603597 -51 40880169;-3163250035\
    8829 -50 40880167;-7512380786037 -51 40880166;964984026727 -49 40880165;-27268845746017 -5\
    0 40880164;16577419201867 -49 40880161;16048246644915 -51 40630636;-33957276060235 -50 406\
    30572;7517221875605 -49 40630571;-8335553626339 -51 40630569;14284134788837 -51 40630479;-\
    62013212812629 -51 40630476;-9068058831955 -51 40630475;27326660442799 -51 40630473;423505\
    639355 -48 40630471;-33549966402697 -51 40630470;-21095415007885 -51 40630444;-17013024187\
    219 -50 40630443;-2304908090065 -47 40630441;-76755194836897 -51 40630438;-827414570823 -5\
    0 40630437;-49461505506223 -51 40630412;5984120354761 -50 40630411;-48975199779077 -50 406\
    30409;-59239175089575 -50 40630406;-46876204638317 -51 40630405;-60084680464573 -51 406304\
    04;4742795987811 -51 40630379;10007550501849 -51 40630377;25769927196927 -51 40630374;-151\
    95833403597 -50 40630373;-1127404195249 -50 40630372;-3800678199863 -48 40630319;-14781293\
    645671 -51 40630316;1463238634441 -49 40630315;-14354592893159 -49 40630313;5301999423992\
    3 -51 40630311;-78535652618739 -51 40630310;1804799690259 -47 40630309;-32808560759925 -5\
    0 40630308;27862572472465 -51 40630307;-12903927679357 -51 40630306;-2942008483205 -50 406\
    30305;-3256866871675 -49 40627695;6903832854753 -49 40627599;21608660369691 -50 40627567;-\
    44100528350971 -51 40627503;-9245320746207 -50 40627500;-6570327591029 -51 40627499;-29360\
    365239683 -51 40627439;26259885391419 -51 40627436;21752134769101 -51 40627435;-4256557898\
    1607 -51 40627433;349117957687 -48 40627431;-1986198906665 -50 40627407;-153044656989 -46 \
    40627401;3946979093375 -50 40627399;2273861897023 -50 40627375;-7192641442117 -51 40627372\
    \x3b7045662274051 -50 40627371;4230795746699 -51 40627369;26494276688981 -51 40627367;2542\
    8816974781 -51 40627366;24140564387681 -51 40627365;34165566399723 -51 40627343;6817790134\
    969 -51 40627340;15302767098295 -51 40627339;-3370833484591 -49 40627335;-3476862814133 -5\
    1 40627334;-9885243118287 -51 40627333;-14609999328203 -50 40627311;-321969378945 -46 4062\
    7308;-5097704842949 -51 40627307;-1845635488377 -49 40627305;-47375425330857 -51 40627303;\
    13074924619277 -51 40627302;-37771120148535 -51 40627301;-20141065143557 -51 40627300;-363\
    87464216735 -51 40627299;1135771219385 -51 40627247;-27670202282589 -51 40627241;207672480\
    70581 -51 40627239;16433452772323 -51 40627237;-573395654977 -49 40627236;1845312879873 -5\
    0 40627235;-50222557107105 -51 40627215;-2450408635103 -49 40627212;6280595609997 -49 4062\
    7211;-3037601657785 -51 40627209;-37038893504775 -51 40627207;6381869474315 -49 40627206;1\
    532316903389 -51 40627205;-3824337502231 -51 40627204;-5255503775219 -48 40627203;-2445076\
    57995 -49 40627201;5426468807585 -50 40627200;29140265670015 -51 40626540;-55634278138723 \
    -51 40626476;-1879375212493 -48 40626475;33868775791509 -51 40626473;33084559239493 -51 40\
    626412;-3079177628165 -48 40626409;-24012390700123 -50 40626380;7222136808837 -48 40626379\
    \x3b-103701442696881 -51 40626377;11556669616339 -49 40626375;192812184309 -45 40626374;-3\
    4863435643669 -51 40626348;19640629702709 -50 40626347;-4159581236743 -47 40626345;4182522\
    4656471 -51 40626343;101470982200491 -51 40626342;48737555690133 -51 40626341;453209953160\
    37 -51 40626316;102559621146201 -51 40626315;-84705037548641 -50 40626313;11533085876727 -\
    49 40626311;16445337396793 -51 40626310;1098315206205 -50 40626309;51583213829775 -51 4062\
    6308;-17422236277265 -51 40626283;6109339505463 -51 40626281;13177826610281 -50 40626279;-\
    8121621868605 -51 40626278;-2004153077179 -49 40626277;5488592442427 -51 40626276;-3878791\
    9960879 -51 40626220;13151030242689 -50 40626219;-23899657902699 -51 40626217;161164419532\
    09 -50 40626215;-2344544593163 -47 40626214;-55428989479779 -51 40626213;-83397038752885 -\
    51 40626212;2300476057441 -51 40626211;-19236149596925 -50 40626209;-50245471473015 -51 40\
    625551;-153251089525 -43 40625548;-4737053875029 -51 40625516;-84008166287903 -51 40625452\
    \x3b-1982778800149 -49 40625451;-50483278379903 -49 40625359;-26054066734643 -49 40625356;\
    21883271388591 -51 40625355;-25757915277189 -49 40625353;-2043654694787 -51 40625351;10617\
    641190257 -50 40625350;-70203020603247 -50 40625324;7322020500173 -50 40625323;-1493468636\
    4527 -49 40625321;14261274146607 -50 40625318;-608332028671 -50 40625317;-2060302664835 -4\
    8 40625292;11619215098411 -51 40625291;-25909133578083 -51 40625286;5199365650329 -51 4062\
    5285;-46913636125983 -49 40625260;2167626761421 -51 40625259;-8241077568903 -49 40625257;-\
    73875582127773 -51 40625254;-22501490685865 -49 40625253;11148610527105 -51 40625252;-3506\
    9899099181 -51 40625251;-104758240094703 -51 40625164;-306499151185 -50 40625163;-42551621\
    631177 -51 40625161;-99942977271053 -51 40625158;-51829337493109 -50 40625157;257348887565\
    91 -51 40625156;-46536299563931 -51 40625155;-22773168889037 -51 40625152;-16920481393489 \
    -50 40622479;19675774083481 -50 40622476;-28944052239981 -50 40622444;-347722247105993 -5\
    1 40622380;27260005140759 -51 40622379;-29959520576877 -50 40622377;-344402207888495 -51 4\
    0622287;-199365490419135 -51 40622284;-304642889991 -47 40622283;-21527358997893 -48 40622\
    281;-20746406341435 -49 40622279;-39222603598697 -49 40622278;-35822095126385 -49 40622252\
    \x3b-4318767118833 -49 40622251;-46490250106473 -49 40622249;-6588498192817 -47 40622246;7\
    854483157217 -48 40622245;-1128993483869 -49 40622220;53243583967673 -51 40622219;-2444686\
    4774979 -51 40622217;-9508984697241 -47 40622214;-29567249010795 -49 40622213;284730426946\
    45 -50 40622212;-54076677248453 -49 40622127;21492843461753 -50 40622124;-43956918443745 -\
    51 40622123;-166360625473815 -50 40622121;-328184027553615 -51 40622119;-54550045354351 -5\
    0 40622118;1549032292449 -51 40622117;53532276728291 -51 40622116;-71648872518145 -50 4062\
    2114;-11724984905017 -51 40622113;-9870611566547 -51 40618383;55037025095275 -51 40618380;\
    99876091167261 -51 40618348;-20655460880065 -49 40618287;-233795776017967 -51 40618284;-66\
    92647299471 -49 40618283;-40263838255409 -51 40618281;4239020143605 -46 40618220;113761332\
    00357 -51 40618217;-31746025351221 -51 40618191;-83835296476527 -51 40618188;-889932524015\
    9 -51 40618187;17275695740041 -51 40618185;-17050064483565 -50 40618183;-64859128255889 -5\
    1 40618182;-93384332045471 -51 40618159;-60336428134355 -49 40618156;57099917220105 -51 40\
    618155;-22770169659209 -51 40618153;33969419327513 -50 40618151;913582211451 -51 40618150;\
    40225913798083 -51 40618149;-14060934137017 -50 40618127;131338304499807 -51 40618124;5804\
    180958425 -49 40618123;106582947203747 -51 40618121;-5056680909835 -50 40618119;1698489677\
    67335 -51 40618118;-1565978578737 -51 40618117;2999950097479 -50 40618116;-44703941018719 \
    -50 40618031;-13352232689899 -47 40618028;113639403447025 -51 40618027;-88807624001247 -5\
    0 40618025;19979755492177 -49 40618023;26411556557975 -50 40618022;-27783795077967 -51 406\
    18021;147675937289699 -51 40618020;-40451040130095 -51 40618017;-3867533868557 -50 4061131\
    1;-142894437238403 -51 40611183;-104919564690265 -50 40610991;-26371544361893 -51 40610988\
    \x3b-131548462593973 -51 40610987;-33075538641949 -51 40610985;30173170905397 -51 40610981\
    \x3b246764524025 -49 40610927;-17035935022783 -51 40610924;-47480146395553 -50 40610923;-1\
    20286347413529 -51 40610921;-57314532750475 -51 40610919;-133484679145337 -51 40610917;-16\
    229039090661 -51 40610915;-15828994407631 -49 40610863;-372194582335 -45 40610857;-7229181\
    2483061 -51 40610855;-31873782893163 -50 40610853;-14161262791717 -51 40610851;-4390971877\
    1173 -50 40610831;4060260212033 -49 40610827;18682190342757 -51 40610821;-108200395829849 \
    -51 40610819;-34702014040477 -51 40610817;-20073314468307 -51 40610816;51184839101757 -51 \
    40499564;31470902423777 -51 40499499;107391878311049 -51 40499497;9333213264305 -51 404994\
    03;41202414871373 -51 40499401;7444804519001 -48 40499398;-18545649123627 -51 40499371;-25\
    994655990235 -51 40499369;18572916964405 -49 40499366;146491691335381 -52 40499365;3526034\
    2640197 -50 40499339;-7287864086769 -50 40499337;665084178095 -44 40499334;34256444859905 \
    -50 40499333;44066071535199 -50 40499332;7196900744579 -51 40499276;-40695102255029 -51 40\
    499273;27589500785003 -51 40499270;-9440094810081 -51 40499269;31198912227183 -51 40499268\
    \x3b6819898286369 -48 40499267;12116338718827 -49 40499243;34284113715653 -51 40499241;172\
    45329778997 -50 40499238;43595893208353 -51 40499237;16462110329195 -49 40499236;271454432\
    7331 -51 40499234;137588784921239 -52 40499233;-3522884103503 -50 40498543;6373012570203 -\
    50 40498540;-792495899575 -50 40498479;11665175945507 -51 40498475;1626164180687 -51 40498\
    383;34835958981795 -50 40498379;-35120922113739 -51 40498377;-20735689396967 -51 40498374;\
    -3930433974969 -50 40498351;53337248829777 -51 40498347;-25402167842115 -51 40498342;32052\
    877056799 -51 40498319;-19172726838135 -51 40498315;-5845426800995 -51 40498310;-711587641\
    717 -49 40498255;91117409655913 -51 40498252;-63744674248889 -51 40498246;22311045925513 -\
    51 40498191;52548313242867 -51 40498187;-24303052679325 -51 40498182;-6442700091539 -51 40\
    491407;136280531580111 -51 40491404;143292014271651 -51 40491372;-25940648854647 -50 40491\
    311;-234882223497023 -51 40491308;-22440203432521 -50 40491307;-12623746662549 -48 4049130\
    5;-16011747022175 -49 40491215;-99499757622009 -51 40491212;71687417776691 -51 40491211;17\
    833211187637 -50 40491209;-13774723298789 -50 40491206;-1514625206389 -46 40491183;-118110\
    366133565 -51 40491180;21977815435467 -50 40491179;102245066837491 -51 40491177;1976651644\
    4507 -48 40491174;20025997941131 -49 40491173;2366861583387 -51 40491151;6137893710441 -4\
    7 40491148;-107974572205 -48 40491147;17266189276249 -50 40491145;109796146080373 -51 4049\
    1142;-66937633115025 -51 40491141;-92234566326283 -51 40491140;-1693495287167 -50 40491084\
    \x3b-1059739659035 -48 40491081;14743153082945 -51 40491078;-19904721725471 -51 40491077;-\
    26002062033243 -51 40491076;-14878233015331 -49 40491055;91120457907109 -51 40491052;-2602\
    7212030267 -51 40491051;-64933520672911 -50 40491049;180942325873121 -51 40491046;21659296\
    9357147 -51 40491045;23625471736035 -50 40491044;1538791808305 -48 40491042;-281405142996\
    3 -51 40491041;-1272869232425 -50 40487279;1086780266057951 -52 40487276;-47810841474493 -\
    49 40487275;2526126690021 -49 40487215;146740135307641 -50 40487211;342354904283301 -52 40\
    487209;47680415308277 -51 40487119;244336768178261 -51 40487115;-159458465403741 -51 40487\
    113;451120255177965 -52 40487110;-24341580803911 -51 40487087;-29684634999347 -47 40487083\
    \x3b-24734855586737 -49 40487081;-129637485548155 -50 40487078;575450118916091 -52 4048707\
    7;-24510924424583 -51 40487055;132101202875581 -50 40487051;132883751752355 -51 40487049;-\
    19936203362653 -50 40487046;-382631313494485 -51 40487045;109064199394385 -50 40487044;-49\
    43714686435 -51 40486959;154723670622313 -51 40486955;80097643727133 -50 40486953;36902952\
    186119 -50 40486950;-23481658748037 -51 40486949;167695399960285 -51 40486948;252092696719\
    561 -51 40486945;-1636709436157 -49 40482159;-128337976120719 -51 40482156;23898878787663 \
    -50 40482155;10631582391817 -49 40482095;-15996945559679 -51 40482091;-78223443282543 -51 \
    40482089;-5687046171873 -51 40481999;5702520365651 -47 40481995;-4050439511113 -49 4048199\
    3;-108823799014905 -51 40481990;-83686134029495 -51 40481967;22967977848353 -50 40481963;-\
    56526085535993 -51 40481961;-225870362721477 -51 40481958;338514332007 -51 40481871;-19083\
    5973036699 -51 40481868;19131247023049 -50 40481867;8362595952333 -48 40481865;78307186237\
    071 -51 40481862;-68248038404717 -51 40481861;-17474557594539 -50 40481859;-4091047516777 \
    -49 40481858;-1027318763947 -47 40481807;-57297335475 -45 40481803;-10706021153021 -47 404\
    81801;-34995155904689 -50 40481798;-1157685192021 -44 40481797;23124681143769 -50 40481794\
    \x3b-111433816202645 -51 40481792;20649950359027 -51 15645997;58512546243383 -51 15645993;\
    19852592617843 -51 15645933;-13663703335703 -51 15645932;-14930741180497 -51 15645929;1101\
    66748260993 -52 15645928;12681884337809 -50 15645865;9672067363073 -51 15645863;4394992974\
    4641 -52 15645861;-4809343507369 -51 15645769;11334604324807 -51 15645768;-35674195249 -4\
    6 15645765;9752870901995 -50 15645763;-3505778608691 -51 15645709;14130880882595 -50 15645\
    707;6729614869645 -51 15645705;829610569253 -51 15645703;12974517629601 -51 15645701;64245\
    70733435 -49 15645698;3640765024141 -51 15645697;28965569647323 -51 15645696;-108848123237\
    6569743014683994879 -103 8319340;-541094055814656447468399608623 -102 8319339;-37995356184\
    02988151967783866135 -102 8319115;218745435437902592955558201683 -100 8319114;-21542385116\
    13090768530058138641 -103 8319113;99531421760674654041248217673 -100 8319109;4017948506540\
    3941071582412073 -102 8319108;-2614704564380515846081492128517 -103 8319052;-1717495680370\
    018019480598356923 -103 8319051;-1846578889392173101874049425091 -103 8319049;169090443965\
    766684691998818895 -102 8319048;758761720313532893875694454397 -103 8319047;13825534566926\
    742864956858127 -101 8319044;-286712957617020243371728654297 -102 8319043;-196066162148407\
    022106146776427 -102 8319042;168782038810118957151 -77 8116620;-2866694229486791671319 -7\
    7 8116588;2496767686560798240969 -76 8116364;-4103784406747638107331 -77 8116363;142436191\
    79529752968157 -77 8116362;-410447921163365241111 -74 8116361;12781820341874291948339 -77 \
    8116357;-117739601314235824521 -77 8116356;-1813340711212101129101 -75 8116300;45191089930\
    2276416979 -75 8116297;-297950124614567151747 -76 8116292;-10338511772999037846321 -77 811\
    6268;1984635659518995627673 -77 8116267;3430051956183387266361 -77 8116265;308946072182231\
    039683 -77 8116263;2048579229705470169743 -77 8116262;-648433329379842617631 -76 8116260"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 4609).take 459) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows.drop 1).take
        459 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 1 459 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3578).take 53) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows).drop
        506).take 53 := by
  have h := PrefixCheck326337.two 506 53 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.prefixPageLength
      (by decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 4609).take 459)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3578).take 53)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "274413600020080321231 -77 8116258;366\
    622683242848525179 -76 8116257;1028042401661667722151 -73 8057196;-8292779983577517170807 \
    -77 8057195;43501369818921881675791 -76 8057132;-6139427492810076750037 -77 8057131;108222\
    43290741289234315 -77 8057130;-2380500398224105013511 -76 8057129;13138838394496122990381 \
    -77 8057068;4688685213617158085639 -74 8057067;-11869683874854977421137 -77 8057065;256788\
    8983968071851 -68 8057063;50557404336043258505421 -77 8056972;16878740461790777623357 -76 \
    8056971;-190518642909102573917 -74 8056970;-5998826491110939719899 -76 8056969;23519113558\
    451512012109 -77 8056967;-9052184128700400164629 -77 8056965;5274231532671021596185 -75 80\
    56964;25776366592670773271755 -77 8056939;42988551026374133821953 -77 8056937;448096847182\
    2477774559 -76 8056935;26859111632621421335969 -77 8056932;26180314731447895128429 -77 805\
    6908;16264136946172197041557 -77 8056907;27798706312213070131199 -77 8056905;4547644075952\
    856733957 -77 8056903;1672945687809167639415 -76 8056900;29373578892848166957037 -77 80568\
    99;7990704075875953143761 -77 8056898;5112249378056688860761 -77 8049004;88346361610017049\
    03625 -77 8049003;-30536042210278591585893 -77 8048780;1026082246582157278757 -74 8048779;\
    -4665588068322018475059 -77 8048778;13291729756582774499647 -77 8048777;-35639251334222670\
    9009 -72 8048773;4815702207658178063079 -76 8048772;-21386062223780128944513 -77 8048716;-\
    9866675361484368466337 -77 8048715;8741964455204746527203 -77 8048713;-7058503557522424298\
    41 -75 8048711;-12595342596952617952771 -77 8048708;1886922810816518587517 -75 8048706;738\
    04980828753 -52 7338348;7046429696841 -51 7338283;105502777077975 -51 7338281;-20025224361\
    1 -48 7338220;25142432558779 -50 7338217;173321236942985 -51 7338216;11648465267451 -51 73\
    38187;76350803158543 -51 7338185;-18242654839723 -51 7338183;107846674034253 -52 7338182;-\
    69429351017 -44 7338155;-5709931389795 -50 7338153;-9097907697055 -49 7338151;212699719889\
    7 -50 7338150;88523766067635 -52 7338149;-4071572559039 -50 7338123;4016567932747 -48 7338\
    121;-2034504633589 -49 7338119;6197463276797 -48 7338118;13496269769117 -51 7338117;492659\
    81527485 -52 7338116;-1747488675821 -49 7338060;17433986148169 -50 7338057;12888855071109 \
    -51 7338056;5325824580497 -49 7338054;-11386183983621 -51 7338053;10018914538495 -51 73380\
    52;37438052509601 -52 7338051;-6305225328125 -51 7338027;5450462878665 -51 7338025;1084062\
    052065 -51 7338023;698087053205 -48 7338022;-3138364671613 -50 7338021;2111254647005 -50 7\
    338020;4775382914763 -51 7338018;25564795709855 -52 7338017;1519690614821 -51 7330156;-508\
    97169256655 -51 7330092;2642761854501 -49 7330091;17988028767759 -49 7330089;-202954603439\
    11 -51 7330059;-61772216227251 -51 7330057;-22120013571937 -50 7330028;-18265899853065 -5\
    1 7330025;-1923354353259 -50 7330024;-11407086322765 -49 7329996;-3549754761219 -50 732999\
    5;61276945249187 -50 7329993;-11080567073949 -49 7329992;-9573940948529 -49 7329991;145534\
    89255441 -51 7329990;-12212670446073 -51 7329964;3012577301475 -50 7329963;17472846521007 \
    -50 7329961;1162057282667 -51 7329960;-5287139763763 -51 7329959;33154289939343 -51 732995\
    8;2020417432695 -49 7329957;-15804009697733 -51 7329932;196242247191 -46 7329931;123571700\
    60845 -51 7329929;-3684711752261 -50 7329928;-6866047220491 -49 7329927;-7778347596005 -5\
    0 7329926;228740270027 -50 7329925;-5049332339017 -49 7329924;-15447902862527 -51 7329868;\
    11665703516051 -51 7329865;-17879031928527 -51 7329864;7577427391401 -51 7329862;141816221\
    77113 -51 7329861;-2869195311135 -49 7329860;-21555052813717 -51 7329836;7937414561689 -5\
    0 7329835;2940312882867 -46 7329833;6046839050671 -51 7329832;3602802827897 -50 7329831;51\
    100586104443 -50 7329830;388254643223 -49 7329829;35666709928491 -51 7329828;846536190297\
    5 -51 7329826;-2458738022459 -49 7329825;174000003539993 -52 7326060;-82859986443015 -51 7\
    325995;19264753602591 -49 7325993;51474206653101 -51 7325932;-27395414824861 -50 7325929;1\
    06396368467979 -52 7325928;14249156087497 -50 7325899;827673965823 -51 7325897;-1404407406\
    3831 -51 7325895;43865600451209 -51 7325894;8827181726725 -51 7325867;7527117678081 -51 73\
    25865;6105660841393 -51 7325863;20809410951369 -50 7325862;86283385003251 -52 7325861;4250\
    462305279 -47 7325835;-50709390600533 -51 7325833;51724072811959 -51 7325831;-711254119291\
    9 -50 7325830;-14308902929443 -51 7325829;23738552759713 -50 7325828;-25516276075913 -51 7\
    325739;106849343603597 -51 7325737;-31632500358829 -50 7325735;-7512380786037 -51 7325734;\
    964984026727 -49 7325733;-27268845746017 -50 7325732;16577419201867 -49 7325729;3725551680\
    123983719755 -76 7270764;14939912903768828849355 -77 7270763;-22259635952825734626221 -77 \
    7270699;-1769234037762472345653 -77 7270697;-51913508263464385014425 -77 7270636;-28349481\
    93078106581409 -76 7270635;16788787282180355739363 -77 7270633;-2009011850790937687177 -7\
    5 7270632;-4033401464257669323025 -77 7270631;-2974115905674080296995 -75 7270571;97304798\
    1759702553207 -77 7270569;-1083511147031224463763 -74 7270567;33849023691809828030815 -77 \
    7270539;13944090234024368351629 -77 7270537;1332565594710933357 -64 7270535;39655871032860\
    208591915 -77 7270533;391157959433209472365 -75 7270532;-29736837021344467973297 -77 72704\
    76;19822034612077388899931 -77 7270475;-461187075636299809661 -74 7270473;-139697288718616\
    18155961 -77 7270472;-2815773037418233965043 -77 7270471;1008419199835937752101 -77 727046\
    9;3329050569770777856047 -75 7270468;69745608448921236733 -75 7270467;37725905113843075007\
    3 -74 7270466;-18520056491487 -51 7265676;24258277703401 -51 7265644;-12898776625895 -51 7\
    265580;6473381986939 -50 7265579;-29478876321299 -51 7265548;22637987648577 -51 7265547;-2\
    2547654179457 -51 7265545;-4585025382855 -49 7265544;3004697146825 -51 7265516;62154061069\
    39 -51 7265513;-2169258375187 -51 7265512;-10460223887803 -51 7265452;-6118965269679 -49 7\
    265451;32323714469655 -51 7265449;-2615398137909 -48 7265448;5275459849201 -49 7265447;-77\
    37387863227 -50 7265445;-285238754193 -46 7265420;11325726514291 -51 7265419;-165534075655\
    29 -51 7265416;-7191347038975 -51 7265415;-16080746468285 -50 7265413;27337192953119 -51 7\
    265356;-118522330707 -45 7265353;-485287406571 -51 7265352;5855785672773 -51 7265349;12554\
    433283843 -51 7265348;212504081007 -50 7265324;16201569546033 -50 7265323;321032446711 -4\
    8 7265321;-39460051134091 -51 7265320;9173623548437 -50 7265319;9955466400539 -51 7265317;\
    554590768603 -51 7265316;-1228110794733 -50 7265314;-474862624679 -48 7265313;-24938288038\
    1 -50 7265292;-168266495645 -50 7265291;13361892182031 -51 7265289;19655582133453 -51 7265\
    288;33184767726009 -51 7265287;31726279091815 -51 7265285;3693969639055 -51 7265284;125617\
    75031387 -51 7265282;36614141983241 -51 7265281;25964508148987 -51 7265280;-20130855864609\
    7 -50 7262572;-51112626361359 -49 7262571;-176210403887387 -50 7262508;-21058907076851 -4\
    9 7262507;-910450647877 -43 7262505;-162910149781435 -51 7262475;-87228251321539 -50 72624\
    73;-370818384494835 -51 7262444;-58323038563619 -50 7262443;157503055141707 -51 7262441;-7\
    3288399122321 -50 7262440;49793146420995 -49 7262439;-487724373277209 -51 7262380;35254634\
    640811 -51 7262379;-158904552890087 -50 7262377;-64498985394851 -49 7262376;-3522218585267\
    1 -51 7262375;-36826891765565 -49 7262348;79659908193823 -51 7262347;-101356937480631 -51 \
    7262345;-2872792479761 -47 7262344;-2719532228459 -44 7262343;-341641737436029 -51 7262341\
    \x3b178896448653927 -51 7262340;-501724334534379 -51 7262284;-81752707604981 -50 7262283;-\
    98339606815989 -49 7262281;-398388486918103 -51 7262280;32749219786625 -49 7262279;-262544\
    337947455 -51 7262277;-65881593167983 -51 7262276;-145346908623373 -51 7262274;-5048691640\
    260003940947 -76 7261548;968374516533989466593 -74 7261547;-1693077319603859514083 -77 726\
    1483;-1678895390017022024001 -74 7261420;177748077060785111119 -72 7261419;-27327434554434\
    4630943 -75 7261417;-12169208209096331483425 -77 7261416;11011141507197253745471 -77 72614\
    15;-5006939150098056354545 -75 7261355;-1510160978383464327983 -77 7261353;-11095739646554\
    773588509 -77 7261351;-2774011297062326560559 -76 7261349;4295588965601570730279 -77 72613\
    23;642249696062148454621 -74 7261319;236695218969468064127 -77 7261317;-410121153947813236\
    33 -69 7261227;-1863035244918176445181 -77 7261225;-2715661359984243080941 -77 7261223;-40\
    70853448755921794659 -76 7261221;902648669267179207127 -75 7261220;2425780394614235141787 \
    -77 7261217;6647915747743493352159 -77 7261195;-2347321938241428951009 -77 7261193;-831870\
    2001264589703911 -77 7261191;-8088874289120341340285 -76 7261189;1667102991433177879265 -7\
    7 7261188;-4358325262708075673881 -76 7261185;-99031956743527649855 -72 7261184;-833555362\
    6339 -51 7075212;7117258483513 -48 7075180;-33957276060235 -50 7075116;14284134788837 -51 \
    7075115;7517221875605 -49 7075052;16048246644915 -51 7075049;-29611407425305 -51 7075020;4\
    23505639355 -48 7075019;-62013212812629 -51 7075017;-9068058831955 -51 7075015;-3354996640\
    2697 -51 7075014;-2304908090065 -47 7074988;3328152085431 -50 7074987;-21095415007885 -51 \
    7074985;-17013024187219 -50 7074983;-83411499007759 -51 7074982;-827414570823 -50 7074981;\
    10007550501849 -51 7074956;23430690927819 -51 7074955;4742795987811 -51 7074951;5848090672\
    77 -49 7074950;-15195833403597 -50 7074949;-48975199779077 -50 7074924;1101514631153 -50 7\
    074923;-49461505506223 -51 7074921;5984120354761 -50 7074919;-7542586215091 -47 7074918;-4\
    6876204638317 -51 7074917;-1127404195249 -50 7074916;-60084680464573 -51 7074915;-45004081\
    3181 -48 7074892;-3800678199863 -48 7074889;10189555957455 -51 7074886;2961743001309 -50 7\
    074885;-111016720019 -49 7074884;-10589219193219 -50 7074883;-13454511266797 -49 7074828;1\
    0707609570617 -49 7074827;-14781293645671 -51 7074825;1463238634441 -49 7074823;-785356526\
    18739 -51 7074822;11476654520763 -50 7074821;28306639352541 -51 7074820;-11109670783353 -4\
    9 7074819;-12903927679357 -51 7074818;-2942008483205 -50 7074816;33868775791509 -51 707111\
    6;-3079177628165 -48 7071084;-55634278138723 -51 7071020;33084559239493 -51 7071019;-18793\
    75212493 -48 7070956;29140265670015 -51 7070953;-103701442696881 -51 7070924;1155666961633\
    9 -49 7070923;-24012390700123 -50 7070921;7222136808837 -48 7070919;192812184309 -45 70709\
    18;-4159581236743 -47 7070892;41825224656471 -51 7070891;-34863435643669 -51 7070889;19640\
    629702709 -50 7070887;101470982200491 -51 7070886;48737555690133 -51 7070885;610933950546\
    3 -51 7070860;13177826610281 -50 7070859;-17422236277265 -51 7070855;-8121621868605 -51 70\
    70854;-2004153077179 -49 7070853;-84705037548641 -50 7070828;11533085876727 -49 7070827;45\
    320995316037 -51 7070825;102559621146201 -51 7070823;16445337396793 -51 7070822;1098315206\
    205 -50 7070821;5488592442427 -51 7070820;51583213829775 -51 7070819;-23899657902699 -51 7\
    070732;16116441953209 -50 7070731;-38787919960879 -51 7070729;13151030242689 -50 7070727;-\
    2344544593163 -47 7070726;-55428989479779 -51 7070725;2300476057441 -51 7070724;-833970387\
    52885 -51 7070723;-19236149596925 -50 7070720;-56288063979731 -51 7058828;-85143071262115 \
    -51 7058796;-137478179372145 -50 7058732;28413180740555 -51 7058731;4245730282449 -48 7058\
    729;-4160746274279 -50 7058668;-6591001939167 -50 7058665;33746514496207 -51 7058636;52187\
    44372069 -51 7058635;-2133325117961 -45 7058633;26820099060859 -51 7058631;-5537537042969\
    3 -50 7058630;-54137816229897 -50 7058604;-151085269372835 -51 7058603;-26172927264369 -5\
    1 7058601;-27371000924633 -50 7058599;1966502759717 -49 7058598;7854483157217 -48 7058597;\
    -40471159428893 -50 7058540;-57899353582515 -51 7058539;-72337253451355 -51 7058537;302220\
    60681007 -51 7058535;12171721633463 -51 7058534;-32709263588243 -51 7058533;1290705264193 \
    -48 7058531;-23299121000163 -50 7058508;-88392057847 -41 7058505;-98975377741139 -51 70585\
    02;-9258031711463 -49 7058501;10876164169849 -50 7058499;-177929707762265 -51 7058444;-818\
    43840746579 -51 7058443;150181281958245 -51 7058441;-39924387268669 -51 7058439;-165530263\
    6433 -46 7058438;-68798418809899 -51 7058437;2066491709969 -50 7058435;-120356034283247 -5\
    1 7058434;-4762807929105 -50 7058432;-480811445585219 -51 7008556;65153114611 -43 7008553;\
    -10224729383349 -46 7008492;32152936620283 -51 7008491;-71761842371821 -49 7008489;-885814\
    64514725 -51 7008487;-208551051235799 -50 7008425;-58529396016543 -49 7008423;-36182712099\
    231 -51 7008364;-133409124799847 -50 7008363;-295726082323693 -51 7008361;-24577703954662\
    9 -51 7008359;-382630282039389 -51 7008357;-121305440659797 -51 7008356;-159491231665225 -\
    51 7008355;-171865666771953 -49 7008329;147943250931559 -51 7008327;-118611286479733 -50 7\
    008325;-32025029091165 -47 7008323;-33812156937547 -51 7008322;8134797282297 -50 6992268;1\
    0049658522777 -50 6992236;4671491405027 -50 6992235;-2020315353003 -51 6992172;-6593225699\
    103 -50 6992171;-25622523916811 -49 6992108;21574266586051 -50 6992107;-118222966636907 -5\
    1 6992105;-55005287757975 -51 6992103;-128825314105285 -51 6992044;76575619517003 -51 6992\
    043;403885526277339 -51 6992041;-72651063744295 -50 6992039;-11403586413731 -47 6991980;-2\
    31990266573957 -51 6991979;199589935542123 -51 6991977;-26989042842361 -51 6991975;-120924\
    708017369 -50 6991973;115080846089993 -51 6991971;-258172958244287 -51 6991948;-7576185376\
    1013 -49 6991947;-16693366881391 -51 6991945;-5866205723705 -51 6991943;-344120002346371 -\
    51 6991941;-95285968254593 -50 6991939;-54872590603113 -50 6991938;3830326190235 -48 69912\
    12;-4455688660425 -50 6991211;41056821106959 -50 6991148;4812063757051 -50 6991147;4022591\
    3798083 -51 6991145;3223646281235 -49 6991084;10185637036873 -47 6991083;4717561278185 -4\
    8 6991081;15679850048539 -49 6991079;126150591621567 -51 6991020;-38120599516035 -49 69910\
    19;-158386916215505 -51 6991017;85004987578723 -50 6991015;3180282842755 -48 6990955;47874\
    667024635 -50 6990953;6148889574439 -48 6990951;20387331891355 -49 6990949;2401545268675 -\
    49 6990892;-42374090647705 -51 6990891;19517800645041 -50 6990889;84136115465425 -51 69908\
    87;-72859876358883 -51 6990885;29455470048863 -50 6990883;-7760636900861 -50 6990881;16530\
    694982611 -48 6990860;-69192513504853 -50 6990859;-80283875540925 -51 6990857;126977530980\
    535 -51 6990855;-42487154404981 -49 6990853;73438786992539 -50 6990851;-12486538312057 -4\
    9 6990849;-33765326559131 -50 6990848;2118569849138598271915743803845 -104 4057451;3846631\
    93968053748697849273703 -102 4057195;298447251494605120397099848069 -101 4057193;960791802\
    9352960500875891819 -99 4057192;874485703842514188434884935833 -102 4057188;15810346806644\
    39819835304794063 -103 4057187;-84578607672031617664067732813 -102 4057131;170892602361479\
    1284882838719127 -103 4057128;251610016638706093471347408027 -103 4057126;3164570849992808\
    9521302732373 -99 4057123;2445516338177907043748953026503 -104 4057121;107391878311049 -5\
    1 3011947;31470902423777 -51 3011851;51184839101757 -51 3011849;41202414871373 -51 3011787\
    \x3b9333213264305 -51 3011784;7444804519001 -48 3011782;-25994655990235 -51 3011755;-18545\
    649123627 -51 3011752;18572916964405 -49 3011750;146491691335381 -52 3011749;-406951022550\
    29 -51 3011691;7196900744579 -51 3011689;27589500785003 -51 3011686"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 5068).take 453) =
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.rows).drop
        460).take 453 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 460 453
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3631).take 65) =
      (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.rows.drop 47).take
        65 := by
  have h := PrefixCheck326337.one 47 65 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 518
    (certificateNumeral% "892923626432256417086907630870245451538390295893143559754320896703586\
    6826348449693881649652842302292251874445680999589737897950476835429410153909857132227499\
    4586248043474746733595072188450730775777754902972915349727993581699678208370428718069519\
    3275089556239047648447332986675710694252612934079698261")
    ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 5068).take 453)
      ((EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3631).take 65)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice015
end
end

/- ENReplay.Coefficients.Block330UpperMerge05Part0000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.source ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (139, 440,
    (certificateNumeral% "720232368796380482784758220850158729070337506741221060475353435202442\
    7328859206404804467130264986400790181104939842930562102733575736041571049321369906113840\
    4986555243446578007904462042528555744465444380375548417972359331701694568819790061157335\
    20768930949958775970873461230001028923183579675986262054229")
    ), (512, 102,
    (certificateNumeral% "898846567431413437017775666390848556998773753024738740549610008540413\
    5795034400270432632874230745718596436008420768522019887028705823558187188020983777224177\
    7984484969060032264281158316297193396276152041117918836397044093097181692312075354947798\
    260291561896305541422477063478049838757631758191312832204636160")
    ), (471, 201,
    (certificateNumeral% "119846208655974614116777443140486120966495042244513485908347829158829\
    5901432404200040857813957315137139071699299585794758335033688913061640360007918485233146\
    8297639695406496953713337105941922923081775859871704994536442949647108506383334625414281\
    3008012981326170001180999295380052864691458467743445755527441066")
    ), (269, 331,
    (certificateNumeral% "324843800379999969345112746262506277029207561919889151010902797528504\
    1946578089881770371424484710216419894736818580781280305811784612332568274337679186956865\
    0382915920186035427350240847966748084573064846580912643574657232460202874505493968443520\
    85677143051498754064226933426397187742717269")
    ), (461, 180,
    (certificateNumeral% "285735625389634745242123626934865721690797819110660705114159716829250\
    1405607116142230844755055943151785431820045190718009547312652625553603956888368762991865\
    4675769298872733077509744697214760550887626664021278702859833728914984905062849031339769\
    413962092160082932651608127051951148855202334389659762688")
    ), (347, 182,
    (certificateNumeral% "140582063332341419959280953336385120908541699233024951924481001882879\
    9028782021217069079001061588523796962352046389046859751945655154840537691467206522353028\
    9080468292919771500923530424747503762855847907305027524728713571413855425013817909842317\
    040217657312348969920621185184046052086808023253400916924039168")
    ), (332, 219,
    (certificateNumeral% "140555034920506519185066304383549000114648105566785117926043936353699\
    8723550517383875728236125880928758929853850314266721728331656004392518526213192047552539\
    2279283040969488800561225236242776231282104973365041210472365202259038227715213273984838\
    077932722387006297643277740489759118137195653591146369126580304")
    ), (311, 201,
    (certificateNumeral% "230474138258660120993856879542035747660819259482799957710892771061966\
    1305145497088384634249030277524078109427529165388610555802416838172724419893343752312179\
    1404178341682987218758577891709683425521201703213146198733711799244375017962285266713087\
    3217543881440556769350208251095788408581550910666137293296644")
    ), (337, 228,
    (certificateNumeral% "293733183884103996178922650891822655153174350145678666830955103355265\
    0131424952035948717222558808228285042118234470068865157561233254917150152392920510712199\
    5983658527909720437721923191695341785237389194081530451627613397874584925506677577155296\
    1541")
    ), (149, 39,
    (certificateNumeral% "763863475047906949015770007423986316327673878212548191543986440017913\
    426962037840495341401994944411211646631936"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice018.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows.drop 3328 =
    [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000Slice006.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows.drop 6731
    = [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001Slice013.prefixPageLength))
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000Slice018.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.checked.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0000.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0000
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.source ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (409, 273,
    (certificateNumeral% "142250974568103557847036837742429783319908967677318442507094932969568\
    7158993289429445266795907070374126704709376110513304562319914502740783460549526779281512\
    67486948003478409846781877635049718914056320342377136085359634280933503810072487482709")
    ), (496, 171,
    (certificateNumeral% "119143985110015468362225746145109361552962929423474623192421292691216\
    0604323887850915781687402047476056902509581228158318557046471232154615193105002973825818\
    6275480715763158661003268543667589914777036727495726840830566630857512960118301775370444\
    3843256005248127191100999443561795139486862284225172632595180032")
    ), (426, 232,
    (certificateNumeral% "101123345644267280782662837560354847087301128973094723837265658742649\
    3555914582266117956973307938325066540021013783277310261933592754513995781088653101437353\
    0015056868737666339613602966017588710610513690912267273742711582283618021985263501123136\
    0400751780096244040485802131290352171264682")
    ), (465, 178,
    (certificateNumeral% "495672302825927687598937583341154561293767851488107621727926090267801\
    5872633792556415898896164679946287019965629386276104716654471084165598440240031263071673\
    2521833170085125713380570186546586523934677855947378979632779444850705042769719093041772\
    093903808492881151196288117644367757312")
    ), (412, 191,
    (certificateNumeral% "573311390362081724937486123244996427232666689244651791829918796239648\
    8936871289650966623620922147853521813988883370267764434401535614582816345443454992387670\
    6039645108747332074221989887930625129135748724354584133287468865388861840355366456863877\
    56832219677201590725252926979495111874731784827504600064983040")
    ), (474, 147,
    (certificateNumeral% "119845523057889219809743983536247543647043365165743907332594693398508\
    5129652441086522773060924123619752805056711680951766522413872793114716494154532504888190\
    7593692044408812848836572980064555789472377093862724715293384261257299296448590146348979\
    5352669809600215003927735671651292513144494336145251104864084010")
    ), (490, 45,
    (certificateNumeral% "158780342118113951645974400718289860394328459946083130843421066658760\
    62154778067445661450922768236352528057180727174834482559387950029376168")
    ), (509, 58,
    (certificateNumeral% "663665120586112688106352082855901504084253808719951376229749446672970\
    0541883962185714353619501255849082817344471442455277173029945266401418562431770346840540\
    1933876711114572270575685111629415868384926722652460998685580282355459219644965530857818\
    592400338059264")
    ), (486, 131,
    (certificateNumeral% "119845294636809594848531462002426456305084204964354669443726817763359\
    8122725802959891858996194400624161644799931830492773809241542598610694730665280048445540\
    9301377813591610364248541250248798845094098804313042082686558369675527640011364996379521\
    1194225122853540842068633813636089681883874398648511646079647744")
    ), (442, 104,
    (certificateNumeral% "257435539498411889768801215546373504757785378883711250295629036989945\
    9646320666793525645930829183696146816773641450340160154248485191502835073492131341467485\
    2242845442036586768553333579259740104807676221626868698413987746275020854631708647085133\
    0362089154124655687527398872429606152746705545")
    ), (459, 53, 0), (453, 65,
    (certificateNumeral% "892923626432256417086907630870245451538390295893143559754320896703586\
    6826348449693881649652842302292251874445680999589737897950476835429410153909857132227499\
    4586248043474746733595072188450730775777754902972915349727993581699678208370428718069519\
    3275089556239047648447332986675710694252612934079698261")
    ), (484, 28,
    (certificateNumeral% "285557315944311127924909922812457782084227287605877209060748701034958\
    5932879033441047670213918020916945823131905111845032234685887174807511728075818911094393\
    5983495511705050399296709430175531996854112928362268188070262326135923872043670650257520\
    55851372298597657975937854575534117913621567251743986847580160")
    ), (365, 42,
    (certificateNumeral% "230206337164165083867242987664647704075662167703589768289029314147075\
    71103586963234997280534719597716091398636263563651981774913"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice017.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows.drop 6370 =
    [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002Slice012.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows.drop 3766
    = [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003Slice007.prefixPageLength))
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001Slice017.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.checked.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0002.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge04Part0003.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge05Part0001
end
end
