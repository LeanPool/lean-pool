/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083Signs -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083


theorem signs : replayResidualOK ReplayPentagon.isPentagon rows = true := by
  decide +kernel

theorem count : rows.length = 512 := by decide +kernel

theorem zeroCount : (rows.countP fun row => row.2 == 0) = 0 := by decide +kernel


theorem sorted : replayKeysDescending (rows.map Prod.fst) = true := by
  decide +kernel

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice083
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice084Signs -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice084


theorem signs : replayResidualOK ReplayPentagon.isPentagon rows = true := by
  decide +kernel

theorem count : rows.length = 512 := by decide +kernel

theorem zeroCount : (rows.countP fun row => row.2 == 0) = 4 := by decide +kernel


theorem sorted : replayKeysDescending (rows.map Prod.fst) = true := by
  decide +kernel

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice084
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice085Signs -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice085


theorem signs : replayResidualOK ReplayPentagon.isPentagon rows = true := by
  decide +kernel

theorem count : rows.length = 512 := by decide +kernel

theorem zeroCount : (rows.countP fun row => row.2 == 0) = 24 := by decide +kernel


theorem sorted : replayKeysDescending (rows.map Prod.fst) = true := by
  decide +kernel

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice085
end
end

/- EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice086Signs -/
section
section
namespace EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice086


theorem signs : replayResidualOK ReplayPentagon.isPentagon rows = true := by
  decide +kernel

theorem count : rows.length = 512 := by decide +kernel

theorem zeroCount : (rows.countP fun row => row.2 == 0) = 9 := by decide +kernel


theorem sorted : replayKeysDescending (rows.map Prod.fst) = true := by
  decide +kernel

end EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000Slice086
end
end
