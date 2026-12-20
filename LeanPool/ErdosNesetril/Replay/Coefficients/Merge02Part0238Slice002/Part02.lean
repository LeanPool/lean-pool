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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0466
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0949
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0963Slice017
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0964Slice001
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0965Slice000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0965Slice029
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0971Slice014
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0972Slice003
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0972Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0974Slice004
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0974Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0975Slice008
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0975Slice035
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0977

/-! Verify an ordered batch of coefficient merge pages. -/

@[expose] public section

namespace EN.Certificate.ReplayResidualRows.Merge00Part0963



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.source ++
    EN.Certificate.ReplayResidualRows.BlockSource328.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (283, 252,
    (certificateNumeral% "463004371015643308018786850199225183066691038538146665895492611231813\
    3556747000724080835435542699384010364370007486932307967855463113650142416121455286073089\
    5200632733459033874579758792972287189473050228004812136155533440682886561935951250003326\
    336036606788310018343442928981")), (3, 0, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows
    EN.Certificate.ReplayResidualRows.BlockSource328.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows.drop 286 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource328.rows.drop 16636 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0963Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0963Slice033.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource328.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows
      EN.Certificate.ReplayResidualRows.BlockSource328.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource328.keysMatch).trans
    (ReplayPlan000325.sliceKeys _
      EN.Certificate.ReplayResidualRows.BlockSource327Rows112Count004.rows
      EN.Certificate.ReplayResidualRows.BlockSource328.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0963
