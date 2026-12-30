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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge04Part0058
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0117
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge05Part0029Slice028
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge05Part0029Slice052

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

/- ENReplay.Coefficients.Merge05Part0029Slice000 -/
section
/- ENReplay.Coefficients.Merge05Part0029Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge06Part0001Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice001.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice002.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 1024).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice003.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 1536).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block325UpperMerge07Part0000Slice004.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2048).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-44121834416345 -48 114667626;20117357471\
    865 -50 114667624;-60168868532617 -50 114667621;-9413925403311 -51 114667619;12363224883525 -4\
    9 114667594;778060717005 -51 114667592;93944551011981 -49 114667590;-120197269731243 -48 11466\
    7589;-166862210074159 -51 114667587;216309876910813 -51 114667586;-25415584908655 -50 11466702\
    4;-314532156633337 -51 114666928;-6411588461707 -48 114666927;-25610282815415 -51 114666925;12\
    413406053801 -50 114666896;3655588467231 -50 114666893;-92489297811453 -49 114666672;982268043\
    15225 -51 114666669;5207065664897 -48 114666668;-55649702499231 -51 114666666;27399623516917 -\
    50 114666661;-1682612790417 -45 114666544;10199925509691 -50 114666543;16908150138751 -49 1146\
    66541;18828024991139 -50 114666540;110090480332949 -51 114666538;-2419112568789 -51 114666536;\
    27983390798843 -50 114666534;101742257130455 -51 114666533;2644322550319 -49 114666531;-320392\
    2330741 -51 114666529;-14521448024633 -50 114666512;-1608766375407 -51 114666509;-436828164714\
    3 -51 114666508;-10680541353981 -50 114666501;7358892617699 -50 114666497;152471907839333 -52 \
    114276784;-1047261100053 -49 114276752;47902479881935 -52 114276751;2805657451097 -48 11427665\
    3;-642125354309 -47 114276652;125824746434433 -52 114276649;-16424388343665 -51 114276621;1257\
    053382229 -48 114276620;6444494947591 -51 114276617;39369343325061 -51 114276616;250339692804\
    1 -50 114276560;-6395915094577 -51 114276559;811680475793 -49 114276553;-4559958769703 -49 114\
    276552;63644610729843 -52 114276551;13711020477343 -50 114276525;475317437857 -49 114276524;26\
    671270127141 -51 114276521;2902612624753 -51 114276520;-2061721205193 -51 114276518;1434708233\
    63509 -52 114276517;17373613308929 -51 114276461;938831702281 -49 114276460;7393320370413 -51 \
    114276457;-10823652223753 -50 114276456;-6742921060397 -51 114276454;201927525005 -48 11427645\
    3;9052931055051 -49 114276451;-32618267174227 -51 114276400;19176163790853 -51 114276399;-2645\
    7247912843 -51 114276393;1409712545893 -49 114276392;-3430029577255 -49 114276391;513600403963\
    1 -51 114276389;12355064306859 -51 114276387;53091677241451 -51 114276386;107378933957423 -51 \
    114273808;21626539769393 -51 114273712;-19729283902097 -51 114273711;7603457441829 -51 1142737\
    09;-36276189287467 -51 114273680;12142095757351 -51 114273677;88417831844103 -51 114273520;288\
    64544888031 -51 114273519;-25858422107539 -51 114273517;-7214227769167 -50 114273516;-20384669\
    31349 -49 114273488;-690858987187 -51 114273487;10962469110575 -51 114273485;-2681119834083 -5\
    0 114273484;60603830514915 -51 114273456;112068385086177 -51 114273453;-20732208549961 -51 114\
    273452;5034590585393 -50 114273447;3148280488847 -51 114273446;16367790579023 -49 114273445;45\
    101605312863 -51 114273328;15983107723019 -51 114273327;-9360042221657 -50 114273325;-59562677\
    0845 -48 114273324;2837019262487 -51 114273321;-5150847712947 -50 114273320;-2021250019373 -4\
    7 114273319;2431444667739 -51 114273318;-1099255500031 -48 114273317;9466611859027 -51 1142733\
    15;-5285710642457 -49 114273313;-22016479944227 -51 114273296;19037293769509 -51 114273293;258\
    4355230377 -50 114273292;-13616669920179 -51 114273285;-4750725006629 -51 114273281;-691566085\
    3365 -49 114272784;-134606513521943 -50 114272688;-15989140992925 -50 114272687;2023602858706\
    1 -51 114272685;-763952725023 -50 114272656;-3771538483897 -50 114272653;-117634034294865 -50 \
    114272496;-145942976527819 -51 114272495;1559143688083 -51 114272493;21914880628627 -49 114272\
    492;-42458298295237 -51 114272489;-38230759849093 -51 114272487;23405705948473 -51 114272464;-\
    51569220502433 -51 114272463;1183516973897 -49 114272461;34493864142819 -51 114272460;21963599\
    80743 -48 114272457;1420482488941 -48 114272456;7317481045805 -50 114272455;4398919971527 -49 \
    114272454;-282777076026507 -51 114272432;25527908832749 -50 114272429;6354107037533 -51 114272\
    428;-261198986776811 -51 114272423;-18466485137691 -49 114272422;44732346164483 -51 114272421;\
    -18927531007513 -50 114272304;-55895205546017 -51 114272303;74380936578841 -51 114272301;14342\
    70840083 -46 114272300;-60930666346509 -51 114272297;1760776619509 -49 114272296;6778493134103\
    5 -51 114272295;35416555309205 -51 114272294;66734802653729 -51 114272293;-999016527651 -50 11\
    4272291;25936064296611 -50 114272289;50429342702965 -52 67108335;-2863366146139 -51 67107983;6\
    59008098143 -49 67107978;119127588199943 -52 67107977;-951774717541 -49 67107973;6309584243223\
    9 -52 67107972;-2656532659267 -51 67107919;17432886950281 -50 67107913;1742960674245 -48 67107\
    912;15648787208561 -50 67107911;-920979679097 -47 67107908;7992252749255 -51 67107907;14414858\
    095019 -50 67107906;-1418486417425 -49 67107855;3858925672171 -51 67107853;-345879385517 -48 6\
    7107851;-4508125740111 -51 67107844;6368858601773 -51 67107842;7492950482463 -51 67107841;4459\
    0824220863 -52 67042799;-72162822161877 -51 67042607;994375544843 -48 67042606;63919124773047 \
    -52 67042605;835859671465 -50 67042602;-9526198980917 -51 67042601;-2715768066191 -50 67042543;\
    15639580493437 -50 67042541;7812740802743 -50 67042540;8946775729699 -48 67042539;83278781691\
    13 -51 67042537;3980292766739 -51 67042536;5657409039811 -50 67042535;20675566067231 -51 67042\
    447;1617625507011 -50 67042442;2346978551761 -50 67042441;25036980991535 -51 67042439;-9517747\
    17541 -49 67042437;63095842432239 -52 67042436;6270101064121 -50 67042383;-4626829310229 -49 6\
    7042377;8110364225825 -50 67042376;33387490805 -42 67042375;-920979679097 -47 67042372;7992252\
    749255 -51 67042371;14414858095019 -50 67042370;103072748657 -50 67042319;-16224488895941 -51 \
    67042317;-491553700329 -51 67042315;-9706201530425 -51 67042313;-3797388974561 -50 67042311;-4\
    508125740111 -51 67042308;6368858601773 -51 67042306;7492950482463 -51 67042305;2261595895285\
    1 -52 67040751;-43672629171229 -51 67040687;46960871679735 -51 67040686;147330857337277 -52 67\
    040685;-288270075669 -48 67040623;39597200600213 -51 67040621;-205940220123 -46 67040620;63092\
    962914673 -52 67040619;1155764430131 -51 67040399;67979688705909 -51 67040398;55414406715203 -\
    50 67040397;28515806681165 -51 67040395;5058449604363 -49 67040394;204834082678291 -52 6704039\
    3;835859671465 -50 67040389;-9526198980917 -51 67040388;15927848931157 -50 67040335;4340214326\
    8009 -51 67040333;12543698995881 -51 67040332;10292980562717 -48 67040331;67500467635607 -51 6\
    7040329;-3621666913059 -49 67040328;30892457057237 -50 67040327;8327878169113 -51 67040324;398\
    0292766739 -51 67040323;5657409039811 -50 67040322;2940045583507 -50 67040271;-1255213410507 -\
    47 67040269;2275481383807 -51 67040267;-9706201530425 -51 67040260;-3797388974561 -50 67040258;\
    28454477434953 -52 67039727;6107025207409 -51 67039375;79659264143167 -51 67039370;4723122587\
    58955 -52 67039369;46960871679735 -51 67039365;147330857337277 -52 67039364;19784338601835 -5\
    1 67039311;68237683373925 -50 67039305;-19845493319531 -51 67039304;21689432975895 -49 6703930\
    3;39597200600213 -51 67039300;-205940220123 -46 67039299;63092962914673 -52 67039298;594645104\
    72563 -52 62914031;32587781480255 -51 62913967;1168754850911 -49 62913966;73313097847129 -52 6\
    2913965;1223082786549 -50 62913903;12440427946225 -50 62913901;34309490813719 -52 62913899;-18\
    6353051251 -44 62913679;16008257986433 -50 62913678;-3911225303781 -50 62913677;1543383826939\
    5 -51 62913675;4149317593075 -51 62913674;59636512731127 -51 62913673;-144904032375 -51 629136\
    69;9363400107435 -50 62913668;13001433977101 -50 62913647;6486912405807 -49 62913645;356283933\
    1643 -49 62913643;147466134647 -49 62913641;40744600984889 -52 62913640;-12900346457465 -51 62\
    913636;12720098351485 -51 62913635;-6709424930491 -51 62913615;3899347426413 -48 62913613;1813\
    7468995983 -50 62913611;22705133046199 -51 62913609;-1097969141815 -47 62913608;4588609882495\
    1 -52 62913607;-1383754077731 -50 62913604;1302332887961 -50 62913603;1420045055459 -48 629136\
    02;23043143467731 -51 62913583;2701716746495 -49 62913581;10454510779093 -51 62913579;-1587782\
    1426627 -51 62913577;-5110145486789 -51 62913576;9323727835439 -50 62913575;3624417599657 -49 \
    62913574;-12000529464499 -51 62913572;-5103426035067 -50 62913571;832028629117 -49 62913570;34\
    87930119273 -49 62913551;2903225230169 -51 62913549;6488133176569 -51 62913547;2024631537903 -\
    51 62913540;-303518355933 -51 62913539;5994313389321 -51 62913538;-1963895751491 -50 62913537;\
    48808978021715 -52 62913007;203587033369 -48 62912943;1168754850911 -49 62912942;7331309784712\
    9 -52 62912941;-4633502691727 -50 62912879;12440427946225 -50 62912877;34309490813719 -52 6291\
    2875;-8361429298347 -48 62912655;-47089693720845 -51 62912654;-104855991371 -42 62912653;-4623\
    8238288963 -50 62912651;-200737362349 -51 62912650;55453067553785 -51 62912649;23232327576711 \
    -51 62912645;6936689333935 -51 62912644;448778486253 -51 62912623;-2240062709569 -51 62912621;\
    -8293204155277 -50 62912619;3753059985551 -50 62912617;99957147542683 -52 62912616;67431663328\
    87 -50 62912612;14624533481241 -51 62912611;6988249348767 -50 62912591;-2126341856753 -51 6291\
    2589;54794247996709 -51 62912587;-70213224851997 -51 62912585;-2015290253461 -47 62912584;2801\
    3497306527 -52 62912583;-34458952893213 -51 62912580;-6318046129825 -50 62912579;692190377873 \
    -48 62912578;927579108027 -50 62912559;2701716746495 -49 62912557;10454510779093 -51 62912555;\
    39727569573713 -51 62912553;-12878867723359 -51 62912552;33287020699069 -51 62912551;362441759\
    9657 -49 62912550;50098327409827 -51 62912548;5213427784297 -51 62912547;165129069655 -51 6291\
    2546;1216251217689 -51 62848495;-24521071381885 -50 62848431;14234599016393 -51 62848430;28482\
    94465783 -47 62848429;-3232870799027 -49 62848367;3556893187047 -50 62848365;-6335409297387 -5\
    0 62848363;-67025352368987 -51 62848303;-44858809730341 -51 62848302;-36944616527865 -51 62848\
    301;-36342428695391 -51 62848299;-10866736341925 -51 62848298;9008700996303 -50 62848297;-2947\
    340341523 -50 62848271;-2477549759133 -50 62848269;-20214918928909 -50 62848267;-6026290780787\
    3 -51 62848265;-5676925053599 -51 62848264;-1373471212151 -46 62848239;5914485582813 -51 62848\
    237;25318747404647 -51 62848235;-5836012829307 -51 62848233;-109417788127 -51 62848232;-568677\
    1604409 -51 62848231;-677147066667 -50 62848143;-34918532933533 -51 62848142;-21966456446393 -\
    51 62848141;31201447375659 -51 62848139;61274527249457 -51 62848138;30361079034191 -50 6284813\
    7;15817981830915 -51 62848136;24604735583091 -50 62848135;-144904032375 -51 62848133;936340010\
    7435 -50 62848132;-15196342035641 -50 62848111;-577340065233 -47 62848109;-6563679299659 -51 6\
    2848107;641604512945 -48 62848105;-462450339311 -51 62848104;-23679806182689 -51 62848103;-129\
    00346457465 -51 62848100;12720098351485 -51 62848099;2158470222943 -50 62848079;1390746410265\
    3 -49 62848077;11944866825799 -50 62848075;-15088620934143 -50 62848073;-12142096303581 -50 62\
    848072;-287457894121 -47 62848071;-1383754077731 -50 62848068;1302332887961 -50 62848067;14200\
    45055459 -48 62848066;1259708933375 -50 62848047;5200610838517 -51 62848045;-14145194234637 -5\
    1 62848043;-3902840942349 -48 62848041;-397013845699 -48 62848040;19033625759299 -51 62848039;\
    -12000529464499 -51 62848036;-5103426035067 -50 62848035;832028629117 -49 62848034;53601636440\
    7 -46 62848015;7812754792629 -51 62848013;2276686847219 -51 62848011;-13635265234309 -51 62848\
    009;4213733335001 -49 62848008;-8547027912533 -51 62848007;2024631537903 -51 62848004;-3035183\
    55933 -51 62848003;5994313389321 -51 62848002;-1963895751491 -50 62848001;-12419884747747 -50 \
    62847471;-38887331438209 -51 62847407;14234599016393 -51 62847406;2848294465783 -47 62847405;-\
    16422515418353 -50 62847343;3556893187047 -50 62847341;-6335409297387 -50 62847339;-2526911869\
    3967 -48 62847279;-84933411232621 -51 62847278;-26230389543569 -49 62847277;-238270338876291 -\
    51 62847275;22134484899547 -51 62847274;-13073033719945 -51 62847273;-29007628003737 -51 62847\
    247;-114529904614215 -51 62847245;-71440879879725 -51 62847243;-195534516451923 -51 62847241;-\
    4447382566091 -48 62847240;-1870886589019 -48 62847215;22931911010173 -51 62847213;53365847891\
    483 -51 62847211;104416090170235 -51 62847209;2936755234737 -48 62847208;371788540957 -50 6284\
    7207;-46909221063975 -50 62847119;432442238413 -51 62847118;-85191689250837 -51 62847117;-1849\
    7034939453 -51 62847115;1585949345429 -46 62847114;3848391241837 -50 62847113;-10274337783913\
    5 -51 62847112;25181924054453 -51 62847111;23232327576711 -51 62847109;6936689333935 -51 62847\
    108;-41909804552455 -50 62847087;-31638204165293 -51 62847085;-68557502311697 -51 62847083;-30\
    811107324405 -51 62847081;1529365374311 -48 62847080;-30594991782347 -51 62847079;674316633288\
    7 -50 62847076;14624533481241 -51 62847075;-27898299558147 -51 62847055;6890297124559 -47 6284\
    7053;29132705160777 -49 62847051;-80304026608495 -51 62847049;-833202864639 -48 62847048;-9900\
    705741367 -51 62847047;-34458952893213 -51 62847044;-6318046129825 -50 62847043;692190377873 -\
    48 62847042;-18668567384927 -51 62847023;5200610838517 -51 62847021;-14145194234637 -51 628470\
    19;6095665865387 -49 62847017;-5472416501081 -50 62847016;16836595393745 -50 62847015;50098327\
    409827 -51 62847012;5213427784297 -51 62847011;165129069655 -51 62847010;3132060332441 -48 628\
    46447;-120378162681335 -51 62846383;52815312360225 -50 62846382;391051735031461 -52 62846381;4\
    2154147591617 -51 62846319;-75079235626885 -51 62846317;23358071074115 -51 62846315;3203249622\
    2495 -51 62846095;-42527483229927 -51 62846094;-9077769854245 -49 62846093;57506652528511 -51 \
    62846091;71938236562341 -50 62846090;177324260178435 -51 62846089;-10866736341925 -51 62846085;\
    9008700996303 -50 62846084;-12337776769869 -50 62846063;-29805022695781 -51 62846061;-1825940\
    5331003 -51 62846059;110702144661911 -51 62846057;13377473620555 -50 62846056;-60262907807873 \
    -51 62846052;-5676925053599 -51 62846051;2480429724645 -50 62846031;15357348755779 -49 6284602\
    9;62668223947427 -51 62846027;68026852826759 -50 62846025;16424387691349 -50 62846024;41606109\
    51197 -48 62846023;-5836012829307 -51 62846020;-109417788127 -51 62846019;-5686771604409 -51 6\
    2846018;800200795983 -49 62845967;1227382390615 -49 62845965;-2105723164675 -50 62845963;-1363\
    5265234309 -51 62845956;4213733335001 -49 62845955;-8547027912533 -51 62845954;4328228171769 -\
    51 62845423;-79264266142471 -51 62845359;52815312360225 -50 62845358;391051735031461 -52 62845\
    357;33953770907571 -51 62845295;-75079235626885 -51 62845293;23358071074115 -51 62845291;-7626\
    0502564111 -50 62845071;15927550066725 -50 62845070;-121649436893445 -51 62845069;-21552356280\
    045 -49 62845067;137702379884377 -51 62845066;128482329771069 -51 62845065;22134484899547 -51 \
    62845061"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2560).take 145) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows).drop 0).take 145 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 145 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512
    (certificateNumeral% "663097648546382189540509664195761120133941534396463623253951969190879\
    329350044500710741")
    (EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.take 367)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2560).take 145) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-13073033719945 -51 62845060;-18915334106\
    527 -49 62845039;-66796439290249 -50 62845037;-40213252363911 -50 62845035;-25359706934309 -5\
    0 62845033;2461511824003 -49 62845032;-195534516451923 -51 62845028;-4447382566091 -48 6284502\
    7;-2369539763261 -48 62845007;166382839300865 -51 62845005;82418550710515 -50 62845003;2419027\
    057809 -45 62845001;29114648629713 -50 62845000;36919808933357 -51 62844999;104416090170235 -5\
    1 62844996;2936755234737 -48 62844995;371788540957 -50 62844994;3890943507815 -50 62782959;154\
    46163770725 -51 62782767;-47587940514231 -51 62782766;-33047478071323 -51 62782765;32044688064\
    185 -51 62782762;-1531583364933 -51 62782761;4384311066257 -51 62782735;-304221414529 -48 6278\
    2733;4742327071467 -50 62782731;1291255509149 -51 62782729;-12618011503385 -51 62782728;116825\
    56472459 -51 62782671;-9075272593375 -50 62782665;-2622137193377 -49 62782664;-16713370184633 \
    -51 62782607;29691148555617 -51 62782602;30731363403077 -51 62782601;15927092528485 -50 627826\
    00;487926037251 -47 62782598;8221707230717 -51 62782597;1239497201705 -47 62782596;70569103743\
    33 -49 62782543;-1928798696343 -48 62782541;8039154954939 -51 62782539;24306271442751 -50 6278\
    2537;7049187451061 -51 62782536;5596298707009 -51 62782534;-4542074825787 -49 62782532;-120129\
    1606265 -49 62782531;14006540408047 -51 62782530;-20319235165705 -51 62782479;14900921337549 -\
    50 62782477;-9941595870057 -51 62782475;6011351680407 -51 62782473;-13189508719813 -51 6278247\
    2;6093799528455 -51 62782470;6159250404153 -51 62782468;25897095063753 -51 62782467;-119795290\
    15341 -51 62782466;15809209830293 -51 62782465;-3337335914273 -50 62780911;41670282373923 -51 \
    62780847;6894466187427 -49 62780846;-1192876632595 -49 62780845;20001124277725 -50 62780783;-1\
    9942801818531 -50 62780781;6459299743931 -51 62780779;-1199228930825 -47 62780719;-15620706700\
    2933 -51 62780718;-119153768289103 -51 62780717;-23474286928899 -51 62780715;32044688064185 -5\
    1 62780714;-1531583364933 -51 62780713;3425857725085 -50 62780687;-14175708553181 -49 62780685;\
    -2506994521627 -48 62780683;1291255509149 -51 62780681;-12618011503385 -51 62780680;276635345\
    83807 -51 62780623;-1137933748359 -45 62780621;16875733020335 -51 62780619;-9075272593375 -50 \
    62780617;-2622137193377 -49 62780616;-17769653503381 -50 62780559;31434701230881 -50 62780558;\
    -11135986123503 -49 62780557;103917522135309 -51 62780555;1365359733179 -48 62780554;459941696\
    53367 -51 62780553;-30117712548787 -51 62780552;4033804737077 -49 62780550;345509731739 -50 62\
    780549;-3471767762667 -50 62780548;-3671898531551 -51 62780527;-18139958539037 -50 62780525;19\
    3737929899 -46 62780523;-2486844594629 -49 62780521;-37995718313067 -51 62780520;667908094155\
    9 -51 62780518;22838536239683 -51 62780516;4438642147105 -51 62780515;-29281649847043 -50 6278\
    0495;12715316885255 -51 62780493;38894475536127 -51 62780491;79742495681133 -51 62780489;10312\
    445463891 -51 62780488;13338052560027 -51 62780486;8026082757505 -49 62780484;69493390979 -47 \
    62780483;1343426066331 -49 62780482;-13527794232043 -51 62780431;47569361301463 -51 62780429;-\
    9191868872621 -49 62780427;6011351680407 -51 62780425;-13189508719813 -51 62780424;60937995284\
    55 -51 62780422;42048403678329 -51 62780420;-18971617682383 -51 62780419;416838143113 -48 6278\
    0418;-21938466661289 -51 62779887;-52437186660815 -50 62779695;-49613171212283 -50 62779694;-2\
    07670599342845 -51 62779693;6894466187427 -49 62779690;-1192876632595 -49 62779689;23820603086\
    673 -51 62779663;-54257992679227 -50 62779661;-6066908441851 -49 62779659;-19942801818531 -50 \
    62779657;6459299743931 -51 62779656;3995244527837 -49 62779599;-1137933748359 -45 62779593;168\
    75733020335 -51 62779592;-32305634584449 -51 62779535;-12118456927303 -48 62779530;-9554251521\
    9667 -51 62779529;18481370714469 -50 62779528;2082100588073 -49 62779526;-35019457692683 -50 6\
    2779525;-56412805605937 -51 62779524;-24888624249369 -51 62779471;-61944708672813 -50 62779469;\
    -57414211888305 -51 62779467;6443184556483 -47 62779465;70580323423173 -51 62779464;144208347\
    94577 -51 62779462;-53293059701565 -51 62779460;-4183461813569 -49 62779459;-5830313454537 -5\
    1 62779458;1148412913524717188277 -77 62717423;1778150277587595017 -73 62717231;-5824354650179\
    203875457 -76 62717230;-8338957764315598536363 -76 62717229;3796649009881644765857 -77 6271722\
    6;-442516510167819804897 -77 62717225;-1854923361195670638689 -76 62717199;-139768021072134898\
    39397 -77 62717197;-2230999426256313240395 -76 62717195;-2276121710992543541653 -77 62717193;-\
    1020202811526414208625 -77 62717192;1958283799614775076505 -77 62717071;797870443530277112483\
    7 -77 62717066;2890824872624716391177 -75 62717065;9366768714274911531465 -77 62717064;8221707\
    230717 -51 62717061;1239497201705 -47 62717060;866880324839425006331 -76 62717007;118092667296\
    2674747515 -76 62717005;310119617698718789013 -77 62717003;568119330829068001657 -76 62717001;\
    -157178879929760435445 -75 62717000;-4542074825787 -49 62716996;-1201291606265 -49 62716995;14\
    006540408047 -51 62716994;-1027849113041028598375 -77 62716943;-3362611522846237176141 -77 627\
    16941;-2157455817592292014191 -76 62716939;2758038616573487778437 -77 62716937;133982733668544\
    3037673 -77 62716936;6159250404153 -51 62716932;25897095063753 -51 62716931;-11979529015341 -5\
    1 62716930;15809209830293 -51 62716929;-1004094489872139202831 -76 62715375;-16452302414472700\
    28327 -76 62715311;-74857187454763784175 -72 62715310;-449478349532311377625 -75 62715309;-221\
    3474150090027824183 -76 62715247;-4085839014694046771529 -75 62715245;451978335579180412191 -7\
    5 62715243;4388274391933076956291 -75 62715183;-6138959253134410872027 -74 62715182;-253413535\
    42079295527375 -76 62715181;3991013621724364976813 -76 62715179;3796649009881644765857 -77 627\
    15178;-442516510167819804897 -77 62715177;2521278268841181945159 -75 62715151;-158519339896835\
    76406805 -77 62715149;422465016825780981179 -75 62715147;-2276121710992543541653 -77 62715145;\
    -1020202811526414208625 -77 62715144;3035935733101746399973 -75 62715023;504929015361942888587\
    3 -77 62715022;-726114848370561008835 -77 62715021;3826382503402417019253 -76 62715019;3549349\
    5461307633018565 -77 62715018;16750520906746944304989 -76 62715017;34212302905379958594349 -7\
    7 62715016;345509731739 -50 62715013;-3471767762667 -50 62715012;9356922992497249047535 -77 62\
    714991;-1540557078659897764797 -76 62714989;735722087785734625925 -77 62714987;371978154920389\
    8200417 -75 62714985;161949152724151855475 -75 62714984;22838536239683 -51 62714980;4438642147\
    105 -51 62714979;1664343979377918749845 -77 62714959;3116642236506260475803 -77 62714957;42547\
    72889511374539969 -77 62714955;17678390988351334181173 -77 62714953;460031176243642166333 -73 \
    62714952;8026082757505 -49 62714948;69493390979 -47 62714947;1343426066331 -49 62714946;-57208\
    3227059872418407 -77 62714895;-2170253531732041576781 -77 62714893;-3057582971156095596655 -7\
    6 62714891;2758038616573487778437 -77 62714889;1339827336685443037673 -77 62714888;42048403678\
    329 -51 62714884;-18971617682383 -51 62714883;416838143113 -48 62714882;-365870422742816878357\
    1 -77 62714351;3361989037392795548823 -76 62714159;-18416312828187704561899 -76 62714158;-5270\
    354280481917507273 -74 62714157;-74857187454763784175 -72 62714154;-449478349532311377625 -75 \
    62714153;507280934205163760343 -73 62714127;2020889374034375507893 -76 62714125;32528611929436\
    56658625 -76 62714123;-4085839014694046771529 -75 62714121;451978335579180412191 -75 62714120;\
    9280851928899573318907 -77 62713999;23098457302725571510737 -77 62713994;167649017386930377599\
    55 -77 62713993;16081951786791438929447 -76 62713992;-35019457692683 -50 62713989;-56412805605\
    937 -51 62713988;6844058715160417887559 -76 62713935;6098567903730459444265 -77 62713933;15232\
    8915715549501599 -74 62713931;20724963160055414968009 -77 62713929;12826459178449390817833 -7\
    7 62713928;-53293059701565 -51 62713924;-4183461813569 -49 62713923;-5830313454537 -51 6271392\
    2;116911251646301 -52 62651887;-26976466983733 -51 62651695;8879940276047 -50 62651694;4638295\
    8206145 -51 62651693;33460843807539 -51 62651690;24650586591225 -50 62651689;-5395220680355 -5\
    1 62651631;-37237064169849 -51 62651629;72102954004231 -52 62651627;49141169145739 -51 6265162\
    5;834183453157 -48 62651623;3304400864285 -50 62651599;1549185113707 -49 62651593;948512554104\
    5 -51 62651591;-9853784181697 -50 62651535;2455227452741 -50 62651530;3701398206423 -51 626515\
    29;-25394434153051 -51 62651527;-572514382059 -50 62651526;-3518874936841 -51 62651525;1576331\
    31871277 -52 62651524;1425549400785 -48 62651503;34947051083327 -51 62651497;5054529733953 -5\
    1 62651495;-11943927082423 -51 62651494;-14830751476659 -51 62651492;48749073519827 -52 626514\
    91;-3950984063869 -50 62651471;28247152820349 -51 62651465;383187447331 -47 62651463;542265545\
    4139 -51 62651462;19111077997771 -51 62651460;-4420139386783 -49 62651459;37505798767081 -51 6\
    2651458;-5587595154155 -49 62651407;-24575915066757 -51 62651405;-11589862111985 -51 62651403;\
    26763144573415 -51 62651401;-8119210758545 -51 62651399;7270487072489 -50 62651398;-1257412188\
    209 -51 62651396;3605702030529 -51 62651395;-3005511458631 -51 62651394;78596631768129 -52 626\
    51393;-253722707929 -49 62649839;-56054529329993 -50 62649775;76039691746667 -51 62649774;4476\
    8885137787 -50 62649773;-44162094471493 -51 62649711;-18289887662237 -50 62649709;-41204426225\
    7 -48 62649707;57303005897245 -50 62649647;-13403753590903 -51 62649646;-24152344432889 -50 62\
    649645;79692622326637 -51 62649643;33460843807539 -51 62649642;24650586591225 -50 62649641;-13\
    837998851959 -50 62649583;7783616722869 -51 62649581;46079906833251 -51 62649579;4914116914573\
    9 -51 62649577;834183453157 -48 62649575;10915856965033 -50 62649551;11703524728469 -51 626495\
    49;-1152452599917 -49 62649547;1549185113707 -49 62649545;9485125541045 -51 62649543;-24603489\
    938841 -49 62649487;-153713645786175 -51 62649486;-11502954342567 -50 62649485;-1383050683982\
    9 -49 62649483;78341419550679 -51 62649482;38724326159973 -51 62649481;7760149141271 -50 62649\
    479;14783654609229 -51 62649478;-2559181962635 -51 62649477;11783116096069 -51 62649476;121311\
    39223151 -51 62649455;-69535255527159 -51 62649453;-7863108544439 -51 62649451;9297660767405 -\
    48 62649449;11404155770527 -51 62649447;-8504856129469 -51 62649446;-27238678674401 -50 626494\
    44;-675156534707 -50 62649443;4801585984117 -49 62649423;-55408030420167 -51 62649421;28968428\
    32269 -48 62649419;-29580558072793 -51 62649417;-13643545706573 -51 62649415;10503285311567 -5\
    0 62649414;24747169608701 -51 62649412;6390901970425 -51 62649411;-221620967051 -51 62649410;-\
    10589407464691 -50 62649359;76947871127 -45 62649357;-5936412035951 -50 62649355;2676314457341\
    5 -51 62649353;-8119210758545 -51 62649351;7270487072489 -50 62649350;5194834860899 -51 626493\
    48;-22338078123371 -51 62649347;1281370044063 -48 62649346;26332382527897 -50 62648815;2740703\
    1879751 -51 62648623;-37013470400727 -51 62648622;449445744903215 -52 62648621;76039691746667 \
    -51 62648618;44768885137787 -50 62648617;-4089584858897 -49 62648559;13997128892685 -47 626485\
    57;149314908498175 -51 62648555;-18289887662237 -50 62648553;-412044262257 -48 62648551;190286\
    4025187 -48 62648527;11703524728469 -51 62648521;-1152452599917 -49 62648519;-12671851381027 -\
    50 62648463;56085899198001 -50 62648458;40146671975629 -50 62648457;12177013320023 -48 6264845\
    5;15928683373347 -51 62648454;12870870081171 -48 62648453;341757673989841 -52 62648452;5307498\
    603729 -49 62648431;2168087052089 -48 62648425;69461193509165 -51 62648423;1719535476477 -50 6\
    2648422;-4038197794331 -51 62648420;137695458458995 -52 62648419;-32267250158443 -51 62648399;\
    -8824739088907 -47 62648393;-30829241366445 -50 62648391;15583915168995 -51 62648390;-67969496\
    0203 -48 62648388;-14786953870719 -50 62648387;16329054792225 -50 62648386;19590962204023 -51 \
    62647791;5950260020503 -47 62647599;1119402553479 -47 62647598;7233945395733 -48 62647597;1251\
    2353623137 -51 62647594;-429097672843 -50 62647593;-3223939382231 -49 62647535;48544760591155 \
    -51 62647533;16582909512623 -51 62647531;-21108821182061 -51 62647529;-14367152467 -49 6264752\
    7;-5747620045875 -50 62647503;13876430806003 -51 62647497;4010109404617 -51 62647495;-18978347\
    470027 -50 62647439;-12942679724429 -51 62647434;-29175299726405 -50 62647433;-23552266054251 \
    -49 62647431;440609260189 -49 62647430;2210918957219 -50 62647429;44067331618665 -51 62647428;\
    -5647813532481 -51 62647407;19970318689627 -50 62647401;-6043863015533 -51 62647399;-705231965\
    145 -48 62647398;-6912055965763 -51 62647396;2630763254395 -48 62647395;780435780501 -47 62647\
    311;4899737191557 -48 62647309;6089316784683 -50 62647307;-13977767995665 -51 62647305;-930857\
    6449335 -51 62647303;-7993663944919 -51 62647302;-24153711866631 -51 62647300;-8830419579313 -\
    51 62647299;39652217990751 -52 62647297;-1170041343382948377013 -77 62645743;-1888435056017531\
    94877 -77 62645679;478821932111925974583 -76 62645678;1372778944027869894399 -76 62645677;1659\
    186604019284809565 -76 62645615;-6487909872599048665203 -77 62645613;-3915219686394019717961 -\
    77 62645611;4397795991636530604421 -77 62645551;681693472993267718457 -74 62645550;10894911150\
    15798984555 -73 62645549;9611139941814775851823 -77 62645547;12512353623137 -51 62645546;-4290\
    97672843 -50 62645545;-8042248719031754489287 -77 62645487;-311403975997440592943 -76 62645485;\
    -206449470639981686959 -77 62645483;-21108821182061 -51 62645481;-14367152467 -49 62645479;-2\
    676657935962662154893 -77 62645455;1122223949953698442091 -77 62645453;990531960981025980393 -\
    77 62645451;13876430806003 -51 62645449;4010109404617 -51 62645447;-5156152066077407937881 -7\
    6 62645391;-669109594800194929929 -72 62645390;-22236267086931386320541 -77 62645389;-43887544\
    89021278436597 -76 62645387;7714607319455331751235 -76 62645386;20799396207504996888321 -77 62\
    645385;83806222255987175837 -77 62645383;479014185639867081315 -76 62645382;-63038945417462215\
    0149 -76 62645381;819765343767720388643 -76 62645380;-3124441324942697908109 -76 62645359;7199\
    337352459483202631 -77 62645357;758552390531677010535 -74 62645355;18163272798542184612309 -7\
    7 62645353;7617594816464270324329 -77 62645351;339677264381104539597 -77 62645350;-44584379866\
    2911201263 -73 62645348;-120621426605180338125 -75 62645347;-1906123262559286128057 -77 626452\
    63;5535348614708229067941 -76 62645261;539281500357690490533 -75 62645259;-13977767995665 -51 \
    62645257;-9308576449335 -51 62645255;-7993663944919 -51 62645254;139621515810238554099 -75 626\
    45252;1791117882725768200073 -76 62645251;2341111661540470934894974170907 -104 62644719;-39917\
    0726336295902313943795653 -103 62644527;1370601707958823562987559200349 -102 62644526;49256340\
    59761613271146327564075 -103 62644525;478821932111925974583 -76 62644522;137277894402786989439\
    9 -76 62644521;-319763162232068076910027988441 -101 62644463;2313988311578704200056448888179 -\
    102 62644461;4536634650824331730260555691947 -104 62644459;-6487909872599048665203 -77 6264445\
    7;-3915219686394019717961 -77 62644455;-1905225431998063882893 -77 62644431;112222394995369844\
    2091 -77 62644425;990531960981025980393 -77 62644423;20339442169522449076856433639 -99 6264436\
    7;-1454505616455073753089534994065 -103 62644362;-2670787997220784020717385677 -98 62644361;-2\
    745386530109943217453576385081 -103 62644359;419876611801538650723 -76 62644358;15219445041801\
    626185501285985 -103 62644357;2034222111531014155338115595871 -104 62644356;-66609664051566749\
    1455734770337 -103 62644335;76029358666315012833682022939 -98 62644329;-8685853924362906774473\
    4540077 -103 62644327;718295792680052901837 -77 62644326;482651753656383503350120136447 -103 6\
    2644324;79619184604220453198419224397 -100 62644323;21134191782529 -50 62643695;-1726926223227\
    3 -50 62643343;-1629057912107 -46 62643338;1208549433511 -45 62643337;26797815216611 -51 62643\
    333;65634588606105 -51 62643332;14550143134485 -50 62643279;-1241450467543 -49 62643273"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 367).take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "40210847307537 -52 62643271;1348489859144\
    3 -51 62643268;18133772099673 -51 62643266;-6918810231229 -50 62643215;7591563395857 -50 62643\
    213;-2525942944597 -49 62643211;2222455017677 -48 62643204;-1561068325243 -51 62643202;4052024\
    1133685 -52 62643201;2355945812848104372849 -77 62586351;-2836310991261274032611 -75 62586159;\
    1416836867136390837377 -76 62586158;10280060075829743540837 -77 62586157;435783921172187887557\
    1 -77 62586154;129095397935899656171 -77 62586153;715046290471640450629 -75 62586095;-10506146\
    35654693064607 -76 62586093;1087849088792127507613 -77 62586091;190874484424235092943 -76 6258\
    6089;117969810034829180099 -75 62586087;995139083872624887477 -77 62585999;-166290070833089108\
    0397 -77 62585994;-2735682002774743210837 -77 62585993;267544901463370040875 -74 62585991;-351\
    8874936841 -51 62585989;157633131871277 -52 62585988;1683231462939031435213 -77 62585967;-1710\
    727652395748644215 -76 62585961;2333907142328974535525 -77 62585959;-14830751476659 -51 625859\
    56;48749073519827 -52 62585955;-674666191597998480667 -76 62585935;-380391421256859417295 -75 \
    62585929;2347460855024208162689 -77 62585927;19111077997771 -51 62585924;-4420139386783 -49 62\
    585923;37505798767081 -51 62585922;-930842970539912723555 -76 62585871;148738640631159632749 -\
    75 62585869;-466062654846405106059 -76 62585867;-365243614440413077407 -76 62585865;3516271806\
    47208121629 -75 62585863;-1257412188209 -51 62585860;3605702030529 -51 62585859;-300551145863\
    1 -51 62585858;78596631768129 -52 62585857;3312769096342860105109 -77 62584303;-40746844094719\
    12147005 -75 62584239;8013520127516075793457 -77 62584238;12196057613918586802907 -77 62584237;\
    -902457842030475592497 -76 62584175;-3835962138641297861687 -77 62584173;-3467732698717760432\
    443 -77 62584171;-6396362309346660016679 -77 62584111;9246845369416608058627 -77 62584110;4367\
    387516461875933031 -75 62584109;-3018179688761064624399 -77 62584107;4357839211721878875571 -7\
    7 62584106;129095397935899656171 -77 62584105;1559604409781443062121 -77 62584047;770761884908\
    84378801 -77 62584045;168160891107616458293 -73 62584043;190874484424235092943 -76 62584041;11\
    7969810034829180099 -75 62584039;14284776057623745230593 -77 62583951;-4015037289875061107221 \
    -77 62583950;-4454797157000475085277 -76 62583949;-4691068536316920933223 -76 62583947;-232561\
    1775092547129791 -77 62583946;36585487382557009613 -74 62583945;20442723388492045669379 -77 62\
    583943;-2559181962635 -51 62583941;11783116096069 -51 62583940;3921649340939908176347 -77 6258\
    3919;-1937075535895055629085 -75 62583917;272006480728344924519 -73 62583915;-5115622268777792\
    88909 -77 62583913;3912065215279985249175 -77 62583911;-27238678674401 -50 62583908;-675156534\
    707 -50 62583907;342753201711884649827 -74 62583887;-1108624298582719675197 -77 62583885;80861\
    1905334133650265 -75 62583883;-1162850998804787287117 -75 62583881;609473749962571670275 -75 6\
    2583879;24747169608701 -51 62583876;6390901970425 -51 62583875;-221620967051 -51 62583874;-891\
    531749353951984739 -76 62583823;643676223600618156909 -75 62583821;-475557282689026808203 -76 \
    62583819;-365243614440413077407 -76 62583817;351627180647208121629 -75 62583815;5194834860899 \
    -51 62583812;-22338078123371 -51 62583811;1281370044063 -48 62583810;6020595769301554865153 -7\
    7 62583086;4579785904050973638637 -74 62583082;12196057613918586802907 -77 62583081;1405771351\
    1096697812441 -77 62582922;-1283810990811590458253 -75 62582921;16424568546352156527581 -77 62\
    582919;17860078281546779711155 -77 62582917;7999751933652528092869 -77 62582916;18071838602606\
    12256007 -76 62582895;-6571454926553498435633 -76 62582889;13782019016282978489207 -76 6258288\
    7;-15379252268451051021 -77 62582884;3275596887747082773193 -75 62582883;-61148320906874964298\
    77 -77 62582857;-1406040830520876357137 -77 62582852;-938969942900462603609 -76 62582851;16329\
    054792225 -50 62582850;2850261678302591599981 -77 62582255;-2864426294397896841999 -77 6258206\
    3;31521029297812243687 -71 62582062;6944472639543502329363 -77 62582061;-308803963989602243291\
    7 -77 62582058;264029039077772409323 -75 62582057;141821534206737982509 -74 62581999;395667506\
    5886575016971 -77 62581997;2349483953065375499855 -77 62581995;-680202239986882117791 -76 6258\
    1993;-853145604293133793341 -76 62581991;3145893531377641955019 -77 62581903;-1075075193180639\
    002925 -75 62581898;-10826371573709100466887 -77 62581897;2637001430157516775999 -76 62581895;\
    2210918957219 -50 62581893;44067331618665 -51 62581892;808683906369099754321 -77 62581871;8940\
    4364482429723101 -73 62581865;-217039558185839072545 -73 62581863;-6912055965763 -51 62581860;\
    2630763254395 -48 62581859;309445761310325344113 -74 62581775;-1406438210306259049895 -77 6258\
    1773;49894770340859324517 -76 62581771;-409017531690852411539 -75 62581769;-826026867468190236\
    701 -77 62581767;-24153711866631 -51 62581764;-8830419579313 -51 62581763;39652217990751 -52 6\
    2581761;-553446950996720759846428347819 -103 62580207;-1287106358924045114092054209059 -103 62\
    580143;-898205789648082623039934081281 -103 62580142;163234449650900622307780325971 -103 62580\
    141;491674132268391005449787075213 -101 62580079;69466471491067949872057553745 -99 62580077;14\
    2901308405362631950382423315 -102 62580075;99775590958765003896164980119 -101 62580015;7589302\
    28102169766615745671413 -102 62580014;130260854882780274358721565521 -100 62580013;14018810325\
    49141196674888499 -97 62580011;-3088039639896022432917 -77 62580010;264029039077772409323 -75 \
    62580009;-168415041387405295979528797783 -102 62579951;-1115764332502533310657714593603 -103 6\
    2579949;-250031775172593066644893237149 -103 62579947;-680202239986882117791 -76 62579945;-853\
    145604293133793341 -76 62579943;823542850186724740929505734989 -101 62579855;-6770476289922192\
    96452942940679 -101 62579854;-142249648239414522663879593359 -100 62579853;-550148631455853205\
    238320882775 -102 62579851;-102566001422432575038060215379 -100 62579850;-10211917064038535685\
    3445788455 -99 62579849;2455507277001923673211228177037 -103 62579847;-630389454174622150149 -\
    76 62579845;819765343767720388643 -76 62579844;1306288898758512918577130482609 -103 62579823;1\
    557174847310292308810172378249 -103 62579821;-528184449635440250889123682115 -101 62579819;-79\
    709347361002151147985768847 -102 62579817;1847509957380153345697654112391 -103 62579815;-44584\
    3798662911201263 -73 62579812;-120621426605180338125 -75 62579811;-268543710546690748977 -77 6\
    2579727;7033732644518673796003 -77 62579725;719810639100031575471 -76 62579723;-40901753169085\
    2411539 -75 62579721;-826026867468190236701 -77 62579719;139621515810238554099 -75 62579716;17\
    91117882725768200073 -76 62579715;959590535091222979071745387433 -101 62578990;184713880624860\
    1182388627826777 -102 62578986;163234449650900622307780325971 -103 62578985;-69981276024062164\
    8475119948913 -102 62578826;-148215132022685500032549719151 -100 62578825;-7924821236581673812\
    91329862701 -102 62578823;3928742341509491754738433111347 -104 62578821;2605827345152464683139\
    645289131 -104 62578820;61240145308381996563491249169 -99 62578799;126387618304024111432651752\
    8895 -103 62578793;1432438237926874626472112069369 -102 62578791;10162622850343037620208915551\
    05 -103 62578788;2459069057485977998083788099733 -104 62578787;1069833209491470350227 -76 6257\
    8159;-11791121487823199127695 -77 62577967;1540109569044443686465 -76 62577966;763848973152105\
    1042543 -77 62577965;2785858192651263806803 -77 62577962;2521184956128219956329 -77 62577961;7\
    77555325266474433007 -74 62577903;-792291555414913843423 -77 62577901;2828145874770266122401 -\
    77 62577899;-1411915455859548046067 -76 62577897;212845379758649146275 -75 62577895;3803082277\
    549290088461 -76 62577807;-12773308654059033793947 -77 62577802;-890964177404738215537 -77 625\
    77801;-6057912482995156403621 -77 62577799;26797815216611 -51 62577797;65634588606105 -51 6257\
    7796;2725192365198556137003 -77 62577743;-2639931026992843255525 -77 62577737;-185438760750744\
    8288965 -77 62577735;13484898591443 -51 62577732;18133772099673 -51 62577730;-6912073008075360\
    1865 -76 62577679;3593753075973115276075 -77 62577677;-216045517492885323559 -75 62577675;-180\
    065453233197715135 -75 62577673;-1201998254786884278971 -77 62577671;2222455017677 -48 6257766\
    8;-1561068325243 -51 62577666;40520241133685 -52 62577665;-6739820538549 -51 60816879;-2665033\
    105397 -48 60816815;5455556389569 -49 60816527;-32038668462431 -51 60816526;6098877451199 -50 \
    60816525;-9474660347035 -50 60816522;-3503573719737 -49 60816521;4335144290791 -51 60816517;-2\
    528280821235 -49 60816516;-46290026999283 -51 60816463;30674243594903 -51 60816461;11971695860\
    061 -51 60816457;3085133240647 -51 60816456;2144844742541 -50 60816455;6406997548101 -51 60816\
    452;2333036614237 -49 60816451;752709341425 -49 60816450;5653094109703 -50 60816431;7413581276\
    915 -51 60816425;-3905713921375 -50 60816423;-742695595751 -48 60816420;-13108044871445 -51 60\
    816418;3217728208133 -51 60816399;7240871584225 -51 60816397;-502426729055 -51 60816388;105574\
    1247767 -50 60816386;-42702844923 -49 60816385;622519696611 -48 60815855;6296804467075 -50 608\
    15791;-24790721042341 -51 60815503;2754888224671 -50 60815502;17001414379407 -51 60815501;-235\
    32985390919 -51 60815498;12555685379967 -51 60815497;935619483851 -47 60815493;6063276092691 -\
    49 60815492;-33824061978057 -51 60815439;15092911455575 -51 60815437;15694991358303 -50 608154\
    33;2198489717877 -49 60815432;15641409091543 -51 60815431;13396846223139 -51 60815428;88008777\
    65255 -50 60815427;422868066951 -49 60815426;728138685055 -51 60815407;-3373280471683 -51 6081\
    5401;-6264907544049 -50 60815399;-11298738024175 -51 60815396;-906149441683 -49 60815394;-1872\
    85226707 -48 60751343;-46040628383123 -51 60751279;10860705122435 -51 60751151;-1591743880151\
    1 -51 60751150;10956946173331 -51 60751149;-15334511441163 -51 60751146;6655725844263 -51 6075\
    1145;10963023290847 -51 60751087;12551463408851 -51 60751085;-37209507394789 -51 60751081;-520\
    5281134415 -51 60751080;-2165672573877 -49 60751079;18027565217785 -50 60750991;-439503191349\
    9 -48 60750990;5625580915261 -49 60750989;-2898841537949 -48 60750986;-30389897619893 -51 6075\
    0985;-16397436211529 -49 60750983;4335144290791 -51 60750981;-2528280821235 -49 60750980;-5358\
    3188270367 -51 60750927;15648662344457 -51 60750925;-6100131407571 -51 60750921;-1731197930375\
    7 -50 60750920;-345952732135 -50 60750919;6406997548101 -51 60750916;2333036614237 -49 6075091\
    5;752709341425 -49 60750914;5653094109703 -50 60750895;7413581276915 -51 60750889;-39057139213\
    75 -50 60750887;-742695595751 -48 60750884;-13108044871445 -51 60750882;7273700148649 -51 6075\
    0863;3778660741585 -50 60750861;-2788793682939 -51 60750857;-575804023287 -50 60750855;-502426\
    729055 -51 60750852;1055741247767 -50 60750850;-42702844923 -49 60750849;4345229895449 -50 607\
    50319;15912974961485 -51 60750255;14348445816849 -50 60750127;536772480909 -49 60750126;121190\
    01955001 -51 60750125;12810119771543 -50 60750122;-6876242805547 -51 60750121;-8226632364575 -\
    50 60750063;11600469277845 -51 60750061;23766385065521 -51 60750057;-8476875847651 -50 6075005\
    6;7046441714097 -50 60750055;6987300870481 -51 60749967;4010452503069 -50 60749966;45123269045\
    985 -51 60749965;2857425176113 -49 60749962;-2201337849181 -48 60749961;-33660508905205 -51 60\
    749959;935619483851 -47 60749957;6063276092691 -49 60749956;-10811451667499 -51 60749903;18641\
    21967077 -47 60749901;5081833160101 -49 60749897;-7166715494807 -50 60749896;8908020933147 -5\
    1 60749895;13396846223139 -51 60749892;8800877765255 -50 60749891;422868066951 -49 60749890;72\
    8138685055 -51 60749871;-3373280471683 -51 60749865;-6264907544049 -50 60749863;-1129873802417\
    5 -51 60749860;-906149441683 -49 60749858;5241538724893 -51 60749295;-24720363539947 -51 60749\
    231;25093609999729 -51 60748943;-594969551471 -46 60748942;21261514931977 -51 60748941;-212070\
    5804761 -50 60748938;-16375602740945 -51 60748937;-15334511441163 -51 60748933;6655725844263 -\
    51 60748932;3669862019763 -51 60748879;-2474117841595 -51 60748877;-20915393028437 -49 6074887\
    3;-37709091848161 -51 60748872;-622699368669 -48 60748871;-37209507394789 -51 60748868;-520528\
    1134415 -51 60748867;-2165672573877 -49 60748866;1013992985129 -49 60748815;316449898945 -51 6\
    0748813;-2788793682939 -51 60748804;-575804023287 -50 60748802;1855151109005 -50 60748271;3319\
    366027335 -51 60748207;7559364193315 -48 60747919;291138655027 -47 60747918;40240856621579 -5\
    1 60747917;34962686095371 -51 60747914;-30166388173415 -51 60747913;12810119771543 -50 6074790\
    9;-6876242805547 -51 60747908;204979549419 -46 60747855;13166754647751 -50 60747853;-447231589\
    81407 -51 60747849;-11563694930561 -50 60747848;-1683347039599 -49 60747847;23766385065521 -5\
    1 60747844;-8476875847651 -50 60747843;7046441714097 -50 60747842;13091196034371 -51 60554735;\
    -7399820483865 -51 60554671;22667986719987 -50 60554543;28697491750729 -51 60554542;-266807890\
    9173 -48 60554541;21687623748257 -51 60554538;-2452583393347 -49 60554537;1846749518163 -51 60\
    554479;-12866870736839 -51 60554477;12367679500383 -51 60554473;4939276107801 -51 60554471;-77\
    57852254311 -51 60554447;683159142011 -49 60554441;-4352659403321 -51 60554439;125212004497 -4\
    6 60554383;5531739672759 -51 60554382;10690040429369 -51 60554381;-12984277772471 -51 60554378;\
    -9156671356155 -50 60554377;-40614698130465 -51 60554375;4226558344243 -50 60554374;-46740983\
    20525 -49 60554373;10185311522215 -50 60554372;-14200342295165 -51 60554351;-13657719809249 -5\
    1 60554349;2490788825911 -48 60554345;6277943713973 -50 60554343;2457181528317 -50 60554342;-9\
    298380285917 -50 60554340;9986307401281 -51 60554339;-10104010626491 -51 60554319;566831980381\
    9 -51 60554317;1033725698451 -48 60554313;4735316049631 -50 60554311;3086510357497 -51 6055431\
    0;-7290350910477 -50 60554308;1148088691953 -50 60554307;3695010177695 -50 60554306;1112759764\
    8897 -51 60554287;-5656068861385 -49 60554281;6448127669263 -51 60554279;-2072369140197 -48 60\
    554276;1194425359647 -49 60554275;-8406204689759 -50 60554274;-583008292249 -49 60554255;-4338\
    377077507 -50 60554253;3592426898189 -50 60554249;-2394175881801 -50 60554247;131071650005 -4\
    9 60554246;-6837092478973 -51 60554244;-448285328411 -47 60554243;4471717420455 -51 60554242;9\
    959139298755 -50 60554241;12310725137671 -51 60553711;18915125374075 -51 60553647;-29211635374\
    713 -50 60553519;29258099099283 -51 60553518;-6627729509551 -49 60553517;8512725869315 -49 605\
    53514;2620661995235 -50 60553513;-30591541019073 -51 60553455;35711340689105 -51 60553453;2800\
    103515771 -50 60553449;-3484261975 -44 60553447;7873983638497 -51 60553423;-32467517847659 -5\
    1 60553417;3283337955609 -51 60553415;-19584803735101 -49 60553359;12323210950613 -50 60553358;\
    8920317854627 -49 60553357;-7769876123977 -51 60553354;-60910414740503 -51 60553353;-30183164\
    971945 -51 60553351;27923753982739 -50 60553350;-24722887245707 -51 60553349;587521640663 -51 \
    60553348;-41768092961179 -51 60553327;-2894591480799 -49 60553325;49714178795 -46 60553321;-22\
    58657485717 -50 60553319;156456363783 -48 60553318;12210652129785 -51 60553316;318059339339 -4\
    8 60553315;-7778862449175 -50 60553295;6821531983435 -49 60553293;2041106709809 -51 60553289;-\
    7043034366865 -49 60553287;509009216253 -48 60553286;202936944177 -50 60553284;-695543487655 -\
    46 60553283;1888184468437 -48 60553282;2228561169619 -49 60553263;287546269535 -51 60553257;-1\
    3850684114887 -51 60553255;26075050068255 -51 60553252;-13996803869521 -51 60553251;6422231365\
    351 -51 60553250;-341380270239 -51 60552687;233542360619 -46 60552623;53361607046017 -51 60552\
    495;3413908755107 -51 60552494;-3160378591771 -48 60552493;21687623748257 -51 60552490;-245258\
    3393347 -49 60552489;727473831947 -46 60552431;-25734707659499 -51 60552429;12367679500383 -5\
    1 60552425;4939276107801 -51 60552423;-7757852254311 -51 60552399;683159142011 -49 60552393;-4\
    352659403321 -51 60552391;1655218798185 -49 60552335;-8197587773921 -51 60552334;-778208552756\
    7 -49 60552333;-6194215544659 -50 60552330;-18992423494179 -51 60552329;-17408999667725 -50 60\
    552327;4226558344243 -50 60552326;-10006821243697 -49 60552325;9501303127935 -51 60552324;5584\
    426898567 -51 60552303;-1313411952729 -49 60552301;-74777999932335 -51 60552297;-3339942199944\
    3 -51 60552295;2457181528317 -50 60552294"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 879).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.rows).drop 367).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 367
    512 EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 879).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7711850646085 -51 60552292;-867645620668\
    1 -51 60552291;2819928740329 -51 60552271;-18920426827153 -51 60552269;48415623160067 -51 6055\
    2265;15528868990117 -51 60552263;3086510357497 -51 60552262;-23757437629157 -51 60552260;-2499\
    9961611 -46 60552259;402923272145 -51 60552258;2581746940281 -50 60552207;-668173169185 -50 60\
    552205;3592426898189 -50 60552201;-2394175881801 -50 60552199;131071650005 -49 60552198;-39436\
    459493523 -51 60552196;-17263649872259 -51 60552195;-2220294374243 -50 60552194;-1969085339297\
    3 -51 60551663;23000732694569 -51 60551599;-24070942206439 -50 60551471;2846211782363 -46 6055\
    1470;-3843727830729 -50 60551469;8512725869315 -49 60551466;2620661995235 -50 60551465;-266740\
    65998183 -51 60551407;10108682193325 -48 60551405;2800103515771 -50 60551401;-3484261975 -44 6\
    0551399;7873983638497 -51 60551375;-32467517847659 -51 60551369;3283337955609 -51 60551367;-59\
    194286627597 -50 60551311;-8793590464595 -51 60551310;13164005119861 -49 60551309;-23072430945\
    659 -49 60551306;-1299085126241 -47 60551305;1588623240847 -48 60551303;27923753982739 -50 605\
    51302;-2508180712091 -48 60551301;-3998794114571 -50 60551300;-49667124361889 -51 60551279;-13\
    801719213257 -51 60551277;-98852545816779 -50 60551273;-106143144191059 -51 60551271;156456363\
    783 -48 60551270;-4986128252725 -49 60551268;-6338094497845 -51 60551267;23873589155545 -50 60\
    551247;10159478620005 -49 60551245;51629053538969 -51 60551241;33192938092179 -51 60551239;509\
    009216253 -48 60551238;28385317191687 -51 60551236;84076245098281 -51 60551235;-4080852233732\
    1 -51 60551234;-2714146692227 -51 60550639;-30298492783 -47 60550575;-3108912806583 -48 605502\
    87;-2165506923291 -49 60550286;-6808248971969 -51 60550285;-6727698962759 -50 60550282;-785451\
    7264317 -50 60550281;7798953242281 -51 60550277;23785260648277 -51 60550276;-12923286110241 -5\
    1 60550255;1691472509833 -48 60550253;-12717809884551 -50 60550249;-2149360552659 -50 60550247;\
    129916585287 -49 60550244;3713941909549 -50 60550243;-4544365051391 -50 60550191;-95925741177\
    03 -51 60550185;592984807253 -48 60550183;8606855224529 -51 60550180;4503720861201 -50 6055017\
    9;496584968159 -51 60550159;19047800482529 -51 60550157;-3556599141747 -50 60550148;-237005892\
    3443 -50 60550147;622823809183 -50 60550145;-1573268055310813492917 -77 60549615;-760869067268\
    976645887 -75 60549551;-7099710879703063448379 -76 60549263;7599399399194313001641 -77 6054926\
    2;921424918477853538467 -77 60549261;-1346992338602019083023 -75 60549258;-2910416498060281571\
    823 -77 60549257;-1549175738897200690277 -75 60549253;1474422575072545435003 -76 60549252;-566\
    1040363430996858723 -76 60549231;8324452413860344705489 -77 60549229;1598321175335239363469 -7\
    7 60549225;1260347588893465885145 -74 60549223;-7064200807712656997435 -77 60549220;-487802113\
    6985777570521 -77 60549219;-1290262219731323551805 -76 60549167;3109734684369407438561 -76 605\
    49161;7557376752961117616983 -77 60549159;-1314041755407928374085 -75 60549156;-49317880850667\
    2186283 -75 60549155;11225489750165 -50 60546543;-14678755857681 -51 60546479;16545139816877 -\
    51 60546191;36576688094401 -50 60546190;-24797766483661 -51 60546189;-49435769662117 -51 60546\
    186;13380878055679 -50 60546185;1521226917243 -51 60546181;11332852001351 -51 60546180;1307675\
    4891219 -51 60546127;-406555201353 -49 60546125;14765323768575 -51 60546121;4902341833569 -50 \
    60546119;21270491685959 -50 60546116;13076171566921 -51 60546114;-3941287429647 -50 60546095;2\
    1154583789391 -51 60546089;14947472314543 -51 60546087;4989445011099 -51 60546084;44540070280\
    1 -51 60546082;854197930117 -50 60546063;1168890323655 -47 60546061;4475052731789 -50 60546052;\
    11822750069467 -51 60546050;4322840997919 -51 60546049;-1887488678873553548451 -77 60545519;2\
    163795430699782004977 -77 60545455;571632912524980044783 -77 60545167;5771884075708056149217 -\
    77 60545166;-1595449214984183056257 -76 60545165;55119892236584733233 -74 60545162;-4481475526\
    9065258823 -74 60545161;-1582623653040634439859 -77 60545157;1036285748024850003351 -77 605451\
    56;1042400545342858094865 -76 60545103;-3403765357678437615999 -77 60545101;531270908102195706\
    6235 -77 60545097;5158001199519183853877 -77 60545095;38069876820908481033 -74 60545092;-78276\
    4619421831175483 -74 60545090;2270853980427014498139 -77 60545071;-253551092260456569171 -75 6\
    0545065;1180457384070251476841 -75 60545063;190370947272887323777 -77 60545060;-12044427065763\
    66104425 -75 60545058;-23818714887301 -50 60489199;-47021746394435 -51 60489135;-4834052282598\
    1 -51 60489134;13756468746649 -50 60489133;-7699245676393 -51 60489007;-71008170765017 -50 604\
    89006;16072432422363 -51 60489005;-13777815368937 -49 60489002;-5726580206881 -51 60489001;-29\
    597921593169 -50 60488943;-56241575113735 -51 60488941;-70590381328787 -50 60488937;-553587679\
    58633 -51 60488935;-1638436194849 -47 60488847;19849774026331 -49 60488846;53921968412973 -50 \
    60488845;16034812872779 -51 60488842;36366308755521 -51 60488841;37740676071129 -51 60488839;-\
    4674098320525 -49 60488837;10185311522215 -50 60488836;12081127491381 -51 60488815;-4870861072\
    017 -51 60488813;8007931710873 -48 60488809;13786795165851 -50 60488807;-9298380285917 -50 604\
    88804;9986307401281 -51 60488803;-72212659812037 -51 60488783;-1047518847173 -47 60488781;-144\
    71192989793 -51 60488777;7384439314819 -51 60488775;-7290350910477 -50 60488772;1148088691953 \
    -50 60488771;3695010177695 -50 60488770;-15298585824991 -50 60488751;43089715014775 -51 604887\
    49;-30728140894537 -51 60488745;15533938956479 -50 60488743;-2072369140197 -48 60488740;119442\
    5359647 -49 60488739;-8406204689759 -50 60488738;-107463972918503 -51 60488719;-3148996975183 \
    -46 60488717;-55402195873901 -51 60488713;-38730999271685 -51 60488711;-6837092478973 -51 6048\
    8708;-448285328411 -47 60488707;4471717420455 -51 60488706;9959139298755 -50 60488705;-2162743\
    86339345 -51 60488175;-21263309179149 -48 60488111;-43831516598215 -49 60488110;10000681950810\
    3 -50 60488109;-19339772301815 -48 60487983;-239101941525963 -51 60487982;-32469216180675 -51 \
    60487981;-196610635204459 -51 60487978;-65774530800907 -51 60487977;-53926473725029 -51 604879\
    19;68513739585935 -49 60487917;-76441039224293 -51 60487913;41435315714337 -51 60487911;916978\
    62401633 -50 60487823;133077376309739 -51 60487822;262963599434263 -51 60487821;24472548153882\
    1 -51 60487818;139944234377807 -50 60487817;2863815401983 -45 60487815;-24722887245707 -51 604\
    87813;587521640663 -51 60487812;62592688385 -41 60487791;60991562473351 -50 60487789;212866869\
    299921 -51 60487785;31475698569247 -49 60487783;12210652129785 -51 60487780;318059339339 -48 6\
    0487779;-940190427613 -51 60487759;40366193113649 -49 60487757;191812464735541 -51 60487753;35\
    539932365847 -51 60487751;202936944177 -50 60487748;-695543487655 -46 60487747;1888184468437 -\
    48 60487746;36495513278737 -50 60487727;59056511352609 -50 60487725;38321711949805 -51 6048772\
    1;-9394640392891 -51 60487719;26075050068255 -51 60487716;-13996803869521 -51 60487715;6422231\
    365351 -51 60487714;-132031792632139 -51 60487151;-311997255504475 -51 60487087;-1725158087451\
    85 -51 60487086;14129866456339 -50 60487085;-86959513966305 -51 60486959;-287946027931099 -51 \
    60486958;-6227152076671 -49 60486957;-67572117965017 -51 60486954;-8051685834871 -48 60486953;\
    -89391531041461 -51 60486895;-242466161540749 -51 60486893;-183876845555987 -51 60486889;-2221\
    8920617527 -51 60486887;66811953599739 -51 60486799;117306357125989 -51 60486798;-437367958153\
    27 -51 60486797;132200524724935 -51 60486794;61730202817501 -51 60486793;686804936047 -49 6048\
    6791;-10006821243697 -49 60486789;9501303127935 -51 60486788;-21702096200393 -51 60486767;2905\
    7087799499 -51 60486765;-110929821354613 -50 60486761;-168267382607177 -51 60486759;-771185064\
    6085 -51 60486756;-8676456206681 -51 60486755;18664610724495 -51 60486735;17829181235999 -51 6\
    0486733;9451787680721 -49 60486729;-12363815112553 -51 60486727;-23757437629157 -51 60486724;-\
    24999961611 -46 60486723;402923272145 -51 60486722;-5735317614789 -49 60486671;-861281170145 -\
    51 60486669;77905057463665 -51 60486665;-8938113525057 -49 60486663;-39436459493523 -51 604866\
    60;-17263649872259 -51 60486659;-2220294374243 -50 60486658;-234644525301011 -51 60485103;-122\
    603031842015 -50 60485039;-17890118284801 -51 60485038;-5101398615543 -51 60485037;-1316070269\
    4767 -51 60484911;778384024933 -50 60484910;-167972348455201 -51 60484909;-5903799399963 -50 6\
    0484906;-57879763231043 -51 60484905;21793841509357 -50 60484847;-39170441495563 -51 60484845;\
    12084857779539 -48 60484841;23268102138965 -50 60484839;7974789232083 -51 60484751;26454875686\
    013 -50 60484750;11210661992977 -50 60484749;131303028543675 -51 60484746;5013784000707 -51 60\
    484745;32964437561509 -50 60484743;7798953242281 -51 60484741;23785260648277 -51 60484740;-718\
    44576521121 -51 60484719;-3448756420503 -48 60484717;-43305587537251 -51 60484713;237024852469\
    87 -50 60484711;129916585287 -49 60484708;3713941909549 -50 60484707;-37042061538035 -49 60484\
    655;-121864215077865 -51 60484653;-2146034238305 -46 60484649;-17825222243423 -49 60484647;860\
    6855224529 -51 60484644;4503720861201 -50 60484643;69067222871797 -51 60484623;3947961181903 -\
    49 60484621;8225110829325 -51 60484617;-31544775266573 -51 60484615;-3556599141747 -50 6048461\
    2;-2370058923443 -50 60484611;622823809183 -50 60484609;-1130809978001207174473 -75 60484079;4\
    68546621465715255915 -77 60484015;38986478441097 -52 60484014;49453448139465 -51 60484013;1314\
    2781730445018641531 -77 60483887;32363429742965696561501 -77 60483886;3878121352700404088367 -\
    76 60483885;11644572378172238665291 -76 60483882;1221588440010667723933 -75 60483881;374635240\
    7776614845151 -76 60483823;41090136568624201924615 -77 60483821;25696399034181593045119 -76 60\
    483817;9603208353686113647349 -75 60483815;3723021895921310236355 -75 60483727;742121106310792\
    05495139 -77 60483726;28381112373544841903955 -77 60483725;67515265506910344664439 -77 6048372\
    2;48880697264144948202177 -77 60483721;37575242809309593119343 -76 60483719;256705564076676941\
    7115 -75 60483717;1474422575072545435003 -76 60483716;2267304566736562820755 -74 60483695;6586\
    237113280258922031 -75 60483693;28579612401581121195313 -76 60483689;11536610124733554278815 -\
    75 60483687;4086275473723487929285 -77 60483684;10039998256768702676263 -77 60483683;920250973\
    8459501199299 -76 60483631;96649268430611 -51 60483629;18440069039125195648737 -76 60483625;30\
    229408092139847547735 -77 60483623;-1223430950051449254725 -75 60483620;-29988107030580740189\
    9 -75 60483619;11402003422069 -48 60483617;-150867025154259 -50 60483055;-399700643057321 -51 \
    60482991;-57525248798261 -49 60482990;-21882034733791 -51 60482989;-63466233964727 -51 6048270\
    3;5269330148181 -48 60482702;-132925952076045 -51 60482701;146403763763693 -51 60482698;957859\
    8966485 -50 60482697;3829109285857 -47 60482693;4965751022699 -50 60482692;-350927424675257 -5\
    1 60482671;-199491124424681 -51 60482669;-42784119861069 -51 60482665;-97655508881607 -51 6048\
    2663;7278724246853 -48 60482660;-76400086982271 -51 60482659;76157449848951 -50 60482575;24015\
    365106327 -50 60482573;24513623062053 -48 60482564;37764390900627 -49 60482563;-5258005600608\
    9 -51 60481007;-71859499033735 -51 60480943;-49094107410707 -49 60480942;16350406116209 -50 60\
    480941;-141468733109541 -51 60480815;-158356788757809 -51 60480814;-21658750610799 -49 6048081\
    3;-86661316658165 -51 60480810;-27553518990981 -49 60480809;19683117327417 -51 60480751;-25982\
    4928740897 -51 60480749;-99434526780699 -50 60480745;-15227499948589 -50 60480743;590751594455\
    1 -48 60480655;72641995764579 -50 60480654;-18364839452641 -51 60480653;122142483635023 -51 60\
    480650;4008966894425 -50 60480649;4263708175271 -46 60480647;1521226917243 -51 60480645;113328\
    52001351 -51 60480644;124662701720477 -51 60480591;20152209262235 -51 60480589;10884475222983 \
    -49 60480585;112283895070859 -51 60480583;21270491685959 -50 60480580;13076171566921 -51 60480\
    578;-81824005380949 -50 60480559;-25413151578151 -49 60480557;-19362595915625 -49 60480553;-15\
    606143876175 -51 60480551;4989445011099 -51 60480548;445400702801 -51 60480546;25648082217843 \
    -50 60480527;-13297126022757 -51 60480525;-29583037695349 -51 60480521;56338745144149 -51 6048\
    0519;4475052731789 -50 60480516;11822750069467 -51 60480514;4322840997919 -51 60480513;1713856\
    8701945 -51 60423663;3798594897871 -50 60423471;2078598099201 -51 60423470;57878314514909 -52 \
    60423469;373710128759 -47 60423311;-7461750229625 -50 60423306;-490445474479 -49 60423305;-767\
    5903635917 -51 60423301;33486817910737 -51 60423300;-1647154921415 -49 60423247;2185907768975 \
    -49 60423241;-16297668436799 -51 60423236;528109125577 -50 60423235;57261725142119 -52 6042323\
    4;5511932386961 -50 60423183;-5477381972657 -51 60423181;2703069400529 -51 60423172;-125032781\
    11505 -51 60423170;36240735361369 -52 60423169;3449586837981 -51 60421615;-452785917281 -47 60\
    421551;-2948771404721 -51 60421423;-218938628855 -50 60421422;209215256845 -45 60421421;250343\
    38181205 -51 60421263;-2486864386463 -49 60421262;-15122421303267 -51 60421261;-666250784249 -\
    48 60421258;1460673488891 -49 60421257;10688890121203 -51 60421253;275420367247 -45 60421252;1\
    273113245789 -47 60421199;9178845588449 -51 60421197;3836429332873 -51 60421193;9987992423827 \
    -49 60421188;-396745628231 -48 60421187;-15387090112269 -51 60421186;954064521967 -50 60421135;\
    -6003402081543 -50 60421133;1602365128573 -51 60421124;1772065974585 -49 60421122;11891201634\
    547 -51 60420591;-3978179039505 -49 60420399;-6170200284905 -50 60420398;49647014344169 -51 60\
    420397;19001402682415 -51 60420239;19807860915533 -51 60420234;-16503853388159 -50 60420233;-6\
    558522306003 -50 60420229;59649245680199 -51 60420228;1259466443729 -49 60420175;-106835881268\
    53 -50 60420169;57940527200517 -51 60420164;-9112669741753 -50 60420163;106821617273135 -52 60\
    420162;27181181012493 -51 60415471;-68269469985 -46 60415279;-11327776664171 -51 60415278;1415\
    631457073 -46 60415277;9032711415365 -51 60415119;-2962649374667 -51 60415114;-5868641877223 -\
    50 60415113;-1640857369213 -50 60415109;102171613076661 -52 60415108;10407177268215 -50 604150\
    55;16299695317869 -51 60415049;31616041483973 -51 60415044;35083166470415 -51 60415042;5657044\
    881443 -51 60414991;8771662226327 -51 60414989;15084847729001 -51 60414980;3696231240521 -48 6\
    0414978;5069112224679 -49 60414977;23864551129743 -47 60413423;104678181810215 -50 60413359;19\
    6319402884891 -51 60413358;-192746583885269 -51 60413357;112129007774893 -51 60413231;48569171\
    396653 -50 60413230;39298050414357 -51 60413229;82051941097601 -52 60413226;95469536322207 -5\
    1 60413135;205784843980573 -50 60413133;92242963524007 -51 60413129;457874781105977 -52 604131\
    26;165102686799487 -51 60413071;184916070075593 -51 60413070;-52966181238695 -49 60413069;5698\
    8327419765 -51 60413066;-4626730169121 -51 60413065;137428096080495 -50 60413062;2932882410202\
    53 -52 60413061;-78658990747757 -51 60413060;151596261141745 -50 60413007;107023709293565 -51 \
    60413005;11683789882843 -48 60413001;19356017143879 -51 60412998;-26603901800401 -51 60412996;\
    63587437862519 -52 60412994;113308919316735 -51 60412943"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 1391).take 483) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.rows).drop 367).take 483 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 367 483
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2705).take 240) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows).drop 145).take 240 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 145 240
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 723
    (certificateNumeral% "119143813612884273360568327243710960496353893294133827512681901216644\
    8864297991334053552019535205967859574133401699830464032969943075453857167051126199218084\
    5754326494656077809787369960975127930915766833492242819908232277493890121462278608005163\
    9061124154344653130264785590806379704872081336376181435265974272")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 1391).take 483)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2705).take 240) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-24864520025315 -50 60412941;212804679313\
    17 -51 60412937;1675030513037 -46 60412934;93510356026419 -50 60412932;46640843485395 -51 6041\
    2930;85972072889295 -52 60412928;17138568701945 -51 60358127;3798594897871 -50 60357935;207859\
    8099201 -51 60357934;57878314514909 -52 60357930;-1647154921415 -49 60357711;2185907768975 -4\
    9 60357705;528109125577 -50 60357699;57261725142119 -52 60357698;8501613417033 -50 60357647;-2\
    0400882431907 -51 60357645;-490445474479 -49 60357641;2703069400529 -51 60357636;-180005915926\
    9 -47 60357634;20888928089535 -52 60357633;33486817910737 -51 60357632;27181181012493 -51 6034\
    9935;-68269469985 -46 60349743;-11327776664171 -51 60349742;1415631457073 -46 60349738;1040717\
    7268215 -50 60349519;16299695317869 -51 60349513;35083166470415 -51 60349506;1836219537101 -4\
    8 60349455;1452253212915 -49 60349453;-5868641877223 -50 60349449;15084847729001 -51 60349444;\
    61185891408141 -51 60349442;8497367080145 -50 60349441;102171613076661 -52 60349440;-525553087\
    7517 -51 50331119;11678762258007 -50 50331055;14661708460409 -51 50330991;-26423844845253 -51 \
    50330799;-1343907690551 -47 50330797;-53316319657873 -51 50330795;5172513916941 -50 50330794;-\
    10603761794819 -51 50330789;6026175986895 -50 50330767;6912506090377 -51 50330765;65899618409 \
    -51 50330763;264988721971 -47 50330762;-8330749991407 -50 50330761;538499089017 -50 50330757;-\
    114094166043 -47 50330756;-18793076462171 -51 50330703;19775720268675 -51 50330701;38910801067\
    29 -50 50330700;-2547466239475 -49 50330699;4163458991335 -50 50330698;-31985505139683 -51 503\
    30697;-8237159393293 -51 50330696;-151676194897 -49 50330695;1790318796321 -50 50330693;342457\
    0106119 -48 50330692;25440024860747 -51 50330691;14556340352207 -51 50330690;19669108341503 -5\
    1 50330671;-154223578399 -44 50330666;19134317755263 -51 50330665;-3882024517433 -51 50330663;\
    -6151236776231 -50 50330661;9164923440925 -51 50330660;-8696492666431 -50 50330658;73847296897\
    9 -51 50330639;1482022021377 -49 50330637;5716737085291 -51 50330635;2924450745931 -49 5033062\
    9;2251418702417 -51 50330628;1468069410677 -48 50330626;-966151617589 -50 50330625;32290055617\
    03 -51 50330095;4231368679269 -51 50330031;-1623576447583 -49 50329967;-10519761212555 -50 503\
    29775;-21626349585307 -51 50329773;-36654769909043 -50 50329771;141755850185 -46 50329770;-966\
    6074917123 -51 50329765;3293072497503 -48 50329743;-9413368742051 -48 50329741;45807658640525 \
    -51 50329739;-8788631045467 -49 50329738;19729341884813 -51 50329737;-17800588921455 -51 50329\
    733;-1315309150911 -51 50329732;24168836656115 -51 50329679;-21966883633771 -51 50329677;-3042\
    131049657 -50 50329676;793614657829 -48 50329675;4955675941927 -48 50329674;7791561377367 -49 \
    50329673;-1290649073225 -51 50329672;46122546681675 -51 50329671;10889157099535 -51 50329669;-\
    859485911971 -51 50329668;14999904351623 -51 50329667;13073744483867 -51 50329666;-18859105793\
    99 -50 50329647;-33601592710079 -50 50329642;9349445570387 -51 50329641;-11423276831429 -51 50\
    329639;-43223846145319 -51 50329637;-17721919872419 -50 50329636;-8147474937257 -50 50329634;-\
    16697223137 -50 50265583;27776780293591 -51 50265519;5033932830691 -49 50265455;3793833201297 \
    -50 50265423;-11566996510453 -50 50265421;-31056583271743 -51 50265419;3554115692459 -51 50265\
    418;15954740665031 -51 50265391;2863691940183 -48 50265389;-20913071340651 -51 50265387;220420\
    81673605 -51 50265386;-2411737493495 -50 50265385;-22193282741407 -50 50265327;3813271587875 -\
    49 50265325;-30353705474911 -51 50265324;-10751047820469 -51 50265323;-15717391262137 -51 5026\
    5322;-1771782087943 -48 50265321;81899094345 -51 50265320;-292456102157 -46 50265319;-15757975\
    118279 -50 50265263;-8742886923323 -49 50265261;-10680654904371 -50 50265259;16486843847897 -5\
    1 50265258;14315795930459 -51 50265257;-3161479728931 -51 50265255;-10603761794819 -51 5026525\
    3;14507843282321 -51 50265231;146767556679 -45 50265229;-1415448774247 -51 50265227;-769573157\
    4321 -50 50265226;-1952940457203 -47 50265225;-29183204536873 -51 50265223;538499089017 -50 50\
    265221;-114094166043 -47 50265220;-13273010091167 -51 50265167;-5847729967249 -50 50265165;-22\
    265747197 -50 50265164;-9356159965855 -50 50265163;4656581590797 -48 50265162;4171299578355 -4\
    9 50265161;-12318384125267 -50 50265160;-143714664899 -47 50265159;1790318796321 -50 50265157;\
    3424570106119 -48 50265156;25440024860747 -51 50265155;14556340352207 -51 50265154;19669108341\
    503 -51 50265135;-154223578399 -44 50265130;19134317755263 -51 50265129;-3882024517433 -51 502\
    65127;-6151236776231 -50 50265125;9164923440925 -51 50265124;-8696492666431 -50 50265122;-2193\
    744683349 -48 50265103;14518838538605 -51 50265101;12971505454891 -51 50265099;-1436973781387\
    1 -51 50265098;9258930172821 -51 50265097;13006923189563 -50 50265095;2924450745931 -49 502650\
    93;2251418702417 -51 50265092;1468069410677 -48 50265090;-966151617589 -50 50265089;-180675293\
    841 -48 50264559;5899712297071 -50 50264495;4001229092515 -50 50264431;-18670808691719 -50 502\
    64399;-13024850385993 -49 50264397;-16326699690181 -49 50264395;18371954172691 -50 50264394;20\
    729533972475 -50 50264367;-4175807275609 -47 50264365;4715773003183 -48 50264363;-244739157683\
    3 -49 50264362;-19323340568137 -51 50264361;319509487399 -44 50264303;-16921165135635 -51 5026\
    4301;-12638486860159 -51 50264300;20754686600933 -51 50264299;-37903993734677 -50 50264298;-27\
    80497289769 -51 50264297;-3017129337877 -50 50264296;-5276302762319 -51 50264295;-530931084779\
    3 -49 50264239;-40597512934405 -51 50264237;-20315792326553 -49 50264235;35107121248201 -50 50\
    264234;-2892901318655 -47 50264233;-69435413183815 -50 50264231;-9666074917123 -51 50264229;-1\
    75247498373 -50 50264207;2000363816897 -51 50264205;6426309854427 -51 50264203;-4459743236316\
    1 -51 50264202;3738404493995 -49 50264201;12334978223673 -48 50264199;-17800588921455 -51 5026\
    4197;-1315309150911 -51 50264196;15255556928251 -51 50264143;259703844015 -51 50264141;-432093\
    77118661 -50 50264140;11380039641919 -49 50264139;22320205942277 -51 50264138;20991707611719 -\
    51 50264137;18954323267531 -51 50264136;32694946552373 -51 50264135;10889157099535 -51 5026413\
    3;-859485911971 -51 50264132;14999904351623 -51 50264131;13073744483867 -51 50264130;-18859105\
    79399 -50 50264111;-33601592710079 -50 50264106;9349445570387 -51 50264105;-11423276831429 -5\
    1 50264103;-43223846145319 -51 50264101;-17721919872419 -50 50264100;-8147474937257 -50 502640\
    98;5222136431243 -51 50263535;4419255777577 -51 50263471;5474022862355 -51 50263407;2495561011\
    289 -51 50263215;-18301508832691 -50 50263213;224606644347 -49 50263211;6141816014015 -51 5026\
    3210;3554115692459 -51 50263205;9205115986781 -50 50263183;25390153058543 -51 50263181;-223944\
    19733307 -51 50263179;-5315486769719 -51 50263178;-7292773666217 -50 50263177;22042081673605 -\
    51 50263173;-2411737493495 -50 50263172;-19433249555905 -50 50263119;-16218093851673 -51 50263\
    117;-38180397182763 -51 50263116;-19273502794279 -51 50263115;25764255014775 -51 50263114;9743\
    749458115 -50 50263113;-16399608857241 -51 50263112;-423182464699 -49 50263111;-1571739126213\
    7 -51 50263109;-1771782087943 -48 50263108;81899094345 -51 50263107;-292456102157 -46 50263106;\
    -18288430435771 -51 50263055;8590750453097 -51 50263053;113355755775 -45 50263051;-1436973781\
    3871 -51 50263045;9258930172821 -51 50263044;13006923189563 -50 50263042;-4674407912431 -51 50\
    262511;7568055914873 -51 50262447;7248381987681 -50 50262383;-9384834587375 -49 50262191;-3553\
    5282446535 -50 50262189;-36630214124425 -50 50262187;32839027645241 -50 50262186;1837195417269\
    1 -50 50262181;3690998242045 -49 50262159;10494397343561 -51 50262157;-827582380317 -50 502621\
    55;-55729329279773 -51 50262154;-4775723908833 -51 50262153;-2447391576833 -49 50262149;-19323\
    340568137 -51 50262148;3997991832401 -48 50262095;5305422342151 -51 50262093;-92972978998167 -\
    51 50262092;59925927905977 -51 50262091;-156196027960769 -51 50262090;88505287891635 -51 50262\
    089;5061243085189 -49 50262088;-6713800064651 -50 50262087;-37903993734677 -50 50262085;-27804\
    97289769 -51 50262084;-3017129337877 -50 50262083;-5276302762319 -51 50262082;29145987724203 -\
    50 50068975;300819409575 -45 50068911;417899603767 -50 50068879;773089648017 -50 50068847;-133\
    4402682899 -48 50068815;3680730489695 -50 50068813;-8816583319311 -50 50068812;-1332655277413\
    1 -50 50068811;9704829916289 -50 50068810;48897272809 -43 50068783;870111357461 -49 50068781;-\
    60578081044041 -51 50068780;42559453452367 -51 50068779;49940293447947 -51 50068778;-287774404\
    7857 -51 50068777;-5522554457175 -51 50068719;9581416285069 -50 50068717;-13161433750761 -49 5\
    0068716;-8943884172151 -50 50068715;13727140350087 -50 50068714;-5854771115869 -50 50068713;-2\
    136709833913 -49 50068711;-2913619225749 -49 50068687;3673370744083 -51 50068682;-88135797913\
    7 -47 50068681;-4872160312363 -51 50068679;-35049513129699 -51 50068655;10322347167021 -51 500\
    68653;15521022213597 -50 50068652;4735564769077 -51 50068651;-13863550766555 -51 50068650;-206\
    4497170211 -50 50068649;14235622653557 -50 50068647;7263593809961 -51 50068646;-2792998516347 \
    -51 50068645;1321694022679 -50 50068623;9091481310017 -51 50068621;16248818457069 -50 50068620;\
    72459227897 -47 50068619;-808569754813 -45 50068618;-29896428251783 -51 50068617;79920238471\
    5 -47 50068615;6610073140377 -49 50068614;-7152850338077 -48 50068613;-2936183609691 -48 50068\
    612;2630955599539 -47 50068591;2375462946087 -51 50068589;-7616181486555 -51 50068588;30760797\
    25211 -48 50068587;13296246805265 -50 50068586;16499158282597 -51 50068585;-6304845795459 -51 \
    50068583;-584822267285 -51 50068582;-4828531155279 -50 50068581;8078661800035 -51 50068580;161\
    25380602083 -51 50068579;-4427659615061 -51 50068559;-2450843795389 -50 50068557;1485312934458\
    5 -51 50068556;-17094161311815 -51 50068555;-1024923429009 -48 50068554;-23416648633045 -50 50\
    068553;3456963303187 -48 50068551;853951642649 -48 50068550;-15987507209759 -50 50068549;-1389\
    4300052697 -50 50068548;23824143210839 -51 50068547;-10356862581499 -51 50068546;975288802933 \
    -48 50068527;2690682760331 -48 50068522;-1227341751427 -51 50068521;-8441987889533 -51 5006851\
    9;-22851784976791 -51 50068517;3342580632073 -51 50068516;-1116113623489 -51 50068515;-9559710\
    39771 -49 50068514;7606995509623 -50 50068495;1603514062729 -47 50068493;3950362897777 -51 500\
    68492;-10634705002831 -51 50068491;16438169556641 -51 50068490;-694058332967 -47 50068489;-203\
    74390776511 -51 50068487;-527306590201 -51 50068486;477973401609 -49 50068485;-5793341897901 -\
    51 50068484;15914409590599 -51 50068483;5752453119271 -50 50068482;-5520732784785 -49 50068481;\
    -6465268022503 -49 50067951;5282924496415 -50 50067887;18030828373503 -50 50067855;-285255401\
    73951 -51 50067823;-9281056877935 -50 50067791;-2138948781491 -48 50067789;-21695148123719 -5\
    0 50067788;77129401813251 -51 50067787;68601485324783 -51 50067786;-20273680986931 -50 5006775\
    9;39723988832887 -51 50067757;-7354591963313 -48 50067756;-15256737928161 -51 50067755;3326097\
    4856585 -51 50067754;36169140657307 -51 50067753;21876496943109 -51 50067695;-1978082587747 -4\
    7 50067693;11783518794789 -51 50067692;3038972327359 -48 50067691;-6305955679181 -47 50067690;\
    -63903987640785 -51 50067689;8772271436933 -49 50067687;7456310474083 -50 50067663;-1077529862\
    7855 -51 50067658;-37854309920121 -51 50067657;19455619952939 -51 50067655;-24089824253527 -5\
    0 50067631;396064894207 -48 50067629;7223647333747 -48 50067628;6853102900197 -50 50067627;-23\
    66139674179 -47 50067626;1092035682567 -46 50067625;626278039581 -48 50067623;4916238835553 -5\
    1 50067622;27355929842585 -51 50067621;-31991094803735 -51 50067599;122546021925 -43 50067597;\
    18410917982957 -49 50067596;5679152068191 -51 50067595;53568699705 -51 50067594;-2781219647322\
    3 -50 50067593;705487215981 -50 50067591;-2055949044275 -49 50067590;-6985683042605 -50 500675\
    89;-12275231010427 -51 50067588;-3633306582949 -49 50067567;24853887737337 -51 50067565;241414\
    13891681 -51 50067564;41603771421435 -50 50067563;-18517531013847 -51 50067562;-7094422394113 \
    -50 50067561;-5154275338715 -50 50067559;-1496280443843 -49 50067558;235775367923 -49 50067557;\
    9051393558487 -49 50067556;-12220723469973 -51 50067555;-8058093254801 -48 50067535;837365582\
    585 -49 50067533;8090351828053 -49 50067532;4731905416307 -49 50067531;-8314748929907 -50 5006\
    7530;-533523295091 -49 50067529;8282344403723 -50 50067527;-3537565908901 -51 50067526;-281689\
    43120703 -51 50067525;-24797655772319 -51 50067524;-616182061915 -49 50067523;-852207878765 -4\
    8 50067522;34840869318009 -51 50067503;1500940995131 -48 50067498;-9024527955127 -50 50067497;\
    3273640266451 -47 50067495;-6801780484051 -51 50067493;3795493234765 -51 50067492;401973102786\
    25 -51 50067491;-3204642160897 -50 50067490;1623537716097 -46 50066927;21039341396229 -50 5006\
    6863;260694717935 -47 50066831;15549177034019 -51 50066799;34818374981 -51 50066767;-162609533\
    7457 -47 50066765;-22054507927069 -50 50066764;-625205197253 -46 50066763;9704829916289 -50 50\
    066762;-17013201057375 -51 50066735;13234875911719 -51 50066733;-27079970278407 -51 50066732;-\
    27902693382075 -51 50066731;49940293447947 -51 50066730;-2877744047857 -51 50066729;-756437156\
    817 -47 50066671;-2301636121085 -49 50066669;-4598167161213 -48 50066668;-772390057029 -48 500\
    66667;13727140350087 -50 50066666;-5854771115869 -50 50066665;-2136709833913 -49 50066663;-291\
    3619225749 -49 50066639;3673370744083 -51 50066634;-881357979137 -47 50066633;-4872160312363 -\
    51 50066631;-32613270259487 -50 50066607;-19337667630461 -51 50066605;-703476508705 -47 500666\
    04;10292572801479 -51 50066603;-5561752915907 -51 50066602;9130063188279 -50 50066601;-7015703\
    3759 -45 50066599;7263593809961 -51 50066598;2355372646035 -51 50066597;-17676929156567 -50 50\
    066575;829813515635 -49 50066573;27923685343311 -50 50066572;-27705924263087 -51 50066571;-224\
    87665768871 -51 50066570;21446436601 -44 50066569;7786632126879 -51 50066567;6610073140377 -4\
    9 50066566;45503588605855 -51 50066565;-1453790278077 -51 50066564;51550284758045 -51 50066543;\
    21405414960393 -51 50066541;9936606961493 -51 50066540;1017296463821 -49 50066539;49028687835\
    5 -51 50066538;4069732214777 -50 50066537;-18194269989793 -51 50066535;-584822267285 -51 50066\
    534;26502728665795 -51 50066533;-26864572183197 -51 50066532;7853472283877 -51 50066531;642048\
    9634699 -50 50066511;23781939577705 -51 50066509;15923500320829 -51 50066508"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 1874).take 509) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.rows).drop 338).take 509 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.two 338 509 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2945).take 6) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows).drop 385).take 6 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 385 6 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 515 1686
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 1874).take 509)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2945).take 6) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-48947426775377 -51 50066507;-19555010544\
    43 -50 50066506;-14306609921847 -51 50066505;-1449561436409 -51 50066503;853951642649 -48 5006\
    6502;-9385386340963 -51 50066501;-4479109414909 -50 50066500;-31411211482849 -51 50066499;-554\
    37245959 -44 50066498;2790111826845 -48 50066447;-25781077373569 -51 50066445;-46407562784289 \
    -51 50066444;-11027437388599 -51 50066443;16438169556641 -51 50066442;-694058332967 -47 500664\
    41;-20374390776511 -51 50066439;-527306590201 -51 50066438;15796342982797 -50 50066437;-238557\
    49013047 -51 50066436;-2508632029219 -50 50066435;-10381279843623 -51 50066434;-600185341177 -\
    47 50065903;9739695328665 -51 50065839;4170686072283 -50 50065807;20996291464925 -51 50065775;\
    3987815729389 -51 50065743;42865866007073 -51 50065741;-93233065932229 -51 50065740;4958669862\
    6497 -51 50065739;68601485324783 -51 50065738;-12094662403259 -50 50065711;-12263671410981 -5\
    1 50065709;-60824324180153 -50 50065708;46379354587339 -51 50065707;33260974856585 -51 5006570\
    6;36169140657307 -51 50065705;90070347691043 -51 50065647;27928578423263 -50 50065645;-4744675\
    93039 -45 50065644;48505109144999 -51 50065643;-6305955679181 -47 50065642;-63903987640785 -5\
    1 50065641;8772271436933 -49 50065639;7456310474083 -50 50065615;-10775298627855 -51 50065610;\
    -37854309920121 -51 50065609;19455619952939 -51 50065607;26669826920499 -51 50065583;-29151075\
    40109 -51 50065581;48352266892773 -51 50065580;59266609864861 -51 50065579;-80946139106435 -5\
    1 50065578;28083664286283 -51 50065577;-41689096331909 -51 50065575;4916238835553 -51 50065574;\
    2735109346981 -49 50065573;-10234244598925 -49 50065551;-4691539289465 -50 50065549;162776459\
    29435 -49 50065548;6650843077665 -48 50065547;-18596368173915 -51 50065546;-18123848442963 -5\
    0 50065545;-17085504808735 -51 50065543;-2055949044275 -49 50065542;-7031849999187 -51 5006554\
    1;-2475095045483 -48 50065540;-8355083058173 -50 50065519;55627769939559 -51 50065517;55885479\
    713717 -51 50065516;9179797693343 -50 50065515;8448738292935 -49 50065514;-91354022722623 -51 \
    50065513;-3130952328795 -50 50065511;-1496280443843 -49 50065510;-44573767922051 -51 50065509;\
    -19735956054811 -51 50065508;60254475742961 -51 50065507;-21787191463955 -51 50065487;27737243\
    51253 -50 50065485;68728104665927 -51 50065484;14772366024625 -51 50065483;-52222374284283 -5\
    1 50065482;-6095313715817 -49 50065481;-710863489975 -49 50065479;-3537565908901 -51 50065478;\
    1883752051617 -48 50065477;-12141342291907 -50 50065476;4033137187171 -50 50065475;-2479210464\
    4635 -51 50065474;-5370891962671 -49 50064879;1151966089795 -51 50064815;-15730182070315 -51 5\
    0064751;-1521648737107 -50 50064559;-8223818882189 -51 50064557;3485901000245 -47 50064556;-19\
    737348561329 -50 50064555;-16061555548759 -50 50064554;6152426434257 -49 50064549;281734055218\
    21 -51 50064527;-14475809544791 -51 50064525;53633365820805 -51 50064524;-14015742186373 -50 5\
    0064523;-1167279794895 -51 50064522;-1263304947831 -47 50064521;1406131356743 -47 50064517;117\
    5554901165 -47 50064516;-31418665458083 -51 50064495;5076830231331 -51 50064493;-521666589837\
    1 -51 50064492;33987965218165 -51 50064491;10560464108981 -51 50064490;8158547021607 -49 50064\
    489;11390215740221 -51 50064487;-10195318837849 -51 50064485;-13487248389097 -49 50064484;9284\
    889003337 -51 50064483;13735555889901 -51 50064431;18052647661517 -51 50064426;-2979058597683 \
    -49 50064425;10066558595581 -51 50064423;-1560165943925 -48 50064421;16822612646529 -51 500644\
    20;-3140459225883 -50 50064419;-99353947219 -46 50064399;6516092916219 -51 50064397;-428285209\
    0709 -51 50064395;-1795125708817 -47 50064389;703586602371 -51 50064388;11591815613863 -51 500\
    64387;6340456112389 -51 50064385;-3419869680451869902645 -77 50063855;-725950743949454461855 -\
    77 50063791;1396673892225730568727 -77 50063727;-4786534398691525589707 -76 50063535;-13421025\
    0754402027475 -73 50063533;10219059224017641338003 -77 50063532;-187164390771049694463 -75 500\
    63531;-5844475194482877311949 -77 50063530;879934697200499970283 -77 50063525;-380912366973534\
    5179293 -76 50063503;-230212549518286816651 -75 50063501;9261557781941187281413 -77 50063500;2\
    41016326660717545777 -75 50063499;-6761740623768772046165 -76 50063498;-400194371391581715070\
    1 -77 50063497;-6198663135352520061829 -77 50063493;-3074079065198253856531 -77 50063492;-8683\
    68259715374938925 -74 50063471;956641257543870156529 -76 50063469;8074874447456724110723 -77 5\
    0063468;11674223933609795994577 -77 50063467;8926880660314916401963 -77 50063466;4812388789113\
    151520689 -76 50063465;-637004117141152085607 -75 50063463;-4743734894296033892997 -77 5006346\
    1;916879456575315596175 -77 50063460;2731483390606831471325 -77 50063459;-36080373897710117956\
    63 -77 50063407;460795491119890056597 -75 50063402;6015211928030379697769 -77 50063401;1982512\
    088314941465995 -75 50063399;-227343749226260335253 -73 50063397;-1370385659618231743457 -76 5\
    0063396;99806990540542303445 -77 50063395;6145707607137 -51 50060783;-13952862042415 -49 50060\
    719;-27885934085509 -51 50060687;3286110644137 -50 50060655;-31999908260109 -51 50060463;-1898\
    82828765 -51 50060461;-15594504462591 -51 50060460;-23750766641347 -51 50060459;-1546067002587\
    7 -51 50060458;7220722892441 -49 50060453;13567787302987 -50 50060431;46236227770835 -51 50060\
    429;4380668228573 -51 50060428;-14880611180239 -51 50060427;-6682266130459 -50 50060426;-17766\
    521648381 -51 50060425;21459627215171 -50 50060421;-7534088331813 -51 50060420;7276049922445 -\
    51 50060367;-11636319071847 -50 50060365;-2934613249489 -50 50060364;24006484543735 -51 500603\
    63;-1463701328011 -51 50060362;46039335142771 -51 50060361;-3626832036791 -50 50060359;-233703\
    61144307 -50 50060357;-10684040373889 -51 50060356;-3832274906147 -51 50060354;-9682051120173 \
    -51 50060335;248077503347 -44 50060330;13098312437815 -51 50060329;816217326029 -46 50060327;-\
    46491747657 -44 50060325;-13350921390591 -51 50060324;-9039236931861 -51 50060322;216472678862\
    29 -51 50060303;4697902607035 -51 50060301;-2618588834447 -51 50060300;-2653565293761 -51 5006\
    0299;9168507681077 -50 50060293;-31595636885599 -51 50060292;-14710263136347 -50 50060290;-149\
    0866432861 -48 50060289;-282568270663494367731 -76 50059759;-325574124300825289201 -76 5005969\
    5;532759355084428975539 -74 50059663;841633803126508704757 -76 50059631;-48060149309661445914\
    1 -75 50059439;-1000551157986465718405 -77 50059437;-3550506026243325170191 -77 50059436;-1117\
    606048128941933865 -77 50059435;350183561510647799905 -74 50059434;1327006692589993829671 -76 \
    50059429;-1041529946877560659973 -77 50059407;4297641389061560288165 -77 50059405;-21210069720\
    71582966529 -77 50059404;-897922993980878459463 -76 50059403;-91165583109800636785 -76 5005940\
    2;-8358640039513024947 -75 50059401;1257224843442394016387 -76 50059397;894881196229503667355 \
    -75 50059396;2600394329344928120547 -77 50059343;-4202549826555231359253 -77 50059341;28161014\
    64426544124739 -77 50059340;2532464898798357510253 -76 50059339;2479942501563961794071 -77 500\
    59338;-1042127523303975709847 -77 50059337;-743497007731940085509 -74 50059335;-14131507761350\
    00523693 -75 50059333;-5759812725195373307421 -77 50059332;3505891818510441099229 -77 50059330;\
    928339132928028122239 -76 50059311;-1919865688094493608641 -77 50059306;-88888271272818038278\
    7 -76 50059305;3399129280198444753273 -77 50059303;-293072234741680538081 -77 50059301;1277467\
    92986982072819 -74 50059300;-5572784170401454536923 -77 50059298;3058509380997 -47 50003439;-6\
    5615981885087 -51 50003375;1686265354723 -50 50003373;-32365475676611 -51 50003343;-8336384113\
    119 -49 50003341;53017080450249 -51 50003340;6635813525233 -50 50003311;-309392328849 -50 5000\
    3309;4426024411323 -51 50003308;-18789995949731 -50 50003279;14342692616907 -51 50003277;28005\
    483853041 -49 50003276;-2660750682077 -51 50003275;53009676315573 -50 50003274;-5374497491234\
    5 -51 50003247;273708134125 -50 50003245;-1657151184431 -49 50003244;634170540231 -46 50003243;\
    7780906589197 -49 50003242;9964301751947 -50 50003241;-236253992915 -50 50003183;364462278954\
    55 -51 50003181;2983563767045 -51 50003180;-20248433524997 -51 50003179;-19401961270187 -51 50\
    003178;-39429294917427 -51 50003177;-5718186936897 -50 50003175;-16306565154355 -50 50003119;-\
    3586468926463 -51 50003117;-2844973184867 -49 50003116;17397115228933 -51 50003115;-1345598191\
    7511 -51 50003114;-1081711773243 -47 50003113;12088517037727 -50 50003111;-2792998516347 -51 5\
    0003109;-3376293017571 -49 50003087;-10055736881279 -49 50003085;1464507569799 -49 50003084;29\
    361149161437 -51 50003083;-26597671314981 -51 50003082;6189019079957 -50 50003081;674877487582\
    9 -50 50003079;-7152850338077 -48 50003077;-2936183609691 -48 50003076;1755255894487 -47 50003\
    055;-23382726587 -45 50003053;-8370657885697 -49 50003052;2029082182795 -48 50003051;145379275\
    647 -42 50003050;13366697771053 -51 50003049;28276522447455 -51 50003047;-4828531155279 -50 50\
    003045;8078661800035 -51 50003044;16125380602083 -51 50003043;-17784647867455 -51 50003023;168\
    85330207429 -51 50003021;8928837146761 -49 50003020;-4672297052605 -50 50003019;1134563216361\
    1 -50 50003018;-6108198262781 -48 50003017;60991110204703 -51 50003015;-15987507209759 -50 500\
    03013;-13894300052697 -50 50003012;23824143210839 -51 50003011;-10356862581499 -51 50003010;38\
    67558653865 -51 50002991;-7653347357359 -50 50002989;14599896799529 -51 50002988;1063180760398\
    5 -51 50002987;9530911171699 -49 50002986;11218294152771 -51 50002985;-3015399511483 -49 50002\
    983;-22851784976791 -51 50002981;3342580632073 -51 50002980;-1116113623489 -51 50002979;-95597\
    1039771 -49 50002978;1984374390055 -50 50002959;-38320521328013 -51 50002957;29891576701893 -5\
    1 50002956;-12945693004577 -50 50002955;36430100463441 -51 50002954;-5149687606855 -50 5000295\
    3;1667878350899 -49 50002951;477973401609 -49 50002949;-5793341897901 -51 50002948;15914409590\
    599 -51 50002947;5752453119271 -50 50002946;-5520732784785 -49 50002945;-1540133897335 -49 500\
    02415;-17325790975191 -50 50002351;18715017607705 -50 50002349;4911573087711 -50 50002319;-847\
    49058974693 -51 50002317;22837195925387 -51 50002316;24683171113063 -51 50002287;139648399567\
    7 -49 50002285;22792964370685 -50 50002284;-69448500008437 -51 50002255;-9968749804497 -50 500\
    02253;67259274088357 -49 50002252;64096301406395 -51 50002251;313732229614803 -51 50002250;-30\
    849758525535 -49 50002223;19415246217283 -48 50002221;-5410245064261 -49 50002220;-13417725199\
    7043 -51 50002219;47417474154559 -50 50002218;35762673456901 -50 50002217;24058042828095 -50 5\
    0002159;-11518707523215 -50 50002157;-38079794913861 -51 50002156;23182841063379 -50 50002155;\
    -30572877982703 -51 50002154;-43505976419463 -51 50002153;33097006823833 -51 50002151;-8283381\
    25571 -46 50002095;-51022790351889 -51 50002093;-9531266354355 -47 50002092;18845633629575 -5\
    0 50002091;-139745017211673 -51 50002090;67525236554745 -51 50002089;37489473664785 -50 500020\
    87;27355929842585 -51 50002085;-1255194047375 -51 50002063;16156340880911 -50 50002061;-151114\
    732154455 -51 50002060;40314670664335 -50 50002059;-152997612448739 -51 50002058;-224169911477\
    27 -51 50002057;21093393741025 -50 50002055;-6985683042605 -50 50002053;-12275231010427 -51 50\
    002052;-15324099926281 -50 50002031;-1015158185801 -45 50002029;-48150080670185 -51 50002028;4\
    4796963926617 -51 50002027;17953687141131 -50 50002026;-15272613433861 -51 50002025;3279959892\
    2417 -51 50002023;235775367923 -49 50002021;9051393558487 -49 50002020;-12220723469973 -51 500\
    02019;-10110280114973 -50 50001999;-55369424328133 -50 50001997;-18810685506627 -49 50001996;2\
    5283547011415 -51 50001995;-62192809651983 -51 50001994;-5846459558591 -50 50001993;1240039529\
    4393 -49 50001991;-28168943120703 -51 50001989;-24797655772319 -51 50001988;-616182061915 -49 \
    50001987;-852207878765 -48 50001986;46713381613787 -51 50001967;-8929402793767 -49 50001965;-2\
    3744374096835 -51 50001964;817126820687 -46 50001963;3751273633549 -50 50001962;-714926740176\
    3 -49 50001961;19183628537079 -50 50001959;-6801780484051 -51 50001957;3795493234765 -51 50001\
    956;40197310278625 -51 50001955;-3204642160897 -50 50001954;21298690781325 -50 50001391;-14140\
    824784781 -50 50001327;33339489173343 -50 50001325;-45720434067905 -51 50001295;-9805058918065\
    9 -51 50001293;104737420954371 -51 50001292;27274624788451 -51 50001263;2510879701269 -48 5000\
    1261;-10663242845441 -51 50001260;-18253563857175 -51 50001231;-53237980521453 -51 50001229;94\
    078207512549 -50 50001228;-18130147527129 -51 50001227;6633318644755 -48 50001226;-64695629757\
    797 -50 50001199;56052208744523 -51 50001197;64461134410915 -51 50001196;-52534306021185 -51 5\
    0001195;-20858822040035 -51 50001194;-145315219627 -47 50001193;-7052948037727 -51 50001135;12\
    26418278171 -47 50001133;31638298466021 -51 50001132;-8539785636927 -51 50001131;147291442321\
    1 -49 50001130;-42217847386979 -51 50001129;-5718186936897 -50 50001127;-16685645189701 -49 50\
    001071;3108365782427 -49 50001069;-11489097368941 -49 50001068;25979781269941 -50 50001067;-19\
    471637175487 -50 50001066;-13753676545615 -51 50001065;6076006538555 -51 50001063;235537264603\
    5 -51 50001061;-19163857387177 -51 50001039;-5066569017353 -51 50001037;-28002134871179 -50 50\
    001036;35459598780771 -51 50001035;-60411378515847 -50 50001034;-25315740039525 -51 50001033;-\
    3860575974909 -50 50001031;45503588605855 -51 50001029;-1453790278077 -51 50001028;73358410780\
    43 -48 50001007;25295081546387 -50 50001005;-10173099678965 -50 50001004;22437678944841 -50 50\
    001003;-3407887813483 -51 50001002;9546170853677 -50 50001001;19195661774551 -51 50000999;2650\
    2728665795 -51 50000997;-26864572183197 -51 50000996;7853472283877 -51 50000995;-129002245749 \
    -49 50000975;5696119671989 -48 50000973;4598214945411 -48 50000972;-10299464892193 -49 5000097\
    1;3372456206301 -48 50000970;-16338898758005 -51 50000969;15942921171399 -50 50000967;-9385386\
    340963 -51 50000965;-4479109414909 -50 50000964;-31411211482849 -51 50000963;-55437245959 -44 \
    50000962;-4556481958915 -49 50000911;-24232556014497 -50 50000909;-17207690159 -40 50000908;-4\
    69255013793 -50 50000907;-26776247466799 -50 50000906;-78181221384639 -51 50000905;-2991609474\
    2137 -51 50000903;15796342982797 -50 50000901;-23855749013047 -51 50000900;-2508632029219 -50 \
    50000899;-10381279843623 -51 50000898;631098190115 -47 50000367;13280667507571 -49 50000303;27\
    6970442263883 -51 50000301;-18190712064255 -51 50000271;-14848360535973 -50 50000269;147571502\
    535427 -51 50000268;74205002751939 -51 50000239;23142343809379 -48 50000237;-137558415403483 -\
    51 50000236;-41181136200829 -50 50000207;-108202476747475 -49 50000205;65780590919049 -48 5000\
    0204;117923757926599 -50 50000203;251132107424453 -50 50000202;-164700935150071 -51 50000175;6\
    1906974583279 -51 50000173;-208867917342307 -51 50000172;-30183739850425 -49 50000171;10817192\
    395689 -49 50000170;33196267912925 -50 50000169;29077484101031 -49 50000111;95166656756743 -5\
    1 50000109;78761704459351 -51 50000108;70559012652885 -51 50000107;-96715959787907 -50 5000010\
    6;76584739311803 -51 50000105;33097006823833 -51 50000103;40618437485999 -50 50000047;14974385\
    2528789 -51 50000045;-261899645416555 -51 50000044"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 2383).take 486) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.rows).drop 335).take 486 := by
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
    (PrefixCheckMain.two 335 486 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2951).take 182) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows).drop 391).take 182 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 391 182 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 668
    (certificateNumeral% "118419473850166148642093266460548941116526883538317522869422571580609\
    9171463976371263493907713851511466961408816472536937580842189184506841523505073051604041\
    4144564783878690508139547798431511362014606504081460821373609079463924576446285000841196\
    0509048471239812159889718686314424290195501598238149802717085696")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 2383).take 486)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 2951).take 182) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "121231437337065 -50 50000043;-40674567691\
    3055 -51 50000042;4131748991507 -49 50000041;17758889800593 -49 50000039;56476059352447 -50 50\
    000037;6289486782009 -46 50000015;80468714512429 -51 50000013;-314817491004901 -51 50000012;17\
    1076713735911 -51 50000011;-1156722196001327 -51 50000010;-41363087027461 -51 50000009;-349802\
    58934405 -50 50000007;99449741511833 -51 50000005;-2475095045483 -48 50000004;51139550030735 -\
    51 49999983;68607954777049 -50 49999981;-228963242061829 -51 49999980;7030671064861 -51 499999\
    79;-233515587887201 -51 49999978;-200021528302253 -51 49999977;117781184302755 -51 49999975;13\
    370266995329 -50 49999973;-11944194673307 -50 49999972;51462373900221 -50 49999971;22456994344\
    507 -51 49999951;34361908946059 -51 49999949;-20190480992339 -48 49999948;5282072842703 -49 49\
    999947;-52083903339957 -50 49999946;53805173922309 -51 49999945;15096719205113 -50 49999943;13\
    9735773802019 -51 49999941;199646678318525 -51 49999940;7655083568985 -48 49999939;-2479210464\
    4635 -51 49999938;-16306887887607 -50 49999343;68215752873931 -51 49999279;1686265354723 -50 4\
    9999277;702282606987 -51 49999247;-8336384113119 -49 49999245;53017080450249 -51 49999244;1674\
    971803625 -51 49999215;-309392328849 -50 49999213;4426024411323 -51 49999212;-617447812425 -5\
    0 49999183;6465700487701 -50 49999181;31501052529497 -50 49999180;46266552674769 -51 49999179;\
    47377993077143 -50 49999178;76634030659725 -51 49999151;-38012059674127 -51 49999149;-22498278\
    153941 -51 49999148;55549602104287 -51 49999147;48555712579 -45 49999146;6477151698575 -50 499\
    99145;-6922811994713 -51 49999087;40079227272709 -51 49999085;-11669844800905 -50 49999084;668\
    0988587613 -51 49999083;-10351137566793 -50 49999082;35212671451145 -51 49999081;379391985185 \
    -49 49999079;-13279725484097 -51 49999023;-990629325515 -47 49999021;-26043602217659 -50 49999\
    020;-38402468987141 -51 49999019;-17078136774151 -49 49999018;-29993632143783 -51 49999017;989\
    6299146261 -51 49999015;6152426434257 -49 49999013;26469721364659 -51 49998991;-7353383263317\
    7 -51 49998989;7026446443379 -50 49998988;1933677308797 -50 49998987;-31482963364151 -51 49998\
    986;-21849146332759 -51 49998985;23648562040465 -51 49998983;1406131356743 -47 49998981;117555\
    4901165 -47 49998980;-5307814700119 -49 49998959;-606344805435 -48 49998957;-3217998097599 -5\
    1 49998956;31807830992419 -51 49998955;16131913154689 -49 49998954;3194567771033 -47 49998953;\
    8430018310605 -49 49998951;-10195318837849 -51 49998949;-13487248389097 -49 49998948;928488900\
    3337 -51 49998947;4900402060151 -50 49998895;-7653347357359 -50 49998893;14599896799529 -51 49\
    998892;10631807603985 -51 49998891;34650830265665 -51 49998890;264700756733 -50 49998889;32234\
    74219591 -50 49998887;-1560165943925 -48 49998885;16822612646529 -51 49998884;-3140459225883 -\
    50 49998883;31289680048255 -51 49998863;-61690831565599 -51 49998861;-9411944628099 -51 499988\
    60;1266370958031 -49 49998859;21383036395395 -51 49998858;10774922664767 -50 49998857;28183673\
    566575 -51 49998855;-1795125708817 -47 49998853;703586602371 -51 49998852;11591815613863 -51 4\
    9998851;6340456112389 -51 49998849;-5300040338213300437267 -77 49998319;-281387171591490668285\
    1 -75 49998255;18715017607705 -50 49998253;-7262786293550119105309 -77 49998223;-8474905897469\
    3 -51 49998221;22837195925387 -51 49998220;-270275276006600537183 -73 49998191;1396483995677 -\
    49 49998189;22792964370685 -50 49998188;-4116901269556086119155 -75 49998159;-4025613184699968\
    875165 -75 49998157;14260224144988900971005 -77 49998156;9378693226921800576639 -77 49998155;4\
    011314422954529922421 -76 49998154;-7383582591069803416263 -76 49998127;-265741208076134771637\
    1 -75 49998125;-703725136596572990717 -76 49998124;3563621147488166404679 -76 49998123;-131100\
    02663070873168197 -77 49998122;-2476732200256708430611 -75 49998121;-10482248203101560714909 -\
    77 49998063;-10124910839851564421055 -77 49998061;3107406548171090655625 -77 49998060;20828705\
    08499285794591 -75 49998059;-9878030300756981370213 -77 49998058;-1513634047738347300743 -74 4\
    9998057;3804173452930965046711 -77 49998055;527294404862790924293 -76 49997999;-68705368157286\
    80701519 -77 49997997;-10063628038448248050087 -76 49997996;3543061632022621355957 -76 4999799\
    5;-26955320805320219607843 -77 49997994;-3321869683214542929927 -77 49997993;22603732391361155\
    17377 -74 49997991;879934697200499970283 -77 49997989;1944486324894927569817 -77 49997967;-623\
    6684679030187992779 -76 49997965;-24334080453107846493817 -77 49997964;6680504526198574395739 \
    -76 49997963;-13360208213323941353769 -76 49997962;-6166631033391834932005 -76 49997961;169539\
    86950633706661761 -77 49997959;-6198663135352520061829 -77 49997957;-3074079065198253856531 -7\
    7 49997956;-1061604547432509553615 -76 49997935;3435147318799063799349 -75 49997933;-487081548\
    372982745987 -73 49997932;11425740330590436213643 -76 49997931;8984397829968700412193 -76 4999\
    7930;12731614584147837876725 -76 49997929;6571114312509298868103 -76 49997927;-474373489429603\
    3892997 -77 49997925;916879456575315596175 -77 49997924;2731483390606831471325 -77 49997923;-2\
    811286576775318219471 -77 49997871;-8929402793767 -49 49997869;-23744374096835 -51 49997868;81\
    7126820687 -46 49997867;385214456941661013397 -75 49997866;5307346711381825480297 -77 49997865;\
    1747446729870882563467 -75 49997863;-227343749226260335253 -73 49997861;-13703856596182317434\
    57 -76 49997860;99806990540542303445 -77 49997859;-5565103962265 -50 49997295;81571878520003 -\
    51 49997231;33339489173343 -50 49997229;1417161810207 -51 49997167;-77963551570507 -51 4999716\
    5;-10663242845441 -51 49997164;104737420954371 -51 49997163;-3403679245719 -50 49996975;839170\
    5371673 -50 49996973;-75989832015509 -51 49996972;48922525325377 -49 49996971;-69978526283197 \
    -51 49996970;10450795670295 -49 49996965;3822095364837 -47 49996943;-10391115012875 -51 499969\
    41;-71608521097933 -51 49996940;81955910748177 -51 49996939;-50657652214905 -49 49996938;-7197\
    1617503613 -51 49996937;-48874882791767 -51 49996933;-1162417952597 -48 49996932;2441223381002\
    5 -51 49996911;74754185787693 -51 49996909;4263300125195 -51 49996908;18228332765903 -50 49996\
    907;26983885374255 -51 49996906;19997350203497 -50 49996905;25138421023629 -51 49996903;459134\
    3829445 -51 49996901;32424118981593 -51 49996900;379391985185 -49 49996899;5167426147979 -51 4\
    9996815;-13457106402783 -50 49996813;10506999196611 -51 49996811;-17149889750411 -49 49996805;\
    -46332000841395 -51 49996804;-4201967289579 -50 49996803;-940085328880715267311 -76 49996271;-\
    17353196383223428107245 -77 49996207;276970442263883 -51 49996205;-3720641667763061659337 -75 \
    49996143;-198673453751007 -51 49996141;-35893842577135 -48 49996140;353735296841001 -51 499961\
    39;-3568106699423365603723 -75 49995951;-60093783017688926796691 -77 49995949;-842316144849692\
    9551537 -76 49995948;36284865482287100290403 -77 49995947;-28459495850954244033451 -76 4999594\
    6;5418195963323989106037 -76 49995941;-62224252477517551647931 -77 49995919;-94977999224396844\
    25179 -76 49995917;-1794781807482036285247 -73 49995916;-267181593371874866049 -74 49995915;-1\
    07759280463289574807471 -77 49995914;-10903117385286654524765 -77 49995913;-218659183746060522\
    72453 -77 49995909;-2562846480566474132243 -75 49995908;51449325563724966701 -77 49995887;-175\
    02774901774544147661 -77 49995885;-14285911736043924621623 -77 49995884;2497143139128447863152\
    7 -76 49995883;-5221618430553994547937 -77 49995882;-7980082433165089006583 -77 49995881;12325\
    127467710318439509 -76 49995879;-24101548289800142114149 -77 49995877;-3316356862402656511879 \
    -74 49995876;13450081323941308925367 -77 49995875;75142746516947 -51 49995247;-51014626058971 \
    -49 49995183;26449814041901 -51 49995181;-7033281508299 -49 49995151;-4054712255743 -47 499951\
    49;42017408328679 -51 49995148;3040768584871 -51 49995119;6632385128927 -50 49995117;737640972\
    3453 -51 49995116;-17670123577879 -49 49995087;-28398670136769 -51 49995085;5265859054597 -45 \
    49995084;809283957369 -50 49995083;42752566662419 -49 49995082;-78592964335593 -51 49995055;52\
    453204874553 -50 49995053;117442736851691 -51 49995052;-10451960183203 -50 49995051;6263648367\
    0233 -50 49995050;37234884816093 -51 49995049;-8995691884101 -50 49994991;-30236525478255 -51 \
    49994989;25260601507369 -51 49994988;17295728223151 -51 49994987;-3544372320835 -49 49994986;5\
    970290524923 -51 49994985;-14239096541773 -51 49994983;3614279207409 -48 49994927;34278197303\
    7 -46 49994925;30539450449379 -51 49994924;84639376301207 -51 49994923;12350789290053 -50 4999\
    4922;7357550745303 -50 49994921;29942456878933 -50 49994919;7220722892441 -49 49994917;1353060\
    5546469 -51 49994895;13927441450147 -51 49994893;-67627747870079 -51 49994892;-13370905915273 \
    -51 49994891;-45781997115601 -51 49994890;-19745682764795 -51 49994889;9452754950671 -50 49994\
    887;21459627215171 -50 49994885;-7534088331813 -51 49994884;5981651537153 -48 49994831;3321358\
    94633 -50 49994829;8169504034751 -51 49994828;51084873061021 -51 49994827;1719113994875 -47 49\
    994826;2008778506667 -46 49994825;516843217129 -46 49994823;-23370361144307 -50 49994821;-1068\
    4040373889 -51 49994820;-3832274906147 -51 49994818;-37665839553179 -51 49994799;4782791203831\
    5 -51 49994797;-46903045423043 -51 49994796;21114369780395 -51 49994795;-25534181327433 -51 49\
    994794;13740560944935 -51 49994793;24916696963453 -50 49994791;-46491747657 -44 49994789;-1335\
    0921390591 -51 49994788;-9039236931861 -51 49994786;19255226374421 -50 49994767;-136313490840\
    1 -48 49994765;4262925791329 -51 49994764;9376781456075 -51 49994763;16640168494987 -51 499947\
    62;-14349430829037 -50 49994761;-2704989433557 -51 49994759;9168507681077 -50 49994757;-315956\
    36885599 -51 49994756;-14710263136347 -50 49994754;-1490866432861 -48 49994753;248525023800353\
    8455263 -77 49994223;-1608851569236725636269 -76 49994159;-7269300780373 -50 49994157;-6539223\
    6086477752739 -76 49994127;-105653618986249 -50 49994125;53752450566869 -50 49994124;753476135\
    3616390874125 -77 49994095;1300958362123 -51 49994093;14469742876327 -51 49994092;-12139101878\
    72278810173 -75 49994063;740378568430481579705 -77 49994061;28291716750636140534261 -77 499940\
    60;814709665329532135347 -77 49994059;5869557257429179161209 -75 49994058;-4064729485895029369\
    63 -75 49994031;922487440002856916175 -77 49994029;1936095865721048699153 -77 49994028;1090870\
    56020741480849 -75 49994027;19973669689642592801179 -77 49994026;348149736075414104299 -77 499\
    94025;5415286308224827744753 -76 49993967;-22089360885068948384325 -77 49993965;-4155279864143\
    729504523 -77 49993964;-5652473998176915987 -71 49993963;-5152969883411053810155 -76 49993962;\
    -11362244142858974282481 -76 49993961;-7243891978702029751919 -77 49993959;5340654959022074877\
    91 -76 49993903;-3281900451706765727151 -76 49993901;2065446783041435348549 -76 49993900;29465\
    5724728589138579 -75 49993899;13091214425531815841347 -77 49993898;767415919409821225225 -76 4\
    9993897;-2837858170297024652617 -76 49993895;2205814884775863887143 -76 49993893;-891796934767\
    9960839167 -77 49993871;3968381144246697867389 -76 49993869;-160762180727918994739 -74 4999386\
    8;-7582491950512332164829 -77 49993867;-5521168075594242439103 -76 49993866;-12315986906119639\
    99473 -76 49993865;725127371230961061697 -77 49993863;1781640903321129364099 -76 49993861;8948\
    81196229503667355 -75 49993860;2902062447957133932349 -76 49993807;364191086151655970413 -76 4\
    9993805;-118150720103638909933 -71 49993804;3392392333556737335959 -76 49993803;21562814203847\
    24416655 -77 49993802;338036817367414487925 -74 49993801;4094373523004178809083 -77 49993799;-\
    1022946669897432957869 -75 49993797;-5805280139377345324573 -77 49993796;350589181851044109922\
    9 -77 49993794;1015880804362002439295 -76 49993775;-22934784248499 -50 49993773;-433821438629 \
    -48 49993772;7718218706385 -50 49993771;156989794389886793023 -77 49993770;-177585275569140559\
    7763 -76 49993769;2196585118539455046009 -77 49993767;2033179796109707214367 -77 49993765;1388\
    74984246077669875 -74 49993764;-4153949933931470174427 -77 49993762;5747884805393 -50 49993761;\
    34498519454905 -50 49993199;-144936321079437 -51 49993135;24810976154285 -51 49993133;-106686\
    66043347 -51 49993103;-152051338882347 -51 49993101;-128790421943539 -51 49993100;-35314527034\
    03 -51 49993071;-7833530645903 -51 49993069;16755356206181 -49 49993068;41643170251959 -50 499\
    92879;290588170101277 -51 49992877;-294513326049919 -51 49992876;118999910385235 -51 49992875;\
    -8222109983923 -46 49992874;-78151375242733 -50 49992869;-6032890148089 -48 49992847;931144139\
    4957 -47 49992845;-5595138101083 -48 49992844;435852087727 -48 49992843;-106822027680297 -50 4\
    9992842;-79010019201497 -51 49992841;-25141639900207 -51 49992837;18841168195619 -51 49992836;\
    22585778606577 -51 49992783;3937109978225 -50 49992781;-30732257618605 -50 49992780;4437411674\
    0437 -51 49992779;54980344602063 -50 49992778;-10595793582951 -51 49992777;11896323510855 -50 \
    49992775;-627616976213 -48 49992773;-35715905729617 -51 49992772;-14239096541773 -51 49992770;\
    18225037921235 -51 49992719;12485574170021 -50 49992717;-12199524368893 -50 49992716;-10382214\
    035893 -51 49992715;-94468839092939 -51 49992709;-3711643274185 -48 49992708;-6783743763597 -5\
    1 49992706;2625044457655498792645 -77 49992175;-403111658953651490479 -74 49992111;16336402843\
    3585 -51 49992109;-1661614441488134373487 -76 49992079;-85453914965199 -51 49992077;-138449728\
    491203 -50 49992076;11493755045294579727395 -77 49992047;51869198675033 -49 49992045;246584152\
    07981 -51 49992044;-40808522337321 -51 49992043;2182138351696533127359 -76 49991855;1479272209\
    67339991199 -72 49991853;-12275072318139060403129 -76 49991852;-947736729154521505051 -74 4999\
    1851;-8396907134121598301381 -77 49991850;6724821236929339054713 -75 49991845;-865357218583327\
    0884611 -76 49991823;-1540442918723831607159 -75 49991821;-9807021678069494758083 -76 49991820;\
    -5025603664362389283851 -77 49991819;-21874774667148778894661 -76 49991818;-10798902525761272\
    799627 -76 49991817;13058705945810317906331 -77 49991813;-9928748739761825486613 -77 49991812;\
    12695849571824276616057 -77 49991759;-2724213678692964832811 -76 49991757;-2779284785660788834\
    247 -76 49991756;815750731161805460453 -75 49991755;-754235617253524379661 -76 49991754;322672\
    94356752829487 -70 49991753;8695780318498594896163 -77 49991751;1687950087162493922837 -76 499\
    91749;-1255823453621200372465 -76 49991748;-7780601039499521066607 -77 49991746;1205850315694\
    9 -51 49937903;117999348629 -47 49937839;-3000220909355 -49 49937775;548734783935 -49 49937743;\
    -5469326029743 -50 49937741;-10736328705729 -51 49937739;-606655989587 -49 49937711;722324038\
    643 -51 49937709;13738693930847 -51 49937707;-812293276227 -48 49937583;4738046414173 -50 4993\
    7581;994554854181 -49 49937579;1860346450111 -51 49937578;-1387054199869 -50 49937577;14640515\
    728713 -51 49937573;-3001068651679 -51 49937551;4457798863665 -50 49937549;6311407379941 -51 4\
    9937547;-3680764174125 -51 49937546;901631230127 -50 49937545;-1757607368045 -47 49937541;2587\
    918896491 -48 49937540;-1482169063715 -51 49937487;-23338694167951 -51 49937485;-255136230012\
    9 -49 49937484;-32035123663631 -51 49937483;9187531648877 -51 49937482;12404837819099 -51 4993\
    7481;-6696909418521 -51 49937477;-8063504190987 -50 49937476;1697373448957 -47 49937475;861866\
    6620321 -51 49937474;497151130879 -51 49937455;-5400737838737 -49 49937450;4208516370271 -51 4\
    9937449;-1920387211125 -50 49937445;788312292955 -49 49937444;-5699079501841 -50 49937442;1128\
    5591735393 -51 49937423;1437538646057 -48 49937421;-14194400130373 -51 49937419;9617049410909 \
    -51 49937413;4259172305527 -49 49937412;2338968369097 -48 49937410;-1857104001997 -51 49937409;\
    -8858396680033 -51 49936879;4021572360041 -50 49936815;-480773610883 -47 49936751;13866935037\
    13 -48 49936719;-17451324748903 -50 49936717;-5156656536213 -51 49936715;4715364658663 -51 499\
    36687;-1345624515843 -48 49936685;29391385831639 -51 49936683;-662988532291 -50 49936559;-1287\
    69737285 -45 49936557"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 2869).take 466) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.rows).drop 309).take 466 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 309
    466 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 3133).take 368) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows).drop 61).take 368 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 61 368 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 834
    (certificateNumeral% "549560587241082591512418343405971350549689383618085725092777821519022\
    2921090682582972865680177589091233281991087745304079228143514475885062352591909505233974\
    9719404324457404356111998662007099883116047137453872538480742204706669288522825640098934\
    81557295394401033624903920298")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 2869).take 466)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 3133).take 368) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "23704169595155 -51 49936555;1223982635307\
    3 -50 49936554;-4581694454527 -50 49936553;-3127312392243 -48 49936549;778267502649 -50 499365\
    27;484966128273 -48 49936525;-40518330247185 -51 49936523;6517112447141 -51 49936522;338731867\
    8665 -50 49936521;2314769379059 -51 49936517;2246814969355 -49 49936516;5156162734315 -49 4993\
    6463;5521651052265 -51 49936461;-716193293231 -48 49936460;9603679059805 -50 49936459;17992610\
    592173 -51 49936458;464532189771 -51 49936457;-16156547934259 -50 49936453;5038511510349 -48 4\
    9936452;-10980431346765 -51 49936451;-481715195435 -50 49936450;-10563852515611 -51 49936431;-\
    11462352186389 -50 49936426;16468593949825 -50 49936425;20054306374453 -51 49936421;-923791337\
    5783 -51 49936420;-1617553084935 -51 49936418;-12883159705361 -51 49935855;-8891408946291 -51 \
    49935791;16840657385109 -50 49935727;-11641602509351 -50 49935695;-3763706514575 -50 49935693;\
    -4332736230915 -51 49935691;-5364690239939 -50 49935663;1319985518355 -48 49935661;10729944712\
    93 -50 49935659;15137927819947 -51 49935535;1616492190267 -51 49935533;-3778042513533 -51 4993\
    5531;-608595373911 -48 49935530;-292584256039 -51 49935529;10726328982565 -51 49935525;7201056\
    455053 -51 49935503;7372974379077 -50 49935501;15753780354361 -50 49935499;6683692135039 -51 4\
    9935498;9213067044009 -51 49935497;-2504355767291 -51 49935493;8910975982589 -51 49935492;1503\
    816531171 -50 49935439;62543890135 -49 49935437;1951081895851 -49 49935436;-5974602398549 -49 \
    49935435;-1279155826463 -47 49935434;18612980773673 -50 49935433;-8387702008609 -49 49935429;3\
    682645287671 -50 49935428;162631714135 -46 49935427;-5364437712595 -51 49935426;8420869548805 \
    -51 49935375;-14827004057211 -51 49935373;10012905731997 -50 49935371;196011761071 -47 4993536\
    5;2063282334715 -51 49935364;1253737910873 -51 49935362;-4208922194439 -48 49934831;-620772851\
    9319 -51 49934767;808441752307 -47 49934703;12341770908489 -51 49934671;-3435837943789 -49 499\
    34669;-871505313313 -50 49934667;4142576899401 -49 49934639;8643059388113 -49 49934637;-621942\
    4139005 -50 49934635;-6258398191477 -50 49934511;7141799257673 -49 49934509;51288348009193 -5\
    1 49934507;16822441726327 -51 49934506;-12970563220477 -50 49934505;-4815196202907 -47 4993450\
    1;4899468287757 -50 49934479;-4986765845457 -51 49934477;13591573246609 -51 49934475;-47037111\
    45261 -49 49934474;13900604419515 -51 49934473;14178082803181 -49 49934469;19213290293863 -51 \
    49934468;2415388583751 -50 49934415;2992505617469 -49 49934413;5536189318145 -49 49934412;3521\
    1224771209 -51 49934411;-6636758410171 -50 49934410;4286658451107 -49 49934409;26480539438941 \
    -51 49934405;-413434026903 -49 49934404;6811608740451 -51 49934403;10429756393663 -51 49934402;\
    4627355890633 -49 49929711;-4101049304967 -49 49929647;-14682578952151 -50 49929615;183125160\
    2041 -49 49929583;-2529076796083 -50 49929551;14635750038037 -51 49929549;13714894058369 -51 4\
    9929548;2568457544701 -49 49929547;-3804714246715 -50 49929519;-4120272205135 -51 49929517;103\
    87477670041 -51 49929516;-3998862432739 -49 49929515;-11080162764083 -51 49929391;-19726930243\
    501 -51 49929389;-352267524951 -51 49929388;5546708160985 -49 49929387;-153740004707 -51 49929\
    386;-1166059285009 -47 49929385;9569595040677 -50 49929381;26298235108497 -51 49929359;1259371\
    6959829 -51 49929357;2922834612297 -50 49929356;6010900852203 -50 49929355;-24961023910349 -5\
    1 49929354;-14924921706093 -51 49929353;31974913251297 -51 49929349;3792661039805 -50 49929348;\
    -3379594926123 -51 49929295;-1947032991477 -49 49929293;6796530576319 -51 49929292;6113723234\
    381 -50 49929291;-2056612196623 -51 49929290;225356464433 -47 49929289;-3784110690315 -51 4992\
    9285;-12905412446433 -50 49929284;-591115907993 -46 49929282;-738712090417 -48 49929263;-11787\
    487229613 -50 49929258;4808309014175 -50 49929257;2968889434915 -50 49929253;-987220642797 -5\
    1 49929252;10526245809203 -51 49929250;7636767929071 -51 49929231;10689147387861 -51 49929229;\
    16204272930439 -51 49929228;10762883453933 -50 49929227;1072620448793 -48 49929221;-8226962642\
    1 -48 49929220;-790683153887 -47 49929218;12994553120087 -51 49929217;-45781566627783 -50 4992\
    8687;-5895617631035 -47 49928623;35891936716007 -49 49928591;16321770671597 -49 49928559;-1594\
    09061909741 -51 49928527;-46671378217413 -51 49928525;63371023860605 -50 49928524;-81305626322\
    841 -51 49928523;36268872025167 -50 49928522;-101986013992561 -51 49928495;52126530083985 -51 \
    49928493;35872219838713 -50 49928492;34771987502717 -51 49928491;-197979529684809 -51 49928490;\
    13756468746649 -50 49928489;-37530119074543 -50 49928399;-19748136114293 -51 49928394;1761018\
    369217 -46 49928393;111451236784475 -51 49928367;-56426505184579 -51 49928365;151051577190663 \
    -51 49928364;-7880178031081 -51 49928363;-81704281848869 -50 49928362;49921818590475 -51 49928\
    361;-69567618309117 -51 49928358;-32133234722687 -50 49928357;-61632797033911 -51 49928335;-20\
    679588650127 -51 49928333;151163829422053 -51 49928332;968420951391 -49 49928331;-906189501683\
    95 -50 49928330;24410975196823 -51 49928329;-59090831264107 -51 49928326;-16492137513905 -51 4\
    9928325;926494276605 -48 49928324;-22474572983553 -51 49928271;-313956352095 -45 49928269;2154\
    3846606087 -48 49928268;24605679483717 -50 49928267;68130780090327 -51 49928266;-3887824206003\
    1 -51 49928265;-20864571786521 -51 49928262;32663613152223 -51 49928261;14700366328323 -51 499\
    28260;71742797761615 -51 49928258;35310040949983 -51 49928239;-84561260866323 -50 49928234;357\
    21575478259 -51 49928233;-24498807195313 -50 49928229;21756103280615 -50 49928228;-12963997134\
    87 -46 49928226;9838989451775 -49 49927663;-42800783762431 -51 49927599;26449814041901 -51 499\
    27597;28639140891365 -51 49927567;-4054712255743 -47 49927565;42017408328679 -51 49927564;2849\
    8646915985 -51 49927535;6632385128927 -50 49927533;7376409723453 -51 49927532;-18548565503671 \
    -51 49927503;-23220609204363 -50 49927501;54017231108311 -51 49927500;35259846467101 -51 49927\
    499;9328823593441 -50 49927471;82858571615 -51 49927469;-15155186458653 -51 49927468;643104088\
    01 -42 49927467;-13991894216503 -50 49927375;47827912038315 -51 49927373;-46903045423043 -51 4\
    9927372;21114369780395 -51 49927371;18253944434403 -51 49927343;-33793977842459 -50 49927341;1\
    13798167498131 -50 49927340;43113241367577 -51 49927339;23889178604897 -51 49927338;-346058644\
    0815 -51 49927337;-57288101755849 -51 49927334;132091017930855 -51 49927333;-8205778713387 -5\
    1 49927311;2007887699375 -50 49927309;24852069180061 -51 49927308;4399359183709 -49 49927307;-\
    34950502354007 -51 49927306;3481177718207 -48 49927305;40140531695 -47 49927302;12602224566517\
    7 -51 49927301;4149785276629 -49 49927300;-525040392311 -47 49927247;44275855914711 -51 499272\
    45;30661753133381 -51 49927244;33108565218323 -50 49927243;-21313805790103 -50 49927242;220492\
    58518983 -51 49927241;11857219746989 -50 49927238;89128666983869 -51 49927237;45535809181797 -\
    50 49927236;21691690790179 -51 49927234;21488975675561 -51 49927183;24240142703403 -51 4992718\
    1;17163692838061 -51 49927180;3755364564207 -47 49927179;37286169047569 -51 49927173;753495469\
    8569 -49 49927172;411034500093 -51 49927170;-486069754750209 -51 49926639;28405803247549 -51 4\
    9926575;-7269300780373 -50 49926573;17618889087975 -49 49926543;-141366883618355 -51 49926541;\
    14960806276821 -48 49926540;10184418178951 -51 49926511;-52409330826761 -51 49926509;-95195113\
    59011 -49 49926508;-44346262995031 -48 49926479;-6309930776381 -46 49926477;-135173488720187 -\
    50 49926476;92934331649107 -50 49926475;36106088751383 -51 49926474;-223658791666107 -51 49926\
    447;26317979473269 -51 49926445;115197313807519 -51 49926444;132007053022895 -51 49926443;-226\
    197278560055 -51 49926442;100006819508103 -50 49926441;14633939972641 -50 49926351;-2959925755\
    5949 -51 49926349;-21695123574121 -49 49926348;-15171661442877 -51 49926347;-97367176630095 -5\
    1 49926346;15479343705037 -47 49926345;-83870791170751 -51 49926342;-465822749834507 -51 49926\
    319;-132262496378459 -51 49926317;419283119173193 -51 49926316;310177793704497 -51 49926315;-1\
    3131917786391 -47 49926314;-8822527881223 -46 49926313;117706901153571 -51 49926310;1846689242\
    00605 -51 49926309;-108970303717517 -50 49926287;-21697756144189 -50 49926285;35989012512631 -\
    50 49926284;223800355252997 -51 49926283;-149654930075703 -50 49926282;49129286242337 -49 4992\
    6281;-20968048003279 -51 49926278;-283144085460601 -51 49926277;95460679590243 -51 49926276;-1\
    9492039415159 -48 49926223;-25876390712613 -49 49926221;-187435889473775 -51 49926220;25686034\
    101065 -48 49926219;-12417441238271 -51 49926218;68107128789511 -49 49926217;7711044947561 -4\
    8 49926214;-269509745198085 -51 49926213;18810342163925 -50 49926212;64819258390907 -51 499262\
    10;3449586837981 -51 49924591;954064521967 -50 49924527;1273113245789 -47 49924463;17720659745\
    85 -49 49924461;-396745628231 -48 49924460;-15387090112269 -51 49924459;-452785917281 -47 4992\
    4271;-6003402081543 -50 49924269;9178845588449 -51 49924267;-2948771404721 -51 49924239;383642\
    9332873 -51 49924235;-218938628855 -50 49924234;209215256845 -45 49924229;25034338181205 -51 4\
    9924143;1602365128573 -51 49924141;9987992423827 -49 49924139;-2486864386463 -49 49924138;-666\
    250784249 -48 49924137;10688890121203 -51 49924134;-15122421303267 -51 49924133;1460673488891 \
    -49 49924132;275420367247 -45 49924129;12058503156949 -51 49872367;-1111033440635 -50 49872303;\
    -165166129149 -50 49872301;-1044581146483 -51 49872239;1035689722857 -47 49872237;10778853859\
    739 -49 49872236;5303373888155 -49 49872235;-1049386241969 -49 49872207;-1584732707835 -48 498\
    72205;-182790557473289 -51 49872203;10989123600115 -51 49872202;-13075376983473 -51 49872175;-\
    46926348332141 -51 49872173;12156806631733 -51 49872171;-74033960059235 -51 49872170;334980277\
    63555 -51 49872169;-10445151695039 -51 49872047;-37152774720433 -51 49872045;-119442264129717 \
    -51 49872043;4521129519859 -50 49872042;-26251616153217 -50 49872041;14640515728713 -51 498720\
    37;-8072644847433 -50 49872015;1588734313899 -47 49872013;-27108524563415 -50 49872011;1069653\
    852969 -48 49872010;9229750288559 -51 49872009;-1757607368045 -47 49872005;2587918896491 -48 4\
    9872004;-1236696610963 -51 49871951;-69497643313475 -51 49871949;-29346370158853 -51 49871948;\
    -52888542296045 -51 49871947;-22674464351127 -51 49871946;24156680276427 -51 49871945;-6696909\
    418521 -51 49871941;-8063504190987 -50 49871940;1697373448957 -47 49871939;8618666620321 -51 4\
    9871938;367868035017 -48 49871919;-8312606832695 -51 49871917;-6390736749585 -49 49871915;1960\
    735840601 -50 49871914;-13208710082291 -51 49871913;-1920387211125 -50 49871909;788312292955 -\
    49 49871908;-5699079501841 -50 49871906;-19548607940529 -51 49871887;9873767402271 -51 4987188\
    5;-67849757779743 -50 49871883;10934821382127 -51 49871882;-11997191742503 -50 49871881;961704\
    9410909 -51 49871877;4259172305527 -49 49871876;2338968369097 -48 49871874;-1857104001997 -51 \
    49871873;-8858396680033 -51 49871343;31798097009177 -51 49871279;-21871553502535 -51 49871277;\
    -18740178378891 -51 49871215;67723912088335 -51 49871213;40686335191657 -50 49871212;580314511\
    2685 -50 49871211;-12630402273511 -50 49871183;-53332059618611 -51 49871181;-160385293488003 -\
    50 49871179;-4416187804003 -47 49871178;6330586821323 -50 49871151;64001533946793 -51 49871149;\
    73852475150455 -49 49871147;-20593154454173 -51 49871146;26561515842001 -50 49871145;-6779749\
    939663 -49 49871023;-125933304637 -51 49871021;22364306661745 -51 49871019;54757206886085 -51 \
    49871018;-5145998685313 -48 49871017;-3127312392243 -48 49871013;-223888515087 -48 49870991;12\
    890692231921 -49 49870989;228600413298137 -51 49870987;6383543484701 -50 49870986;966438911955\
    33 -51 49870985;2314769379059 -51 49870981;2246814969355 -49 49870980;-3925506135583 -49 49870\
    927;-22243255539025 -51 49870925;-6575653335171 -49 49870924;9512234053965 -50 49870923;-36577\
    767724963 -51 49870922;57782486175169 -51 49870921;-16156547934259 -50 49870917;5038511510349 \
    -48 49870916;-10980431346765 -51 49870915;-481715195435 -50 49870914;-1461234585085 -47 498708\
    95;32084419889187 -51 49870893;90527795834305 -51 49870891;-14762330035789 -49 49870890;108253\
    67320291 -48 49870889;20054306374453 -51 49870885;-9237913375783 -51 49870884;-1617553084935 -\
    51 49870882;-12883159705361 -51 49870319;17220140538471 -51 49870255;3484578362095 -49 4987025\
    3;-8588862673709 -51 49870191;-2020780160337 -49 49870189;-102295911469127 -50 49870188;-34234\
    072022807 -51 49870187;-15595124256047 -50 49870159;-4494397959629 -50 49870157;-1495203519703\
    97 -50 49870155;31160761626313 -50 49870154;-14521502126601 -51 49870127;12984576038655 -50 49\
    870125;5118701487707 -50 49870123;-36341830137929 -50 49870122;-1073799371457 -50 49870121;299\
    95009823629 -51 49869999;-2764655872433 -47 49869997;-43146325813649 -50 49869995;274494149969\
    89 -51 49869994;-41903414920247 -50 49869993;10726328982565 -51 49869989;40379671309453 -51 49\
    869967;17443854567133 -50 49869965;68447054404017 -50 49869963;3852523453019 -48 49869962;2596\
    7622441447 -51 49869961;-2504355767291 -51 49869957;8910975982589 -51 49869956;-6590867006257 \
    -50 49869903;2833666704017 -49 49869901;20705434755773 -49 49869900;-36240475311869 -51 498698\
    99;-18691726571957 -51 49869898;80447215720075 -51 49869897;-8387702008609 -49 49869893;368264\
    5287671 -50 49869892;162631714135 -46 49869891;-5364437712595 -51 49869890;8246458989531 -49 4\
    9869839;666829827405 -48 49869837;36158138447187 -50 49869835;511667659639 -51 49869834;-10482\
    13778599 -50 49869833;196011761071 -47 49869829;2063282334715 -51 49869828;1253737910873 -51 4\
    9869826;-4208922194439 -48 49869295;111099706203335 -51 49869231;-39482137725833 -51 49869229;\
    -51413479830963 -50 49869167;135402088769181 -50 49869165;-872197366748297 -51 49869164;-57324\
    4566941379 -51 49869163;-32647382802649 -51 49869135;22525727308399 -48 49869133;6626733948845\
    93 -51 49869131;-200518765626971 -50 49869130;-44576478938003 -51 49869103;-40209632381979 -5\
    1 49869101;122720749933007 -49 49869099;146517072422229 -51 49869098;159729162665553 -50 49869\
    097;41092753635981 -51 49868975;-2737270010565 -49 49868973;319268596601655 -51 49868971;-7732\
    068214065 -49 49868970;-12783363967519 -47 49868969;-62839984121019 -51 49868965;3343099939109\
    45 -51 49868943;309726476965129 -51 49868941;987041293582135 -50 49868939;195389672792845 -49 \
    49868938;436324655334135 -51 49868937;28677310832505 -48 49868933;19213290293863 -51 49868932;\
    9277566371805 -51 49868879;-1365766532377 -51 49868877;588444170816769 -51 49868876;6441949657\
    3937 -50 49868875"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 3335).take 437) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.rows).drop 263).take 437 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 263 437
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 3501).take 299) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows).drop 429).take 299 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 429 299 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 736
    (certificateNumeral% "119495097047145711857654037643427414489516778274904289255854714381917\
    5931015263844966298688670995256636221036260646689990400098675138698807000329724631987374\
    3268803272135845926588568206602810345047360735875000518670461322115290252953794110806275\
    4857897375707306370142987052224923146098595730827694793633562624")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 3335).take 437)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 3501).take 299) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3013630774513 -50 49868874;1937384283492\
    97 -50 49868873;229931297001045 -51 49868869;231047223581069 -50 49868868;63916838451085 -51 4\
    9868867;107295145107407 -51 49868866;4627355890633 -49 49864175;-2667732920293 -49 49864111;-7\
    205642411891 -51 49864109;-75839042411763 -51 49864079;-75285346160085 -51 49864077;-604610185\
    1855 -49 49864076;18281308899101 -51 49864047;-13440801768765 -51 49864045;-988978785561 -48 4\
    9864044;5303373888155 -49 49864043;-8301016262767 -49 49864015;46403197755969 -51 49864013;-28\
    151984576095 -48 49864012;-76977037724203 -50 49864011;-17354610245307 -50 49864010;-355438649\
    39075 -51 49863983;-18509104156643 -50 49863981;5057725001049 -49 49863980;-29412826346315 -5\
    1 49863979;-130701251992655 -51 49863978;56469274604739 -51 49863977;-11047841719331 -51 49863\
    855;-81343623330601 -51 49863853;-19373126063483 -48 49863852;-55054465797815 -50 49863851;518\
    9172359721 -50 49863850;-136894482294201 -51 49863849;9569595040677 -50 49863845;917526209679\
    5 -51 49863823;12515637341813 -50 49863821;-55242196555555 -51 49863820;403676148037 -45 49863\
    819;6001570443329 -50 49863818;6438403156767 -51 49863817;31974913251297 -51 49863813;37926610\
    39805 -50 49863812;-3134122473371 -51 49863759;-6743385138929 -48 49863757;-6172195191009 -50 \
    49863756;-2156493040913 -49 49863755;-33918608196627 -51 49863754;29995206813 -42 49863753;-37\
    84110690315 -51 49863749;-12905412446433 -50 49863748;-591115907993 -46 49863746;462761916192\
    5 -50 49863727;-21662368406873 -51 49863725;4222849978907 -50 49863724;72027638967979 -51 4986\
    3723;10026461830789 -51 49863722;644126284095 -45 49863721;2968889434915 -50 49863717;-9872206\
    42797 -51 49863716;10526245809203 -51 49863714;-4445786627261 -48 49863695;15622174650873 -51 \
    49863693;-84050194231645 -51 49863692;-63378628206059 -51 49863691;3860300760843 -51 49863690;\
    -49765572183133 -51 49863689;1072620448793 -48 49863685;-82269626421 -48 49863684;-79068315388\
    7 -47 49863682;12994553120087 -51 49863681;88905521448629 -51 49863151;6118749209627 -49 49863\
    087;7988762826871 -50 49863085;34361766901933 -49 49863055;195718636352235 -51 49863053;672433\
    86030161 -50 49863052;15921792461797 -48 49863023;215601207527483 -51 49863021;10344513435674\
    1 -51 49863020;5803145112685 -50 49863019;-457066431233673 -51 49862991;-8595985471617 -48 498\
    62989;-218873581749905 -49 49862988;-242070489142757 -50 49862987;-129930759157037 -50 4986298\
    6;92607081149317 -51 49862959;190934059062805 -51 49862957;661578143554815 -51 49862956;337775\
    357017859 -51 49862955;-410286938263581 -51 49862954;183390724859391 -51 49862953;-10690611646\
    0161 -51 49862831;83299041019543 -51 49862829;9992200036159 -48 49862828;-28315898007107 -50 4\
    9862827;-217299632392591 -50 49862826;-355794917358275 -51 49862825;-83631336365025 -51 498628\
    21;-3099897698637 -51 49862799;1600882146575 -47 49862797;207734340368539 -50 49862796;1405882\
    41999137 -51 49862795;-24726591498959 -48 49862794;42091130737825 -51 49862793;38552461869989 \
    -51 49862789;-51274952259247 -51 49862788;-106706541170473 -50 49862735;-91067380816115 -51 49\
    862733;39487527013763 -49 49862732;-2826992458641 -50 49862731;-216397924287983 -51 49862730;1\
    1938633133285 -50 49862729;-8465142363329 -49 49862725;-16732173344295 -51 49862724;-312753338\
    2817 -48 49862722;95692854686561 -50 49862703;54290846233585 -51 49862701;225404037427683 -51 \
    49862700;-14736974735791 -50 49862699;-192019337790381 -51 49862698;54770497274453 -49 4986269\
    7;17227115866185 -51 49862693;84679635237899 -51 49862692;-19744298662583 -51 49862690;-320392\
    2330741 -51 49862689;9838989451775 -49 49862127;-8327747747953 -49 49862063;75661181461613 -5\
    1 49862061;66573315300069 -51 49862031;16770215614009 -50 49862029;118535405348951 -51 4986202\
    8;-6885765263971 -50 49861999;29965788082621 -51 49861997;195779453836019 -50 49861996;-342340\
    72022807 -51 49861995;10774050387271 -50 49861967;12468640192241 -51 49861965;-58479867342218\
    9 -51 49861964;-83759859778701 -50 49861963;295370462769339 -51 49861962;39661954296675 -51 49\
    861935;22083013030221 -48 49861933;60540713032171 -50 49861932;79221647024025 -51 49861931;-14\
    053294621961 -50 49861930;70268165563403 -51 49861929;53706154787429 -50 49861807;168887436862\
    553 -51 49861805;-134336026890943 -50 49861804;281259490325215 -51 49861803;-107816628235929 -\
    50 49861802;-19680384927293 -48 49861801;-195221999204287 -51 49861797;15001130251195 -49 4986\
    1775;-2430662558571 -51 49861773;48812955417549 -51 49861772;7672407727675 -50 49861771;993756\
    1754827 -49 49861770;15324550837851 -50 49861769;-3049045196937 -48 49861765;-897287756979 -5\
    0 49861764;-3073751668979 -48 49861711;4345886416999 -47 49861709;4915317294761 -51 49861708;5\
    3875064718973 -51 49861707;-9873297364253 -50 49861706;8763816068423 -50 49861705;982852204575\
    05 -51 49861701;24692711054527 -50 49861700;21691690790179 -51 49861698;16514423255865 -49 498\
    61647;14219750662055 -49 49861645;-669139611213 -46 49861644;42230214841055 -50 49861643;97236\
    188433531 -51 49861642;22757984777931 -51 49861641;-73822838540357 -51 49861637;1457276712943\
    5 -50 49861636;-3667719829947 -51 49861634;28627941922703 -51 49861007;-37951625078079 -50 498\
    61004;-329570579029015 -51 49860972;-149218815662217 -50 49860971;-224850136302651 -51 4986094\
    0;-11247010889871 -48 49860939;-207193413169187 -51 49860938;534610897509347 -51 49860783;-129\
    898227189895 -50 49860780;66284793996479 -49 49860779;-485819874494031 -51 49860778;-100310271\
    660509 -48 49860777;572353580127179 -51 49860773;266079399717875 -49 49860748;487951952804995 \
    -51 49860747;-242736400547 -51 49860746;511777508875065 -51 49860741;2024372407473 -49 4986074\
    0;43877617634669 -51 49860687;-226772718900393 -51 49860685;411156703017595 -51 49860684;25477\
    3009409155 -51 49860683;-435416136418103 -51 49860682;-160174193239261 -51 49860681;-916331977\
    06321 -51 49860677;13812648260733 -47 49860676;10405521720425 -50 49860674;4921660999015 -50 4\
    9860015;-6875310153593 -51 49860013;-46473884507461 -51 49859951;-52648591747281 -50 49859949;\
    -12756811430861 -49 49859948;-6046101851855 -49 49859947;-10876713677643 -50 49859919;16753328\
    660563 -50 49859917;-231104447526779 -51 49859915;-45698344090729 -51 49859914;-2160710427565 \
    -48 49859887;14750736262633 -51 49859885;-996033491045 -50 49859883;-14166822983355 -49 498598\
    82;717851463787 -46 49859881;3979126529975 -51 49859759;-14987825538321 -51 49859757;-81754010\
    838021 -50 49859755;1675086067271 -50 49859754;-68508409827361 -51 49859753;-3978751968515 -5\
    1 49859727;-4066593571257 -51 49859725;1656757812073 -48 49859723;12363084899565 -50 49859722;\
    13936837034555 -51 49859721;12719141897929 -51 49859631;-6674880787089 -50 49859629;1060362859\
    24133 -51 49859627;8077013253865 -51 49859626;12256172651573 -49 49859625;-12368861271237 -51 \
    49859599;6559569029197 -51 49859597;-3978359177931 -47 49859595;-1768630155321 -49 49859594;-2\
    5771188698127 -51 49859593;-15923688182637 -51 49858927;43433546681389 -51 49858924;9960940628\
    311 -48 49858923;-47271621731625 -51 49858895;-573095158213513 -51 49858891;14900200152355 -5\
    0 49858890;-422513557413 -45 49858735;137757919285627 -50 49858731;-201716325448591 -51 498587\
    30;-3951930589517 -50 49858729;102007960262711 -51 49858725;1803491668417 -51 49858703;3800217\
    5937767 -50 49858699;-5783908704679 -49 49858698;-17573227514469 -50 49858693;6659744061141 -5\
    1 49858607;5814568071561 -50 49858605;166269090773663 -50 49858603;-12418010010839 -48 4985860\
    2;1236308038989 -48 49858601;173803349006919 -51 49858597;-13716155875011 -50 49858596;3784907\
    9156277 -51 49858593;-9966245850465 -50 49857967;9227972964737 -49 49857965;12088912126091 -4\
    9 49857903;231474209480237 -51 49857901;16535290805799 -46 49857900;123662913646245 -50 498578\
    99;29252300012325 -51 49857711;8717421478911 -49 49857709;-53823972623715 -51 49857707;3142915\
    5026487 -51 49857706;233048939516713 -51 49857701;15893301409897 -51 49857679;14549585128839 -\
    49 49857677;158076026825217 -51 49857675;176037698487645 -51 49857674;63075982617691 -51 49857\
    673;348258367437 -44 49857669;72415764306317 -51 49857668;9320948939979 -50 49857551;-28096912\
    945919 -51 49857549;-199982890987 -45 49857547;24181130193473 -49 49857541;24854412335129 -51 \
    49857540;-4866782943983 -50 49806831;-8094419612767 -51 49806671;2202080143411 -51 49806669;-1\
    6802749311683 -51 49806575;-1543110408349 -49 49806573;-3992977788159 -51 49806572;-2295521006\
    543 -49 49806571;2582309169299 -51 49806479;4815597107469 -50 49806477;931251779873 -48 498064\
    75;959042323305 -50 49806474;762511146893 -51 49806471;-8218593971929 -51 49806469;17187737051\
    259 -51 49806468;1631614705289 -48 49806415;-1867936920619 -47 49806410;-3871000043375 -49 498\
    06408;2466421269443 -51 49806407;20823491811715 -51 49806404;-1567517570101 -49 49806403;-3427\
    72343093 -48 49806402;-2014531776737 -50 49806351;-4675085014219 -51 49806349;-27384427730243 \
    -51 49806347;3480610742359 -50 49806341;-666267591327 -50 49806340;-33763376186599 -51 4980633\
    8;-11532309119137 -51 49806337;8211295038035 -50 49804783;-1056191520173 -47 49804719;-7934644\
    325677 -51 49804655;-1255216083653 -50 49804623;-841658715487 -49 49804621;3735845286173 -48 4\
    9804619;-4339025469735 -50 49804527;-16129194224279 -51 49804525;-43267131499015 -51 49804524;\
    10210351094593 -51 49804523;2330921211497 -50 49804463;-1339693983785 -51 49804461;81175306793\
    7 -49 49804459;-8586542867943 -51 49804458;49292417397759 -51 49804455;-787119882701 -49 49804\
    453;62502965781 -50 49804431;14713012099671 -51 49804429;5305678412043 -51 49804427;-372033195\
    9301 -51 49804426;6278456689225 -51 49804423;-15464078148401 -50 49804421;431817723431 -48 498\
    04420;-14694900964375 -50 49804367;7708967976941 -50 49804365;22233895480377 -51 49804364;-165\
    87920429951 -51 49804363;569804253915 -46 49804362;1204340918395 -51 49804360;-41634168119201 \
    -51 49804359;-10887449390151 -49 49804357;-2706307288717 -51 49804356;5734295122357 -50 498043\
    55;2163606500455 -50 49804354;1364278855613 -49 49804303;-993362954295 -50 49804301;1004285306\
    417 -51 49804299;8772434461237 -50 49804293;4251814226211 -51 49804292;-12648203045337 -50 498\
    04290;17897473869061 -51 49803759;7436186247689 -50 49803599;-708519751421 -51 49803597;295214\
    464087 -48 49803503;6980249428745 -51 49803501;-3155103044659 -49 49803500;3030999965095 -51 4\
    9803499;-1715630627487 -48 49803407;294422390805 -46 49803405;14212520592791 -50 49803403;3621\
    50888479 -47 49803402;3963715734335 -48 49803399;-8785391033753 -49 49803397;-22229460421281 -\
    51 49803396;-31867651307441 -51 49803343;-656926839767 -45 49803338;-6086577373177 -51 4980333\
    6;-5060049311585 -48 49803335;47012346939979 -51 49803332;-38182111681099 -51 49803331;-248663\
    14028493 -51 49803330;7182234132429 -51 49798639;11173738963993 -51 49798479;-2590955161025 -5\
    1 49798477;-17268134666597 -50 49798415;21373611351137 -51 49798413;14834678577291 -51 4979841\
    2;-4099166947975 -51 49798383;-1820419524129 -49 49798381;-7297147068475 -50 49798380;54347739\
    19869 -50 49798379;24647200066863 -51 49798287;11344783797225 -51 49798285;-19942363637279 -5\
    1 49798284;-14515671161721 -51 49798283;95015070757 -47 49798282;-1310253079459 -48 49798280;8\
    238229898175 -49 49798279;15331268516253 -51 49798277;9919632603777 -50 49798276;-282337846102\
    3 -51 49798223;16473245868727 -51 49798218;-5260010968631 -51 49798216;-23403664721973 -51 497\
    98215;9054032638887 -51 49798212;1906384381509 -48 49798210;44906424635 -50 49798159;146490586\
    15009 -51 49798157;643642592581 -50 49798156;4628063375867 -50 49798155;1680269650839 -48 4979\
    8149;18676507235277 -51 49798148;3397417872839 -48 49798146;2161081313751 -50 49798145;1862026\
    707509 -51 49796591;-5805964140795 -50 49796527;-31861500814587 -51 49796525;-35509706326587 -\
    51 49796495;17191680188301 -51 49796493;113847634845311 -51 49796492;-23139686235993 -51 49796\
    463;-47573294866659 -51 49796461;-24165624913735 -50 49796460;-692042764539 -49 49796431;-1858\
    2389860441 -51 49796429;-15750938994705 -50 49796428;-29676864384515 -51 49796427;149404753383\
    29 -51 49796367;-48571784565281 -51 49796365;-74750766544207 -51 49796364;30507093734731 -51 4\
    9796363;6772754924513 -51 49796335;17160421275773 -51 49796333;-2617159479789 -50 49796332;220\
    35546585191 -51 49796331;-12692558337713 -51 49796303;11638774041537 -51 49796301;171626961911\
    43 -51 49796300;-34774347423595 -51 49796299;35311993911675 -51 49796271;2365817791785 -48 497\
    96269;307945136694269 -51 49796268;29337570790467 -51 49796267;-27374378900639 -51 49796266;-1\
    20467841548207 -51 49796264;6606837662975 -49 49796263;-8393004340979 -51 49796262;26303871980\
    4563 -51 49796261;-5480197129669 -49 49796239;110355933088047 -51 49796237;40910917921439 -50 \
    49796236;-15003814130253 -51 49796235;-13995941869297 -50 49796234;-745116420753 -51 49796232;\
    39106751081623 -51 49796231;4268550778477 -51 49796230;180368967052821 -51 49796229;5809133553\
    417 -51 49796228;-1406426856087 -50 49796175;-6980677070361 -49 49796173;81255988158217 -51 49\
    796172;-11088884619889 -51 49796171;-1385592884559 -47 49796170;-5929449016003 -49 49796168;12\
    6770367825 -43 49796167;-7915188983997 -51 49796166;-4825920351955 -49 49796165;-298789054777\
    7 -50 49796164;-13437433474171 -51 49796162;-5054513735071 -50 49796111;-4046435721773 -49 497\
    96109;3884838276847 -51 49796108;-17992041179737 -51 49796107;3035651571721 -50 49796101;36820\
    441929933 -51 49796100;-6690671215039 -51 49796098;672696130989 -51 49795567;-199290555050629 \
    -51 49795407;56939738683437 -50 49795405;28728712970399 -49 49795402;-49795455047159 -51 49795\
    343;130602426676447 -51 49795341;-119016572579439 -51 49795340;-10414358858271 -49 49795338;14\
    2426296453535 -51 49795336;-34232112847357 -51 49795311;-71656190852863 -51 49795309;-12020852\
    0665193 -51 49795308;-5667626980841 -51 49795307;-29523224385859 -49 49795306;4983654231235 -5\
    1 49795304;-704016576045 -45 49795279;-10197757676191 -51 49795274;-17173836649313 -51 4979527\
    2;-92838930232191 -51 49795271;-162268961216157 -51 49795215;158768861516277 -50 49795213;6803\
    2781255995 -51 49795212;-13503350831285 -49 49795211;27459138651599 -49 49795210;3244719934536\
    67 -51 49795208;14025898270025 -51 49795207;48911217667599 -49 49795206;111438584880019 -51 49\
    795205;108289072955665 -49 49795204;-916207701985 -50 49795151;30322551670293 -49 49795146;407\
    61816264447 -51 49795144;105942963979 -48 49795143;56518701801909 -51 49795142;34993545137051 \
    -50 49795140;4659304392255 -50 49795138;2361781262205 -51 49792431;-13817581846291 -51 4979242\
    9;-45610712788709 -51 49792367;-23839883043351 -48 49792365;-193616855476597 -50 49792364"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 3772).take 363) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows).drop 188).take 363 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.two 188 363 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 3800).take 356) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows).drop 216).take 356 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 216
    356 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 719
    (certificateNumeral% "251231377165341357974058691710032335681426233510157292622178509000059\
    9886149568473484466651960114574434041047416822773103748007028164648511932033261112071440\
    3571210466000460070709923889969859201082940932845425867739877472806479353153075585813982\
    502769774837200857631050924722140235224242499483810682997418")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 3772).take 363)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 3800).take 356) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-120618754418575 -51 49792363;11678969766\
    707 -51 49792335;17989301051813 -50 49792333;21174094942555 -51 49792331;29907071817215 -51 49\
    792239;37122360213287 -51 49792237;105789113024555 -51 49792236;50317922171219 -51 49792235;90\
    78988248371 -51 49792207;24704028911 -41 49792205;-40669286765695 -50 49792203;-2651545498769\
    5 -51 49792175;-4165327337215 -50 49792173;-43586328745191 -49 49792171;11487814049953 -49 497\
    92170;27273528124901 -50 49792167;28419458275483 -50 49792166;-92105436432285 -51 49792165;-80\
    67626755529 -51 49792143;-88379804214465 -51 49792141;-13756645561139 -47 49792139;16923678284\
    13 -49 49792138;11507972355797 -51 49792135;-9676761823153 -50 49792134;-1843284852555 -46 497\
    92133;-17717160086041 -50 49792132;1276120931903 -50 49792015;17994329951575 -50 49792013;5698\
    3193810599 -51 49792011;24951391167111 -51 49792005;7962604021011 -51 49792004;-6217785626427\
    7 -51 49791311;-129442785676783 -51 49791309;-96386911996479 -50 49791306;-3192958939639 -48 4\
    9791215;-15623797101695 -47 49791213;111949298771675 -51 49791212;32469488664383 -49 49791211;\
    -667360652120675 -51 49791210;-272945836140455 -51 49791208;-38469356316545 -50 49791207;-3398\
    6082884809 -51 49791183;-108418033502885 -51 49791178;-67340797275529 -49 49791175;-4733848723\
    425 -48 49791119;-215486622148313 -50 49791117;-457329375996501 -51 49791115;-20658395790833 -\
    48 49791114;-67919318665061 -48 49791111;-272014401972743 -51 49791110;-15892617667813 -48 497\
    91109;-39400808507605 -48 49791108;-4866782943983 -50 49741295;-4521374141991 -50 49741135;202\
    18576830771 -51 49741133;1460413739655 -50 49741130;-7349419222845 -50 49741039;-239650576864\
    3 -51 49741037;-6326562715041 -51 49741036;-3570745101531 -51 49741035;6524829740437 -50 49741\
    034;3234969136135 -49 49741032;-11041572181157 -51 49741031;8209300227875 -51 49740943;2204221\
    150519 -48 49740941;-11783937658629 -51 49740939;8300667746647 -51 49740938;-26404665388787 -5\
    1 49740935;-8218593971929 -51 49740933;17187737051259 -51 49740932;-1549854547683 -49 49740879;\
    -26009438466399 -51 49740874;-2807295869679 -49 49740872;7346449527135 -51 49740871;208234918\
    11715 -51 49740868;-1567517570101 -49 49740867;-342772343093 -48 49740866;-5089784037795 -49 4\
    9740815;734740661315 -49 49740813;405624192033 -48 49740811;8415883073219 -51 49740810;7457604\
    194989 -51 49740807;3480610742359 -50 49740805;-666267591327 -50 49740804;-33763376186599 -51 \
    49740802;-11532309119137 -51 49740801;8211295038035 -50 49739247;-40195054019309 -51 49739183;\
    13591590416755 -49 49739181;-3046326839347 -51 49739119;79598081322985 -51 49739117;-138974330\
    2291 -50 49739116;-8055400232609 -51 49739115;-12825024256817 -51 49739087;55792552643053 -51 \
    49739085;-13310241191525 -50 49739083;-1211885483499 -47 49739082;-1951539138603 -49 49738991;\
    41118988220991 -51 49738989;-18140841772663 -50 49738988;-38068554123441 -51 49738987;20899832\
    28175 -49 49738986;-13962326047547 -51 49738984;-2188981118727 -51 49738983;-3839990009837 -5\
    1 49738927;27343147170081 -51 49738925;538600483455 -51 49738923;-2167056087433 -47 49738922;4\
    4829301058725 -51 49738919;-787119882701 -49 49738917;2856992590131 -51 49738895;314051489971\
    1 -51 49738893;34233602249229 -51 49738891;-4451669614461 -49 49738890;2183818240855 -47 49738\
    887;-15464078148401 -50 49738885;431817723431 -48 49738884;-1342136916329 -47 49738831;-377387\
    2509579 -49 49738829;-83676641149 -51 49738828;-21373149110295 -51 49738827;-28172300470693 -5\
    1 49738826;-1951322043151 -49 49738824;-13065601379171 -49 49738823;-10887449390151 -49 497388\
    21;-2706307288717 -51 49738820;5734295122357 -50 49738819;2163606500455 -50 49738818;157356529\
    90093 -50 49738767;6952939281631 -50 49738765;-1053491393423 -50 49738763;-21394213080701 -51 \
    49738762;11423797459297 -51 49738759;8772434461237 -50 49738757;4251814226211 -51 49738756;-12\
    648203045337 -50 49738754;17897473869061 -51 49738223;-34032422122121 -51 49738063;-1091641217\
    51679 -50 49738061;73793536134287 -48 49738058;2359647248023 -51 49737967;-16044028801133 -49 \
    49737965;-14575970674769 -48 49737964;-47807294910821 -51 49737963;-106716377636509 -51 497379\
    62;1046957935738845 -52 49737960;-7852608470491 -51 49737959;-10175649226789 -50 49737871;8140\
    3988564475 -51 49737869;-996917144855 -50 49737867;-117913282535509 -49 49737866;2519756946485\
    67 -50 49737863;-96307437369319 -51 49737861;876524374374021 -52 49737860;1916999381757 -49 49\
    737807;-187700355552917 -50 49737802;5667935511627 -51 49737800;-103090965963415 -51 49737799;\
    102366589335975 -50 49737796;523424261583397 -51 49737795;-24866314028493 -51 49737794;7182234\
    132429 -51 49733103;-9877197820219 -50 49732943;6193500266797 -48 49732941;65950198771415 -51 \
    49732938;-15676660958679 -50 49732879;35068430945229 -50 49732877;-771651866333 -47 49732876;1\
    1334486830961 -49 49732874;-21439244101653 -51 49732872;-997628040991 -50 49732847;72167151594\
    25 -51 49732845;-16358253708591 -51 49732844;16480886764379 -51 49732843;4055782793113 -50 497\
    32842;9631026570511 -51 49732840;-11041572181157 -51 49732839;43998579063019 -51 49732751;3002\
    552750959 -50 49732749;-18948581845255 -49 49732748;-24806038824941 -51 49732747;-136895872096\
    71 -51 49732746;-30812357700013 -50 49732744;1988846694467 -50 49732743;15331268516253 -51 497\
    32741;9919632603777 -50 49732740;-22075714294067 -51 49732687;2543849766529 -48 49732682;-1005\
    194273847 -51 49732680;-18523636464281 -51 49732679;9054032638887 -51 49732676;1906384381509 -\
    48 49732674;4958662619989 -51 49732623;16844528845489 -51 49732621;-22007003540753 -51 4973262\
    0;25809436292153 -50 49732619;17923201867437 -51 49732618;-41532511943821 -51 49732616;8035330\
    237709 -49 49732615;1680269650839 -48 49732613;18676507235277 -51 49732612;3397417872839 -48 4\
    9732610;2161081313751 -50 49732609;1862026707509 -51 49731055;-58136787564383 -51 49730991;102\
    800343987537 -51 49730989;8635834719941 -49 49730959;12894733773911 -51 49730957;743666015002\
    3 -47 49730956;-18251368749663 -51 49730927;20166243290079 -49 49730925;-40528967872099 -51 49\
    730924;-8055400232609 -51 49730923;-20636321780035 -50 49730895;177927410364965 -50 49730893;-\
    51780119812463 -51 49730892;-37715262487761 -51 49730891;13909350637739 -50 49730890;-11476944\
    301661 -51 49730831;78003304268101 -51 49730829;-39414496819885 -50 49730828;9584682410427 -5\
    1 49730827;40043539093127 -49 49730826;-5464155296463 -51 49730824;7644649309571 -51 49730799;\
    73143018146753 -51 49730797;-25327544204049 -50 49730796;-26243358632843 -51 49730795;32965372\
    585105 -51 49730794;-64853142882971 -51 49730792;-2188981118727 -51 49730791;659936727841 -45 \
    49730735;99403005608673 -51 49730733;444784811641711 -51 49730732;50150547258955 -51 49730731;\
    -75683873959087 -51 49730730;63947719108043 -50 49730728;14264716817255 -50 49730727;230791612\
    536129 -51 49730725;-44900249695749 -51 49730703;3163760222333 -51 49730701;53892357124055 -5\
    1 49730700;10736845349799 -51 49730699;-11731487075001 -50 49730698;-2606253371735 -51 4973069\
    6;20863918744971 -50 49730695;77133102146385 -49 49730693;17118184919593 -51 49730692;31892234\
    7207 -47 49730639;-27917784487843 -50 49730637;93596876830513 -51 49730636;-15874113300233 -5\
    1 49730635;4454459561323 -51 49730634;129496676201371 -51 49730632;21824976765717 -51 49730631;\
    -59252353826471 -51 49730629;11115665394465 -51 49730628;-13437433474171 -51 49730626;-314276\
    50915627 -50 49730575;31440791122325 -50 49730573;-132630206196997 -51 49730572;-1957049953643\
    1 -49 49730571;11814654623859 -51 49730570;-40893584377561 -50 49730568;16390153619059 -50 497\
    30567;106015377956177 -50 49730565;49272221257329 -51 49730564;26958479845223 -49 49730562;672\
    696130989 -51 49730031;-317618791397699 -51 49729871;1019010476255041 -51 49729869;18241846068\
    9263 -51 49729866;-40885623232887 -49 49729807;-588884237381905 -51 49729805;-245840501880641 \
    -50 49729804;-290521609571997 -51 49729802;254336272275085 -51 49729800;-17117090656015 -50 49\
    729775;62985459399333 -50 49729773;-189389296504081 -50 49729772;-56505921856757 -51 49729771;\
    264095577732489 -51 49729770;850582336217895 -51 49729768;-7852608470491 -51 49729767;-4595985\
    2912745 -49 49729679;-654259041322167 -51 49729677;-39491397507369 -49 49729676;11287689762815\
    7 -51 49729675;-559936832960665 -51 49729674;323341312617879 -49 49729672;338684513228345 -51 \
    49729671;31336617032835 -49 49729669;366010186521121 -51 49729668;37703233430499 -51 49729615;\
    -291604300367629 -49 49729610;-284487086725143 -51 49729608;-61763027758903 -51 49729607;59854\
    219696985 -49 49729604;4659304392255 -50 49729602;-936868935413 -46 49728847;34122460608041 -5\
    1 49728845;63029371292105 -51 49728842;795736853959 -49 49728751;59485707930509 -51 49728749;5\
    69625355241 -51 49728748;-27181108438619 -51 49728747;10099963357299 -49 49728746;-33088499740\
    29 -51 49728744;-21439244101653 -51 49728743;3431096984395 -49 49728655;-13342253284521 -51 49\
    728653;-11727094877337 -49 49728651;-5398102860455 -49 49728650;-6618842554055 -48 49728647;21\
    198922368425 -51 49728527;-5418577428999 -51 49728525;-5780482079925 -50 49728523;475365939710\
    9 -50 49728522;-8424397593987 -50 49728519;-31513967945013 -50 49726895;112733456374829 -51 49\
    726893;-106699448507377 -51 49726831;2934092649671 -47 49726829;-456791465675145 -51 49726828;\
    -173036713082129 -51 49726827;-20521130096367 -51 49726799;55091608085963 -51 49726797;1295582\
    37258165 -51 49726795;23604434505731 -50 49726794;-22847111772091 -49 49726703;-1043944037593\
    3 -48 49726701;-145296637464517 -50 49726700;-50597411313567 -51 49726699;184779596044913 -51 \
    49726698;-1590338026107 -46 49726696;-5464155296463 -51 49726695;-44895968281 -46 49726639;-26\
    579121292207 -48 49726637;-234676396825429 -50 49726635;-47001916271781 -50 49726634;-29956040\
    8817905 -51 49726631;-65587160205685 -51 49726629;-60546977574351 -51 49726607;12612714015145 \
    -49 49726605;615969751127 -46 49726603;45386252978971 -50 49726602;-32670187882005 -49 4972659\
    9;-385375575873601 -51 49726597;6425446316895 -50 49726596;-30032075234389 -50 49726479;-13768\
    7783116463 -51 49726477;-232610525869271 -50 49726475;2075554231535 -47 49726474;-604306589763\
    01 -51 49726471;-17996263693055 -49 49726469;-173960287598981 -51 49726468;175151799223 -50 49\
    725775;60671585875173 -51 49725773;393164630457185 -50 49725770;-224157654646225 -51 49725679;\
    716357564099569 -51 49725677;965129401339387 -51 49725676;124232597151011 -50 49725675;2357258\
    43125979 -50 49725674;982727218562669 -52 49725672;-913460211459293 -51 49725671;-138660889991\
    85 -51 49725583;-342560329182999 -51 49725581;-1331394896886723 -51 49725579;-562697934329655 \
    -51 49725578;-988431703689881 -51 49725575;-40861169323065 -51 49725573;-145648883997885 -50 4\
    9725572;35845148644349 -51 49282543;-2151634643017 -48 49282351;7627992858989 -49 49282349;156\
    8874366045 -47 49282287;-14582581428801 -51 49282285;18571075187 -49 49282284;149207053212039 \
    -52 49282283;866036541271 -50 49282223;-870102457641 -50 49282217;-21091420491575 -51 49282215;\
    60515184276811 -52 49282213;7499090478465 -50 49282191;-1608599252263 -49 49282185;8638635727\
    367 -51 49282183;-7620613539993 -51 49282181;47024598040673 -52 49282180;9962747507071 -51 492\
    82127;5979740412889 -51 49282121;4282639885825 -50 49282120;-4548096819861 -50 49282119;-71649\
    89671421 -51 49282117;25993315671247 -51 49282116;5971144154991 -51 49282115;68058971591661 -5\
    1 49282114;3975196161151 -50 49282063;12633287903591 -51 49282061;38515628125049 -51 49282059;\
    -4415710036205 -50 49282053;6166110493277 -51 49282052;-1190962945597 -50 49282050;82835440652\
    767 -52 49282049;5690544668841 -51 49280495;13531683399417 -51 49280431;17698372250231 -51 492\
    80367;-8342596600165 -51 49280303;-1117776709951 -49 49280301;-9370769143193 -51 49280299;6065\
    83016069 -51 49280239;39444243943633 -51 49280237;-6167385431353 -51 49280236;13453548708623 -\
    50 49280235;9915437740397 -51 49280175;-7317462797157 -51 49280173;-951295852889 -48 49280171;\
    9243260067589 -51 49280169;-63117319489447 -51 49280167;14952444210355 -51 49280165;1003614659\
    0995 -51 49280143;19655646783207 -51 49280141;14546478415291 -51 49280139;1196484521437 -47 49\
    280137;12993446441751 -51 49280135;-22306392549633 -51 49280133;2125722535777 -51 49280132;339\
    82554167469 -51 49280079;-12295668721045 -50 49280077;-70409954577 -43 49280076;7919784699541 \
    -50 49280075;-4375869963875 -49 49280073;28740847426123 -50 49280072;2704071401499 -48 4928007\
    1;-14041307752631 -51 49280069;32372301850213 -51 49280068;8602605191913 -51 49280067;-2701973\
    00873 -51 49280066;12737397286331 -51 49280015;26834282746699 -51 49280013;3233527997209 -50 4\
    9280011;-13147606842777 -50 49280005;1037178448009 -49 49280004;24879196340789 -50 49280002;90\
    433416110953 -52 49279471;1591454168257 -48 49279279;12949118437357 -49 49279277;-52607978515\
    3 -51 49279215;2771368774139 -48 49279213;-28183650201543 -49 49279212;344729291666975 -52 492\
    79211;-982631672969 -49 49279151;-20055936783407 -50 49279145;-61882446848217 -51 49279143;166\
    24215026935 -49 49279141;-7112284432237 -50 49279119;-1120217142719 -49 49279113;136753863811\
    9 -50 49279111;7452691996065 -51 49279109;72270975046069 -52 49279108;-7470996094709 -51 49279\
    055;54949490050081 -51 49279049;13479247600933 -49 49279048;38100615339735 -51 49279047;-92911\
    460187249 -51 49279045;22328856905785 -51 49279044;35187723616323 -51 49279043;20278330378413\
    1 -52 49279042;49970468546471 -51 49274351;2785922944723 -51 49274159;92866200398269 -52 49274\
    157;-6514600595815 -50 49274127;-4747228469753 -51 49274125;41078809523545 -51 49274124;141450\
    32354903 -51 49274095;-1214095415349 -49 49274093;176813949017 -51 49274092;11033078888527 -4\
    9 49274091;6653245566885 -49 49274031;5982823287217 -51 49274025;-15201877502703 -51 49274024;\
    2256246953851 -48 49274023;98358313638489 -52 49274021;-7607093972987 -51 49273999;-2902196201\
    423 -51 49273993;-13920241766261 -51 49273992;9152909924317 -51 49273991;10089505224821 -51 49\
    273989;39876786084029 -51 49273988;1132025364237 -49 49273935;-6396564335235 -49 49273929;9308\
    03083407 -47 49273928;-29482556267587 -51 49273927;-3580118960001 -49 49273925;-4396627526367 \
    -51 49273924;61626941545657 -51 49273922;-17406205269823 -51 49273871;3838284533317 -51 492738\
    69;9194082082771 -51 49273868;-6434237446511 -51 49273867;343402245729 -51 49273861;2734950866\
    6077 -51 49273860;75706656161 -46 49273858;33932130105425 -51 49273857;4520579670207 -49 49272\
    303;-3834881598903 -48 49272239;1738658307181 -49 49272237;-4853357154391 -50 49272207;-155590\
    08392985 -51 49272205;26689410999417 -49 49272204;195277327901 -46 49272175;1944997582153 -48 \
    49272173"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 4135).take 332) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows).drop 39).take 332 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.one 39 332 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 4156).take 343) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows).drop 60).take 343 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 60
    343 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 675
    (certificateNumeral% "392806483325628109721125035585004183737326512732754976220019342373463\
    7325339925830293648853399970254813816394730398093111119612784232008650070084868111069742\
    5052476876605327118037660483352980676201967435433882150570652075121898602426955657860173\
    30200462239547485590613123274384684342031271330456829083080021")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 4135).take 332)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 4156).take 343) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice014
end
end

/- ENReplay.Coefficients.Merge05Part0029Slice015 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6265802592297 -50 49272172;-5815915249071\
    3 -51 49272111;6110121100125 -49 49272109;8559780699013 -50 49272108;-6365890696375 -48 492721\
    07;4788749915643 -48 49272079;-114194434147749 -51 49272077;37785099111781 -51 49272076;666139\
    8510605 -50 49272075;7512718614139 -50 49272047;328172206585 -46 49272045;-13260383014749 -51 \
    49272044;15510714389923 -50 49272043;-1134118642951 -47 49272015;-21932549386179 -51 49272013;\
    11894005097503 -51 49272012;-1359914229663 -50 49272011;2837406139255 -48 49271983;52536475695\
    199 -51 49271981;42405704174805 -49 49271980;5175766204537 -51 49271979;-23117818040653 -51 49\
    271977;122033474205973 -51 49271976;22693541792203 -51 49271975;33662791054695 -51 49271974;68\
    837575100055 -50 49271973;-48529267177251 -51 49271951;3760772095755 -49 49271949;678210590270\
    39 -51 49271948;-4174468549211 -48 49271947;11048579938575 -51 49271945;46852705033093 -51 492\
    71944;4667854184413 -50 49271943;8840991904437 -50 49271942;2352321061061 -46 49271941;6860251\
    4982991 -51 49271940;5246254743775 -51 49271887;-30598075785129 -51 49271885;-14521755753365 -\
    51 49271884;-6696358471267 -51 49271883;-560723347215 -45 49271881;1770483935927 -47 49271880;\
    9032835377521 -50 49271879;5387987636233 -51 49271878;-7538562362475 -49 49271877;191410103051\
    03 -51 49271876;-20548912264025 -51 49271874;4140323767965 -50 49271823;13088344194749 -49 492\
    71821;-25226137181829 -50 49271820;356945181709 -48 49271819;-18660615629671 -49 49271813;2974\
    7162562993 -51 49271812;55715114609523 -51 49271810;199736861195077 -52 49271279;-761395003757\
    7 -47 49271087;110936619989947 -51 49271085;-2838276742375 -49 49271081;-8715014304121 -50 492\
    71055;59008300096523 -50 49271053;-11620273307639 -48 49271052;-78969888166761 -50 49271049;-7\
    803915551475 -47 49271048;21968035864059 -49 49271023;17777976450187 -51 49271021;334275344204\
    63 -51 49271020;85876063809677 -51 49271019;7036771402815 -50 49271017;8526496033777 -49 49271\
    016;5775610653679 -51 49270991;-7419860279815 -49 49270985;-22353579852927 -49 49270984;179520\
    2949411 -48 49270983;16004575212847 -50 49270959;36685302434951 -50 49270953;-56412215387275 -\
    48 49270952;-840305550223 -50 49270951;-21633686278025 -49 49270950;-213138760159993 -52 49270\
    949;-43430741883147 -51 49270927;87466963116145 -50 49270921;-1405245279927 -45 49270920;32613\
    03206749 -48 49270919;-2107082475011 -51 49270918;-129396330022057 -51 49270917;24445131076403\
    5 -52 49270916;35852475482443 -51 49270863;-25367938174061 -50 49270857;-27460939773369 -49 49\
    270856;37305320322367 -50 49270855;-17574705605093 -51 49270854;53632223167411 -51 49270853;31\
    708120716159 -51 49270852;130672328423411 -52 49270850;19809294045055 -51 49268143;-2896664301\
    641 -50 49268141;-2330915176145 -48 49268079;-4663368372181 -49 49268077;-112749470234961 -51 \
    49268076;-3169928506529 -50 49268075;1170241009943 -48 49268015;-1375922942573 -50 49268013;10\
    5371876773 -49 49268011;-13452963460273 -50 49267951;12199448098839 -51 49267949;-117203298213\
    255 -51 49267948;-37527557976623 -51 49267947;6029688356407 -50 49267919;1726753669097 -50 492\
    67917;32857137874623 -51 49267915;-17076184266561 -51 49267887;-39889773744281 -50 49267885;-3\
    62628781672695 -51 49267883;9011283614029 -51 49267881;-34427928728869 -51 49267879;-351256419\
    22049 -51 49267878;-1427513230309 -50 49267877;-145679755417 -44 49267855;4332533237759 -51 49\
    267853;2878467254561 -48 49267851;492136851407 -51 49267849;-3224275247489 -50 49267847;519389\
    03799 -44 49267846;-36741686313003 -49 49267845;17901282706863 -50 49267844;9043534612443 -51 \
    49267727;-10394781798549 -50 49267725;45987375089605 -51 49267723;28509546251867 -51 49267717;\
    -8497522342359 -50 49267716;29863175596411 -50 49266991;147690951983015 -51 49266989;149570191\
    94847 -49 49266985;92039743227745 -51 49266927;697811615069327 -51 49266925;183159228979849 -5\
    0 49266924;191323027105273 -51 49266923;329634239998241 -51 49266921;628855600513273 -51 49266\
    920;329229941634373 -51 49266919;29312621182227 -51 49266895;1799097619443 -47 49266889;310061\
    82210215 -48 49266887;14875932201897 -50 49266863;-11418192268891 -48 49266857;-22304878033094\
    5 -51 49266855;11819707979213 -51 49266854;175275771957753 -51 49266853;9583442303403 -49 4926\
    6831;57938870440339 -50 49266825;456443751797641 -51 49266823;8857246666429 -50 49266822;58186\
    386265295 -51 49266821;51147984961647 -50 49266820;-39645947829805 -51 49264047;1698258216007\
    7 -50 49264045;-12891158997681 -51 49263983;34374746793665 -50 49263981;4328717815109 -50 4926\
    3980;1499499145151 -49 49263979;-7734996418343 -51 49263919;-880508823665 -49 49263917;4940035\
    7136515 -51 49263915;213637895731 -51 49263855;-6847526361125 -50 49263853;1526865864139 -48 4\
    9263852;-2043144768799 -50 49263851;3556473617439 -50 49263823;2254537740725 -51 49263821;1639\
    0576991379 -51 49263819;-10266792663943 -50 49263791;94223613369829 -51 49263789;441805915902\
    7 -50 49263787;60479417496345 -51 49263785;405577981687 -46 49263783;13956845893973 -51 492637\
    82;1353239666035 -50 49263781;3970226102609 -49 49263695;84333216005087 -51 49263693;180231012\
    81397 -51 49263692;8603114733061 -49 49263691;12311985447157 -50 49263689;1148716031359 -49 49\
    263688;1135289998371 -51 49263687;-3603545654701 -51 49263686;15313665970021 -49 49263685;-247\
    3193512427 -50 49263683;5064243239461 -48 49263682;18733145016903 -51 49263631;-2188543123159\
    9 -51 49263629;-22653560456881 -51 49263627;-31143733333035 -51 49263621;-11796477906607 -50 4\
    9263618;59887876563003 -51 49262895;-12822783516133 -49 49262893;-27328362202583 -49 49262889;\
    10530403398783 -50 49262831;-25079503976783 -49 49262829;-704974378597 -47 49262828;-543326915\
    7813 -51 49262827;-38833256970893 -51 49262825;1207107756623 -49 49262824;26444879126105 -51 4\
    9262823;27360501167415 -51 49262799;-2554466870993 -47 49262793;-3278515199327 -50 49262791;28\
    569974583551 -51 49262767;-103211204029267 -51 49262761;-36737698117095 -51 49262759;-69001000\
    70237 -50 49262758;-93556615135011 -51 49262757;384264732345 -51 49262671;-90662926763633 -51 \
    49262665;-10275673232651 -50 49262664;-1168105326131 -48 49262663;-38192262879099 -51 49262662;\
    -24576315546761 -50 49262661;-1247549008007 -49 49262659;-5459434774771 -50 49262658;35845148\
    644349 -51 49217007;-2151634643017 -48 49216815;7627992858989 -49 49216813;1568874366045 -47 4\
    9216751;-14582581428801 -51 49216749;18571075187 -49 49216748;149207053212039 -52 49216747;866\
    036541271 -50 49216687;-870102457641 -50 49216681;-21091420491575 -51 49216679;60515184276811 \
    -52 49216677;7499090478465 -50 49216655;-1608599252263 -49 49216649;8638635727367 -51 49216647;\
    -7620613539993 -51 49216645;47024598040673 -52 49216644;9962747507071 -51 49216591;5979740412\
    889 -51 49216585;4282639885825 -50 49216584;-4548096819861 -50 49216583;-7164989671421 -51 492\
    16581;25993315671247 -51 49216580;5971144154991 -51 49216579;68058971591661 -51 49216578;39751\
    96161151 -50 49216527;12633287903591 -51 49216525;38515628125049 -51 49216523;-4415710036205 -\
    50 49216517;6166110493277 -51 49216516;-1190962945597 -50 49216514;82835440652767 -52 49216513;\
    5690544668841 -51 49214959;13531683399417 -51 49214895;17698372250231 -51 49214831;-834259660\
    0165 -51 49214767;-1117776709951 -49 49214765;-9370769143193 -51 49214763;606583016069 -51 492\
    14703;39444243943633 -51 49214701;-6167385431353 -51 49214700;13453548708623 -50 49214699;9915\
    437740397 -51 49214639;-7317462797157 -51 49214637;-951295852889 -48 49214635;9243260067589 -5\
    1 49214633;-63117319489447 -51 49214631;14952444210355 -51 49214629;10036146590995 -51 4921460\
    7;19655646783207 -51 49214605;14546478415291 -51 49214603;1196484521437 -47 49214601;129934464\
    41751 -51 49214599;-22306392549633 -51 49214597;2125722535777 -51 49214596;33982554167469 -51 \
    49214543;-12295668721045 -50 49214541;-70409954577 -43 49214540;7919784699541 -50 49214539;-43\
    75869963875 -49 49214537;28740847426123 -50 49214536;2704071401499 -48 49214535;-1404130775263\
    1 -51 49214533;32372301850213 -51 49214532;8602605191913 -51 49214531;-270197300873 -51 492145\
    30;12737397286331 -51 49214479;26834282746699 -51 49214477;3233527997209 -50 49214475;-1314760\
    6842777 -50 49214469;1037178448009 -49 49214468;24879196340789 -50 49214466;90433416110953 -5\
    2 49213935;3429236135731561163563 -77 49213743;70924544797117901568966040597 -103 49213741;209\
    0820914167484724377749891399 -104 49213737;-188891607421943189183 -75 49213679;101357381136625\
    224066310420411 -100 49213677;-1257657507965947296652096528261 -103 49213676;14353053768298943\
    090003 -77 49213675;-288580318932664749733379925289 -103 49213673;2228867287188082296756663745\
    175 -104 49213672;2521184956128219956329 -77 49213671;263306174161863717559 -76 49213615;-3867\
    15484059311079675615317673 -102 49213609;-833636428039830389901235004267 -103 49213607;1634935\
    91340154578549254334135 -101 49213605;-285181020298320740135 -75 49213583;-8104294021539367583\
    57639549843 -103 49213577;-131166529757820004825129375793 -103 49213575;-132705284085898073644\
    749809817 -101 49213573;2415901857988216533842116980709 -104 49213572;-1703368315651241679547 \
    -77 49213519;-33671012191344969102664297609 -102 49213513;-244521945347177203498059990899 -10\
    1 49213512;-133470949284253090547 -76 49213511;601775009358214437510554625927 -103 49213509;-1\
    74739027950147398546155855913 -102 49213508;161164495735435610064360944923 -101 49213507;19139\
    15024148640725923 -75 49213506;49970468546471 -51 49208815;2785922944723 -51 49208623;92866200\
    398269 -52 49208621;-6514600595815 -50 49208591;-4747228469753 -51 49208589;41078809523545 -5\
    1 49208588;14145032354903 -51 49208559;-1214095415349 -49 49208557;176813949017 -51 49208556;1\
    1033078888527 -49 49208555;6653245566885 -49 49208495;5982823287217 -51 49208489;-152018775027\
    03 -51 49208488;2256246953851 -48 49208487;98358313638489 -52 49208485;-7607093972987 -51 4920\
    8463;-2902196201423 -51 49208457;-13920241766261 -51 49208456;9152909924317 -51 49208455;10089\
    505224821 -51 49208453;39876786084029 -51 49208452;1132025364237 -49 49208399;-6396564335235 -\
    49 49208393;930803083407 -47 49208392;-29482556267587 -51 49208391;-3580118960001 -49 49208389;\
    -4396627526367 -51 49208388;61626941545657 -51 49208386;-17406205269823 -51 49208335;38382845\
    33317 -51 49208333;9194082082771 -51 49208332;-6434237446511 -51 49208331;343402245729 -51 492\
    08325;27349508666077 -51 49208324;75706656161 -46 49208322;33932130105425 -51 49208321;4520579\
    670207 -49 49206767;-9605832194707 -50 49206703;29966134982797 -50 49206701;17549375852205 -5\
    0 49206671;-36839753772193 -50 49206669;75295220861433 -49 49206668;195277327901 -46 49206639;\
    18147453702831 -51 49206637;126255970328945 -51 49206636;-66682580676041 -51 49206575;43115894\
    469017 -50 49206573;-21076483263675 -49 49206572;-21781029238927 -51 49206571;9066261791027 -5\
    1 49206543;-30487624416951 -50 49206541;8533579577369 -51 49206540;-4871578916673 -51 49206539;\
    12142095757351 -51 49206537;7603457441829 -51 49206536;7512718614139 -50 49206511;98106516235\
    33 -51 49206509;-21414250740145 -51 49206508;15510714389923 -50 49206507;-2681119834083 -50 49\
    206505;10962469110575 -51 49206504;977640606891 -51 49206447;52803307283967 -51 49206445;33432\
    7738487315 -51 49206444;40409188284941 -51 49206443;-31054941807741 -50 49206441;1127896940278\
    65 -51 49206440;12920911140525 -50 49206439;8624508593937 -47 49206437;-47881090558415 -51 492\
    06415;44831945536311 -50 49206413;19159293371253 -49 49206412;-2308058271671 -48 49206411;-410\
    24015566409 -51 49206409;20801631437175 -51 49206408;-241496764267 -49 49206407;-4599583941774\
    5 -50 49206405;7632783669319 -49 49206404;5246254743775 -51 49206351;-5143558080927 -50 492063\
    49;-4136911231019 -48 49206348;-6696358471267 -51 49206347;-4614737601353 -51 49206345;4281767\
    5622567 -51 49206344;9032835377521 -50 49206343;-76115397960307 -51 49206341;-21329075191245 -\
    51 49206340;-20548912264025 -51 49206338;-1294606183795 -48 49206287;14176345633453 -51 492062\
    85;33733096353585 -50 49206284;6393852514127 -50 49206283;-595626770845 -48 49206281;-93600422\
    21657 -50 49206280;2431444667739 -51 49206279;84112391439477 -51 49206277;12342881349789 -50 4\
    9206276;26657470736425 -50 49206274;-5285710642457 -49 49206272;199736861195077 -52 49205743;-\
    4722366458341670984019 -75 49205551;17734010758722471554453 -77 49205549;-17374442751715904956\
    345 -77 49205545;49038933217559 -51 49205519;1446227605772319434449 -73 49205517;-122084155015\
    801 -50 49205516;-2521004326889860778231 -74 49205513;56538521910029 -50 49205512;608737067186\
    5918999681 -77 49205487;-3021459101388742820889 -74 49205485;-838085386123038002583 -75 492054\
    84;4180421434018301237069 -77 49205483;-4086150354863260440929 -76 49205481;709055915607982196\
    7 -73 49205480;1036285748024850003351 -77 49205479;-1055041806305904957605 -77 49205423;892183\
    6411319505689437 -76 49205417;-16819669987395061865301 -77 49205416;-1782508163431054482123 -7\
    5 49205415;-24458740546669864202505 -77 49205413;133400666831859152745 -75 49205391;-476640604\
    9515861051509 -76 49205385;-11811745504243358464645 -77 49205384;-9946604085202315909793 -77 4\
    9205383;-4290305965428016524677 -77 49205381;3343724051654276561587 -77 49205380;-602937981272\
    715685737 -75 49205327;1452144003366437558095 -73 49205321;-5108737463608260723541 -76 4920532\
    0;663949293818449271305 -74 49205319;6251632894332240226093 -77 49205317;166176369071793269786\
    5 -74 49205316;-234685149626204724539 -74 49205314;-22758199948799 -51 49202607;2708241387833 \
    -51 49202605;-46193970342587 -51 49202543;-241546072061441 -51 49202541;-231952835667645 -51 4\
    9202540;-23492634004227 -50 49202539;809191932343 -46 49202479;-4921335984649 -49 49202477;246\
    673041227287 -51 49202475;-44279180598893 -51 49202415;-46548151511515 -50 49202413;-442179080\
    30409 -49 49202412;-141555009713655 -51 49202411;15119107718543 -50 49202409;-8484689851195 -5\
    1 49202408;20236028587061 -51 49202407;-14102155301489 -50 49202351;99485479462129 -51 4920234\
    9;-568711254038553 -51 49202347;-31763590445861 -50 49202345;81573949565523 -51 49202343;81452\
    713737015 -51 49202341;9316782443 -49 49202319;16414149584073 -51 49202317;21118863891809 -51 \
    49202315;40033154351545 -51 49202313;-7888102077115 -49 49202311;-1733092442961 -51 49202309;1\
    613107881475 -50 49202308;-556534636619 -48 49202191;-8009159626585 -51 49202189;650990156957 \
    -48 49202187;29434536149181 -51 49202185;102765243672751 -51 49202183;1775971590757 -51 492021\
    81;-20253952033095 -51 49202180;48770618431553 -51 49202176;84585890145555 -51 49201455;-23439\
    837340823 -51 49201453;166487524681045 -51 49201449;45884164482109 -50 49201391;3829813248277\
    1 -50 49201389;53584221686457 -49 49201388;19228945939567 -49 49201387;68650898387791 -51 4920\
    1385;-21295274099125 -50 49201384;-125667543142203 -50 49201383;173824218922403 -51 49201327;3\
    06842692550417 -51 49201321;827600804154799 -51 49201319;24256871749641 -49 49201317;-41190682\
    836601 -51 49201295;40453740659907 -49 49201289;33605302773385 -51 49201287;-24374880412865 -5\
    1 49201285;-178868148763523 -51 49201284;-27984569786891 -51 49198511;183376971639933 -51 4919\
    8509;-175436796689 -49 49198447;196726936825283 -51 49198445;132614433293845 -52 49198444"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 4467).take 305) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows).drop 371).take 305 := by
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
    (PrefixCheckMain.two 371 305 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 4499).take 346) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows).drop 403).take 346 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 403 346
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 651
    (certificateNumeral% "116865032316635346282076573997137872156531267805984126430702120912358\
    9647854021899177258766155558199323262795075789425677849897472678016120037344368107444714\
    6752313959176040198221884311450445851833779348237458690310609265819658398255721505812056\
    1345974277832202893783539151975692487981418877242207241415337")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 4467).take 305)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 4499).take 346) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5228550792187 -49 49198443;-473333158726\
    3 -50 49198383;6437922598943 -49 49198381;86357767123197 -51 49198379;38940367263861 -50 49198\
    377;5116350187691 -51 49198319;-64042171340995 -51 49198317;-18228035090221 -50 49198316;-6199\
    556526167 -49 49198315;-7365946188455 -51 49198313;102980466899575 -52 49198312;-709152948651\
    9 -50 49198255;19171521017183 -48 49198253;13749618670829 -49 49198251;44067420725719 -51 4919\
    8249;-12260266203119 -51 49198247;31170522378341 -50 49198245;13472287635177 -51 49198159;3724\
    1969680419 -49 49198157;2590469090691 -49 49198156;-56761863914163 -51 49198155;5975830039528\
    5 -51 49198153;-18945490412673 -51 49198152;-33036578697271 -51 49198151;55440203827699 -51 49\
    198149;136962997418905 -52 49198147;-3270768038107 -47 49198146;16608275747079 -51 49198095;-3\
    7452678898011 -50 49198093;12693660729135 -50 49198091;56792942510161 -51 49198089;60062663582\
    63 -49 49198087;28933454238897 -51 49198085;29493081798031 -51 49198082;118023050246517 -52 49\
    198080;94385572787131 -51 49197359;-38442231970887 -51 49197357;121763294515665 -51 49197353;1\
    503390476913 -48 49197295;-151226364827355 -50 49197293;83413224883913 -50 49197292;-188685546\
    645041 -51 49197291;-41875805190703 -50 49197289;1001818525919 -49 49197288;-202438739450713 -\
    51 49197287;24735086865703 -49 49197231;-199762250931691 -51 49197225;-341619282267791 -51 491\
    97223;-141491134169707 -51 49197221;35043292978101 -50 49197135;-368992915149719 -51 49197129;\
    29111713828051 -48 49197128;-93867204603321 -49 49197127;-277493328255383 -51 49197125;6484530\
    631157 -50 49197123;-101399929692393 -51 49197122;-2026286084319 -49 46136751;4208466250393 -4\
    9 46136749;32704114215853 -51 46136685;67110631041335 -51 46136493;-1309968026099 -47 46136491;\
    -33663554548291 -51 46136490;-160543667561 -45 46136485;-26406317686351 -51 46136431;-3660443\
    7981409 -51 46136429;-11811036355203 -50 46136427;-71967692922223 -51 46136426;-2187522405895\
    7 -51 46136425;-27673055089737 -50 46136424;-26627654847625 -51 46136421;-17273370901843 -51 4\
    6136420;4595587033667 -50 46136419;5927565633239 -49 46136367;-1719181276887 -50 46136365;-401\
    30456174021 -51 46136363;-22035953814663 -51 46136362;14900886847605 -50 46136361;-29359847240\
    403 -51 46136360;-2526882281285 -50 46136359;-15947733275081 -51 46136358;43800616912923 -51 4\
    6136357;3201114748525 -51 46136356;-32589717886557 -50 46136355;-7702767027215 -51 46136354;-1\
    0387631424187 -50 46136353;8585245862729 -51 46136333;-2941843812039 -51 46136331;-11974913772\
    097 -51 46136325;-568980249475 -47 46136323;-14355609704939 -51 46136321;-56101775373 -49 4613\
    5727;-13106972913835 -51 46135725;-1370438305169 -49 46135661;5522344434877 -48 46135469;-5894\
    8245248283 -51 46135467;-18046154726259 -50 46135466;7036933279347 -51 46135461;-4204373943980\
    5 -50 46135407;-79727319737389 -51 46135405;-3429893438263 -51 46135403;50821545642599 -51 461\
    35402;2140026773719 -50 46135401;35903406758421 -51 46135400;15144192564421 -50 46135397;-1342\
    9185992325 -51 46135396;-5112202262091 -49 46135395;14992503653541 -51 46135343;-1087642126901\
    9 -51 46135341;10871206608541 -51 46135339;5336180779109 -47 46135338;91978819187901 -51 46135\
    337;-2234554913993 -46 46135336;-14029068144881 -51 46135335;-8940563285779 -49 46135334;28073\
    258224993 -50 46135333;71011132042855 -51 46135332;31791220801635 -51 46135331;13077142401417 \
    -50 46135330;-4261410038011 -49 46135329;8643560243643 -51 46005743;-57568972169081 -51 460056\
    79;-1511620219405 -51 46005677;30689161107323 -51 46005615;1813753138891 -47 46005613;-5064861\
    4985295 -51 46005583;-30375707793843 -51 46005581;-1549513969689 -50 46005579;9117628413529 -5\
    1 46005578;-33733481615489 -51 46005551;19982817430547 -51 46005549;23952635398955 -51 4600554\
    7;72770037296027 -51 46005546;24292087289831 -51 46005545;-16031931862151 -50 46005519;-260287\
    88777493 -51 46005517;-5206185289247 -51 46005515;39943046471443 -50 46005514;-9025326638845 -\
    51 46005513;-14069054898237 -51 46005512;3040402452903 -48 46005455;137552210805 -51 46005453;\
    -3075118877303 -50 46005451;-24325840764739 -51 46005450;-3922720399881 -49 46005449;-13880147\
    451591 -51 46005448;-1644949875235 -49 46005446;-10702283197703 -50 46005423;20811939364559 -5\
    0 46005421;-22098202059975 -50 46005419;-5359747112433 -49 46005418;1096317827519 -49 46005417;\
    -9782436942243 -51 46005416;-15006600765097 -51 46005414;-10477186863983 -51 46005413;2678601\
    3008635 -51 46005391;-1799140289493 -51 46005389;15817241072387 -51 46005387;-3071621600999 -4\
    6 46005386;-1311388692995 -46 46005385;-25685729506177 -49 46005384;-11456555369351 -50 460053\
    82;-1603106823899 -51 46005381;878929765579 -50 46005380;5666665178521 -50 46005359;-958011670\
    36873 -51 46005357;14080566782533 -51 46005355;-44239609352327 -51 46005354;-6344365267 -43 46\
    005353;-10392621979213 -48 46005352;-18986112180863 -51 46005350;-4458387664485 -48 46005349;-\
    1867730597319 -49 46005348;5884867375959 -50 46005347;41914272926297 -51 46005327;-33847009553\
    81 -50 46005325;-6384985211125 -48 46005323;-1545403208797 -47 46005322;-13793764143121 -50 46\
    005321;18148969615315 -51 46005320;-2436367159777 -50 46005318;-8594710808483 -51 46005317;-13\
    087637886005 -51 46005316;-18458399770621 -51 46005315;-21665549449267 -51 46005314;9458173801\
    81 -51 46005295;71020378679 -43 46005293;-9927252955947 -49 46005291;-28066838451929 -50 46005\
    290;50717253809 -48 46005289;-9624086404683 -51 46005288;-8767161463095 -50 46005286;682195465\
    26397 -51 46005285;-133137291723 -51 46005284;-34072219392229 -51 46005283;-7611157932301 -49 \
    46005282;-10387631424187 -50 46005281;-10049368420393 -49 46005263;-16554133126887 -51 4600526\
    1;-5896875350611 -49 46005259;-9116167743321 -50 46005258;-6067923738249 -51 46005257;72087393\
    77701 -50 46005256;1673097608573 -49 46005254;-7753177861699 -51 46005253;15545426002389 -50 4\
    6005252;-14419756888149 -50 46005251;-253810946959 -46 46005250;18069971662539 -51 46005249;38\
    880844255825 -51 46004719;-1666238622379 -47 46004655;-14026175210525 -50 46004653;19559082223\
    859 -51 46004591;1494235183083 -50 46004589;-136989545413 -44 46004559;-37883013987503 -51 460\
    04557;-39205203212217 -50 46004555;37802950108653 -49 46004554;-47516928686439 -50 46004527;23\
    64669934567 -46 46004525;-53086306083771 -51 46004523;32088301058719 -51 46004522;436038224423\
    55 -51 46004521;-41954602154703 -50 46004495;-3541495057673 -47 46004493;30995520138503 -51 46\
    004491;106562672365663 -51 46004490;37847497715003 -50 46004489;-46870284648353 -51 46004488;6\
    525669167629 -51 46004431;-3092663335191 -49 46004429;34847007107 -49 46004427;14781400070131 \
    -48 46004426;137511288608675 -51 46004425;-15546946487079 -50 46004424;-734945191145 -51 46004\
    422;241646123911089 -51 46004399;-41434414149259 -50 46004397;-119304088880637 -51 46004395;-7\
    0942836284485 -51 46004394;-6008634048125 -51 46004393;-118342324134715 -51 46004392;-56308575\
    046419 -51 46004390;12562604435615 -50 46004389;125927947177029 -50 46004367;67480949215285 -5\
    1 46004365;-28678835369655 -49 46004363;140007817985533 -51 46004362;-28373528429599 -51 46004\
    361;-140950875630967 -51 46004360;-7280767477065 -49 46004358;-506181429639 -50 46004357;-1415\
    1048998765 -50 46004356;22458568867043 -51 46004335;39638858104317 -51 46004333;1404679851509\
    5 -51 46004331;-58902683836527 -50 46004330;-4400315319599 -51 46004329;61161331009743 -50 460\
    04328;-18276550017567 -50 46004326;16586967507041 -51 46004325;-38249111004641 -51 46004324;-5\
    79370891339 -48 46004323;96982185450071 -51 46004303;-17754593828979 -51 46004301;-45588102379\
    705 -51 46004299;-6539966277141 -48 46004298;-32237108228887 -51 46004297;24380468712323 -50 4\
    6004296;-6889673391675 -48 46004294;39682729544061 -51 46004293;11299871782859 -50 46004292;58\
    601197924181 -51 46004291;9141284181997 -49 46004290;-18134657040767 -50 46004271;-32641502988\
    51 -51 46004269;12861551883357 -51 46004267;-54986281243273 -50 46004266;16687312800731 -49 46\
    004265;25925145936771 -50 46004264;-36657457448315 -51 46004262;4905060083135 -50 46004261;137\
    22288558183 -51 46004260;37345661824325 -51 46004259;-40223475936697 -51 46004258;-42614100380\
    11 -49 46004257;-29766519157413 -51 46003631;-1347293421211 -49 46003629;-2443303385023 -49 46\
    003565;-78463886475971 -51 46003375;-146636315808549 -51 46003373;-101485240050807 -51 4600337\
    1;-61644788245799 -51 46003370;-39936096323469 -51 46003365;60878166799597 -51 46003343;-25853\
    993903957 -51 46003341;25861620527799 -49 46003339;-61155700664199 -51 46003338;-1906919206366\
    9 -49 46003336;65800528207275 -51 46003333;43925545614843 -51 46003332;7710005675361 -51 46003\
    311;-4960086218139 -49 46003309;66763798807015 -50 46003307;-48876492671217 -50 46003306;-6471\
    434266241 -50 46003305;-8927077188017 -48 46003304;38457702097659 -49 46003301;-2177711499097 \
    -49 46003300;2528510775401 -50 46003299;3735475293977 -51 46003279;-18488824114165 -50 4600327\
    7;-1178758203719 -45 46003275;-35781507304865 -50 46003274;-9784214917901 -51 46003273;3288095\
    762675 -48 46003272;22628780377 -48 46003270;-16289230262809 -49 46003269;2538965243145 -50 46\
    003268;-3995835837729 -50 46003267;-17537251829109 -51 46003266;-78169930866331 -51 46003213;-\
    1064930610249 -50 46003211;90970347700047 -51 46003205;-42953616230513 -51 46003204;6638374911\
    865 -50 46003203;16694362297791 -51 46003202;-132508625702043 -51 46002607;42640977655501 -51 \
    46002605;-111592700232579 -51 46002541;-52747908608163 -51 46002351;-13941193839343 -49 460023\
    49;-5711687530075 -46 46002347;-53693212038243 -50 46002346;3306179488819 -49 46002341;3081132\
    71326429 -51 46002319;91752104791859 -51 46002317;-11570603210881 -50 46002315;-3235726586027\
    1 -50 46002314;-18758792748087 -49 46002312;26743702874115 -48 46002309;-19733779580325 -49 46\
    002308;19997077610465 -51 46002287;-104109326570979 -51 46002285;-113476735941391 -51 46002283;\
    -10700721496649 -49 46002282;-17957957295497 -49 46002281;-102895769208331 -51 46002280;69687\
    13135079 -49 46002277;-37140071358383 -51 46002276;92174070974057 -51 46002275;-6507553804559 \
    -51 46002255;-28192489084555 -49 46002253;1995663043611 -51 46002251;-81554111991507 -50 46002\
    250;-78279411311553 -51 46002249;-39381212658811 -51 46002248;-41088318988519 -51 46002246;117\
    037995570935 -51 46002245;-9432722801067 -48 46002244;68531403071201 -51 46002243;-49557924577\
    69 -50 46002242;59634556305135 -51 46001647;-28736426459815 -50 46001583;-18345485220977 -51 4\
    6001581;46701494886257 -51 46001519;-3684063993597 -51 46001517;-4144074181877 -47 46001327;-1\
    8514169507859 -51 46001325;30453698660745 -51 46001323;43316893711499 -50 46001322;22915586836\
    781 -51 46001317;-93538949033379 -51 46001295;32722141061025 -51 46001293;-27605277525403 -49 \
    46001291;-44932884386793 -49 46001290;-1937961652941 -50 46001289;19891112998881 -51 46001285;\
    23965678464911 -51 46001284;46314782621197 -51 46001263;-7619353640987 -50 46001261;2195718862\
    3707 -51 46001259;5469234838215 -51 46001258;-3617458465827 -48 46001257;-15855864348827 -49 4\
    6001256;133871225244947 -51 46001253;57840036029679 -51 46001252;-3085340514637 -50 46001251;2\
    8333289851995 -51 46001199;21757131706403 -51 46001197;-5728793404373 -51 46001195;-5134497350\
    351 -50 46001194;-5437730805317 -51 46001193;29476077767855 -51 46001192;-1586589651109 -51 46\
    001190;-20787814760153 -51 46001189;3247574309 -41 46001188;-10591534697955 -51 46001187;-1644\
    949875235 -49 46001185;-39140190525589 -51 46001167;-6574641882189 -49 46001165;2292177075195\
    1 -51 46001163;-1540687807919 -50 46001157;12806804593839 -50 46001156;-2656958761259 -51 4600\
    1155;12334051717773 -51 46001153;5658628448207664825875 -77 46000623;-1136185436372857335021 -\
    77 46000559;-14945377507215 -51 46000557;-9959387301559272863967 -77 46000495;4235111793421 -5\
    0 46000493;-581721185893624566683 -74 46000303;-1195789252637707936567 -76 46000301;7635868785\
    580814139517 -77 46000299;1615615833498968917703 -75 46000298;11010589183104326206189 -76 4600\
    0293;-7188774025494619379733 -77 46000271;13691226318527448628521 -77 46000269;596077446462500\
    1733113 -77 46000267;8519981390500557254927 -76 46000266;1173967935306562312399 -75 46000265;-\
    2675484906247585847337 -75 46000261;1454237345300836610229 -76 46000260;1216075938966415861774\
    3 -77 46000239;-14491700616178188567 -77 46000237;1051872043770964730117 -77 46000235;-1971739\
    852061909794477 -77 46000234;558193078552187155069 -77 46000233;145832929986133960899 -73 4600\
    0232;-773078751458540129799 -75 46000229;-251750858146030705441 -72 46000228;-4963855130633245\
    58859 -77 46000227;-2811752467783698641115 -77 46000175;-1189595592649 -49 46000173;5324333258\
    11 -49 46000171;-1113465494887029375959 -75 46000170;1825503666895792499885 -76 46000169;23693\
    48306551586008793 -75 46000168;-895204305199 -51 46000166;1808285221037752731733 -77 46000165;\
    52806279850669061877 -70 46000164;-2562784199879704990523 -76 46000163;-734945191145 -51 46000\
    161;-36616913206093 -51 45940143;12581214934023 -51 45940141;-94978813176503 -51 45940077;-829\
    4412170597 -48 45940075;71196035183575 -51 45940045;248352449136407 -50 45940043;-512501053557\
    5 -47 45940042;4791959685573 -46 45939983;104002966975895 -51 45939981;228634310928333 -50 459\
    39979;98844141979209 -51 45939978;275109305748175 -51 45939977;173331631316161 -51 45939976;-1\
    1587473228973 -46 45939885;-82795931958849 -51 45939883;-96252995924013 -51 45939882;-34562958\
    077983 -48 45939880;-202392140079 -51 45939877;-59307232243245 -51 45939823;-37743667142773 -5\
    1 45939821;-259984479282401 -51 45939819;4585155027265 -50 45939818;-40926651908705 -49 459398\
    17;-32791133384991 -50 45939816;-5321276646077 -50 45939813;9802448512567 -51 45939812;2168210\
    107871 -50 45939811;-3103530694425 -48 45939759;25180642770717 -50 45939757;-81710914464157 -5\
    1 45939755;2972822417941 -51 45939754;-81357954910151 -51 45939753;-26041641248823 -49 4593975\
    2;15824218804991 -51 45939749;-21792651810869 -51 45939748;563111827965 -46 45939747;-22741864\
    701989 -51 45939746;-21665549449267 -51 45939745;132534989014555 -51 45939725;-308623746589 -4\
    8 45939723;3615139600679 -51 45939722;6495420153261 -47 45939720;2110867955199 -50 45939717;70\
    9688888755 -47 45939715;12151815532395 -50 45939713;-288683239416977 -51 45939119;692198881049\
    7 -51 45939117;-41699067721553 -48 45939053;-73485237182693 -51 45939051;8117603220901 -45 459\
    39021;1189000057759143 -51 45939019;3379461397777 -50 45939018;44563383038445 -48 45938959;-19\
    3302191159159 -50 45938957;54824962676539 -48 45938955;558150475839071 -51 45938954;2131532366\
    95067 -51 45938953;138798896146767 -51 45938952;-557790241407713 -51 45938861;-30358260061895\
    7 -50 45938859;159722560834165 -51 45938858;-765669415209771 -51 45938856;18088275591883 -51 4\
    5938853;-472873463403029 -51 45938799;4758313585393 -49 45938797;-855351713806973 -51 45938795;\
    -18949083309177 -50 45938794;-174299739393133 -50 45938793;-393848501432417 -51 45938792;-147\
    13780481079 -51 45938789"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 4772).take 473) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows).drop 164).take 473 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 164
    473 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 4845).take 112) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows).drop 237).take 112 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 237 112
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 585
    (certificateNumeral% "299560661236261479496468959784386427586633541620174085833467477786405\
    6400978615873265073982098191596461960671655332036963961608693350673408126191836800671990\
    9908786291859471651104621814299399879940060398390763194235895682414727414401289442419538\
    829869649140091430734977228063636574814315629914157190217028949")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 4772).take 473)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 4845).take 112) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-6204981253079 -49 45938788;-624412803993\
    9 -50 45938787;39957768843679 -51 45938735;61546935903987 -49 45938733;-5554874773521 -46 4593\
    8731;-138950803599475 -51 45938730;10870242770995 -50 45938729;44414398187643 -50 45938728;-66\
    53666739655 -51 45938725;1312354439509 -51 45938724;3519273073551 -48 45938723;-6637776073953\
    1 -51 45938722;9141284181997 -49 45938721;21483864663561 -49 45936111;29851107875191 -50 45936\
    047;-4376365075551 -51 45936045;-14516227082009 -51 45935983;21324202115 -44 45935981;14473104\
    1817675 -50 45935979;13676548922153 -47 45935951;167239806273989 -51 45935949;445308900524333 \
    -50 45935947;2667031224103 -51 45935946;67033419865059 -49 45935919;130998658951741 -50 459359\
    17;181385479565495 -50 45935915;93340582063629 -51 45935914;302509594711337 -51 45935913;57470\
    105829295 -49 45935887;-24270083787731 -50 45935885;290537138888307 -51 45935883;2920987156284\
    7 -49 45935882;313036538443335 -51 45935881;65741663250987 -51 45935880;-398315318530089 -51 4\
    5935791;-317672814481551 -50 45935789;-484703086975015 -51 45935787;-53734295347309 -50 459357\
    86;-154501587337201 -49 45935785;-551023409574735 -51 45935784;-26138137900217 -51 45935781;-1\
    02196571278449 -50 45935759;-4136012252511 -46 45935757;-29025777582603 -47 45935755;-88977542\
    485381 -51 45935754;-70839517949281 -51 45935753;-230855858549999 -51 45935752;50475942046745 \
    -50 45935749;2365306362941 -50 45935748;-236339447530663 -51 45935727;4817447039403 -50 459357\
    25;-126733034168361 -50 45935723;-4689183309789 -50 45935722;-11687114461827 -47 45935721;-148\
    45042849127 -48 45935720;14973207563667 -48 45935717;7269314584017 -48 45935716;2591195974190\
    3 -50 45935715;-40239709436353 -51 45935663;134869607650505 -51 45935661;-104252356498003 -50 \
    45935659;-35994452820095 -50 45935658;7601199227599 -50 45935657;71525926711117 -51 45935656;-\
    30809447523325 -50 45935653;5512363008241 -50 45935652;4183271619963 -50 45935651;-17537251829\
    109 -51 45935649;-4607259278401 -50 45935631;-33727756981927 -51 45935629;-19845092744027 -51 \
    45935627;-88005026907059 -51 45935626;52524044327847 -51 45935625;-52914789554873 -51 45935624;\
    106121307570851 -51 45935621;44958282749657 -51 45935620;-30014026873587 -50 45935619;2792002\
    947659 -48 45935617;-36860690479012137723743 -77 45935087;-96157358406680082442039 -77 4593502\
    3;107443660689351 -51 45935021;-110617183534157525957439 -77 45934959;-401236438332125 -51 459\
    34957;146695859870699 -49 45934955;51528911134294111125005 -77 45934927;4346563672631912747482\
    7 -77 45934925;174668387586774183020557 -77 45934923;37516203319092771747365 -77 45934922;-242\
    53922856667368481849 -76 45934895;34472424565127879797149 -77 45934893;5888466944766681830345 \
    -77 45934891;61375020080250359375333 -77 45934890;17504146275277639358311 -77 45934889;5383248\
    590454771961307 -75 45934863;53584987057424704026961 -77 45934861;14142416747221526068771 -77 \
    45934859;3416511358148804632909 -74 45934858;53461253089018838601481 -77 45934857;304771916677\
    43160010607 -76 45934856;-88442364857370363823151 -77 45934767;-7303172928339954978039 -77 459\
    34765;-16149807821542674125283 -76 45934763;-9696250933092356493469 -76 45934762;-102600898750\
    61294078575 -76 45934761;-43026975486578173436985 -77 45934760;12204603494264954847981 -76 459\
    34757;-16728450210820802082719 -76 45934735;5605629375961005990807 -76 45934733;30766315882414\
    03446089 -77 45934731;-97060063566817500121 -70 45934730;230257955763291354391 -73 45934729;14\
    390271886806941829933 -77 45934728;-1759561695529999325225 -75 45934725;308398444688093121349\
    3 -76 45934724;-4995930201447113867993 -77 45934703;15072878820981736328651 -76 45934701;-1423\
    0368833541487539131 -76 45934699;40628092669666801899195 -77 45934698;-1732983289014888786090\
    5 -77 45934697;-21520664685051129381305 -77 45934696;2440385015571732230649 -75 45934693;-5516\
    65779564442442529 -72 45934692;-2648220075203745261067 -77 45934691;9324869918585202118437 -7\
    7 45934639;148886758122821 -50 45934637;-455025874939847 -50 45934635;-1426186465263198241751 \
    -75 45934634;-684551476025433133907 -76 45934633;49873734451278491353 -75 45934632;18523657233\
    15333515349 -77 45934629;71702954138585216757 -70 45934628;264872364947049262277 -76 45934627;\
    -38747665398921 -51 45934625;18687944807135 -49 45933999;26666779154191 -49 45933997;885012915\
    65519 -49 45933933;-124627766206261 -51 45933931;498213667571501 -51 45933741;37816185228935 -\
    49 45933739;-41779268096143 -51 45933738;-96262101726713 -50 45933733;65865643394141 -49 45933\
    679;372915124973125 -51 45933677;133224380548239 -50 45933675;-1103749328451 -44 45933674;-941\
    50180841053 -51 45933673;17131617454785 -50 45933672;509331838031165 -51 45933669;606448538807\
    43 -49 45933668;161193993104669 -50 45933667;66913588562149 -51 45933581;17240043520145 -50 45\
    933579;-24270418311963 -50 45933573;5264796287497 -47 45933571;-30330641798889226060107 -76 45\
    932975;11531429607896040251185 -76 45932973;-15682772147493007471185 -75 45932909;299268273617\
    5314592145 -77 45932907;8542449001267377419477 -76 45932717;52544289716371942238769 -77 459327\
    15;-8746025166331624332843 -76 45932714;-2939079579458571143643 -77 45932709;60285886116285410\
    1545 -75 45932655;7968778114729721099 -76 45932653;20736156252556333923167 -76 45932651;417005\
    81459575922787045 -76 45932650;22591446555566665167325 -76 45932649;14168643337182204415201 -7\
    7 45932648;36941868477090170843995 -77 45932645;60624801214874189513657 -77 45932644;321510002\
    04884945787065 -77 45932643;28529316572605 -51 45612527;890708249387 -50 45612463;868094780710\
    3 -49 45612461;-18418373017351 -51 45612399;27592582212041 -51 45612397;80669520905 -48 456123\
    67;-45816984989765 -51 45612365;-5132136886749 -51 45612363;5563765326993 -51 45612362;-112626\
    89360139 -50 45612303;485903204103 -51 45612301;-43404649923109 -51 45612299;11107277722003 -4\
    9 45612298;-1503686976565 -49 45612296;17215916359513 -51 45612271;10273123345257 -50 45612269;\
    -19703266355311 -51 45612267;-9049443137691 -51 45612266;-2961853884297 -51 45612264;-1921372\
    8402077 -51 45612239;-1114740686407 -48 45612237;-20764521913135 -51 45612235;19205470665513 -\
    51 45612234;-31078452393979 -51 45612232;-5795022900451 -50 45612231;3061389617363 -49 4561223\
    0;74205044844859 -51 45612207;5779160691041 -49 45612205;3729570576791 -49 45612203;9936561218\
    81 -46 45612202;-578663837467 -51 45612200;2951625952931 -50 45612199;-5360804706013 -50 45612\
    198;384965111191 -48 45612197;998416461725 -48 45612175;74434709648233 -51 45612173;3096923288\
    353 -49 45612171;-6597732341771 -50 45612170;4336302046791 -51 45612168;11380295907865 -50 456\
    12167;-34121849380423 -51 45612166;-37220603005045 -51 45612165;4721208794331 -51 45612164;102\
    100861514767 -51 45612143;5450921356759 -49 45612141;-25122540475285 -51 45612139;-23211467769\
    125 -50 45612138;1227138889405 -51 45612136;35482909696233 -51 45612135;-36963031991645 -51 45\
    612134;2851678216937 -51 45612133;-30857705535 -48 45612132;30432805250921 -51 45612131;811034\
    6721617 -50 45612111;-75028703968147 -51 45612109;-9829495458737 -51 45612107;19777150081949 -\
    51 45612106;51024798648179 -51 45612104;34603335261707 -51 45612103;3099064160449 -51 45612102;\
    12604834504503 -51 45612101;-784219431681 -46 45612100;1490951571285 -51 45612099;35617387604\
    1 -46 45612098;4462361679163 -51 45612079;854697685603 -48 45612077;19264983394745 -51 4561207\
    5;-26938546846721 -51 45612074;-38509991188931 -51 45612072;-443484713677 -50 45612071;-739837\
    8944851 -51 45612070;-22849009003283 -50 45612069;12670809291 -42 45612068;25161322498639 -51 \
    45612067;-19442381963473 -51 45612066;-39597251147091 -51 45612065;28795541293479 -51 45612047;\
    -659148923057 -49 45612045;-24575755277317 -50 45612043;5801403606361 -51 45612042;-791073902\
    3795 -51 45612040;-64861281813 -51 45612039;-86541696519 -50 45612038;7306015798757 -50 456120\
    37;-441828765945 -48 45612036;11354970818061 -51 45612035;14450411350151 -51 45612034;-4997260\
    5473551 -51 45612033;11003980892069 -50 45611503;47640322611623 -51 45611439;9493746311255 -5\
    0 45611437;-2263430546613 -50 45611375;36577417007707 -51 45611373;-51101044117725 -50 4561134\
    3;-59190590738947 -50 45611341;9833985188067 -49 45611339;48096220944249 -51 45611338;20406027\
    910313 -50 45611279;-74675745427379 -50 45611277;-58981286748967 -51 45611275;43117140245855 -\
    51 45611274;-11535475403437 -51 45611272;-10966431531275 -50 45611247;-33801162194549 -50 4561\
    1245;-59576198977547 -51 45611243;1808177637647 -50 45611242;4167411090709 -48 45611240;311573\
    56362449 -51 45611215;8275743552261 -48 45611213;59201397196119 -51 45611211;-9308914508043 -5\
    1 45611210;-1391889117299 -46 45611208;-1957033165029 -50 45611207;6032369759293 -50 45611206;\
    72190690749981 -50 45611183;32995862410345 -50 45611181;56569350965191 -51 45611179;-444316514\
    5865 -46 45611178;25846896629 -45 45611176;-11125324398495 -51 45611175;-38571703474117 -51 45\
    611174;14388196572233 -51 45611173;41439539342681 -50 45611151;43666840409615 -50 45611149;111\
    782333068877 -51 45611147;-7954857631691 -50 45611146;9296544884575 -50 45611144;-530086692928\
    3 -51 45611143;92626068301 -49 45611142;11291963036317 -49 45611141;17245492252785 -50 4561114\
    0;65484969753039 -50 45611119;2974506806781 -46 45611117;950438679415 -50 45611115;-8000978988\
    619 -50 45611114;-37731055037965 -51 45611112;85079350921227 -51 45611111;-32958250482893 -51 \
    45611110;-43424436804353 -51 45611109;-8448422219855 -50 45611108;33477018001053 -51 45611107;\
    44188291012459 -51 45611087;26530346285817 -51 45611085;-10389751946413 -49 45611083;209063785\
    77931 -50 45611082;-29914800171611 -51 45611080;10607423315293 -49 45611079;1089555455029 -48 \
    45611078;41038765320819 -51 45611077;-48952557164725 -51 45611076;11468247312861 -48 45611075;\
    23729692312901 -50 45611074;9126008181821 -50 45611055;-25376720645423 -51 45611053;3825009803\
    6773 -51 45611051;-76209763600179 -51 45611050;-68118904452651 -51 45611048;22033117768385 -5\
    1 45611047;-24053196379443 -51 45611046;-5583869069203 -49 45611045;15508560732237 -50 4561104\
    4;-67815497948805 -51 45611043;-8552576939967 -51 45611042;-7887532377525 -49 45611041;-230854\
    899561 -46 45610479;-27993644583007 -51 45610415;-1378347652557 -47 45610413;-2898706216761 -5\
    0 45610351;-26049974260379 -50 45610349;-16251522023997 -51 45610319;-6994332386521 -48 456103\
    17;-18797963269079 -49 45610315;4990779304989 -49 45610314;-26109583354599 -50 45610255;172973\
    94237837 -50 45610253;-19027267501107 -49 45610251;1473970221729 -49 45610250;7306768387309 -5\
    1 45610248;11639745422275 -51 45610223;4244800789371 -51 45610221;17706524470509 -49 45610219;\
    882043503981 -51 45610218;1858298681201 -49 45610216;32496090401911 -51 45610191;517156856258\
    1 -49 45610189;14937262317959 -51 45610187;-4943901883523 -49 45610186;-6019585633567 -50 4561\
    0184;1380968958447 -48 45610183;-5528184108031 -51 45610182;63732753220177 -51 45610159;513205\
    42494917 -51 45610157;834595269893 -51 45610155;-132076149649093 -51 45610154;-75233392220457 \
    -51 45610152;9106799867069 -50 45610151;-2895124408403 -51 45610150;53303718461437 -51 4561014\
    9;24010920357771 -51 45610127;13131439721377 -50 45610125;-40501296334707 -50 45610123;-116218\
    6341689 -48 45610122;-27215697041985 -51 45610120;5652267043741 -51 45610119;24306209930039 -5\
    1 45610118;-9421106076907 -50 45610117;22652488054093 -51 45610116;4931847664729 -51 45610095;\
    7070253007179 -47 45610093;98125661681897 -51 45610091;-10785815432761 -50 45610090;-168036375\
    67417 -51 45610088;-4083394280639 -50 45610087;-2911520025237 -50 45610086;115095198929493 -5\
    1 45610085;-1321918936325 -48 45610084;35524654065057 -51 45610083;-98397712929 -43 45610063;9\
    582682826583 -51 45610061;-26057656526811 -50 45610059;-11407224118461 -49 45610058;-623670684\
    03879 -51 45610056;14009771338737 -51 45610055;-2984514621405 -50 45610054;-61752433087105 -5\
    1 45610053;-56840101287983 -51 45610052;26736693097317 -50 45610051;-1911108311361 -47 4561005\
    0;11106757098651 -51 45609999;10802520885107 -51 45609997;1077325062389 -48 45609995;-64020670\
    14101 -49 45609994;2039009026509 -50 45609992;317779314329 -47 45609991;10071876052549 -51 456\
    09990;-602437529701 -49 45609989;-47006442097653 -51 45609988;-34134544119217 -51 45609987;-84\
    63933968611 -49 45609986;625206203725 -46 45609455;32119411907731286761 -73 45609391;159398450\
    26257324531503 -77 45609389;-16156400030061 -51 45609327;-172022074765960803459 -75 45609325;-\
    7352705056204579720385 -77 45609295;10731124083780653217445 -76 45609293;-34321901360554053050\
    41 -74 45609291;2155926950155593387873 -77 45609290;729757914717840874801 -76 45609231;2069899\
    1762484933493701 -77 45609229;-7914380057074603740889 -76 45609227;-33768655899307979665 -74 4\
    5609226;274211526789423211909 -76 45609224;-37700115540069 -50 45609199;-107211598005713626473\
    5 -75 45609197;-48892379710639 -51 45609195;-889233996203397276575 -77 45609194;-3898176600581\
    04844727 -76 45609192;20506810412463538152419 -77 45609167;22028303331539431007289 -77 4560916\
    5;-13869419434992655631545 -77 45609163;-211110588241408460979 -74 45609162;441413198029920854\
    011 -74 45609160;-2695221690982083411345 -77 45609159;2906084711062262311273 -76 45609158;2153\
    827217466611294347 -75 45609135;817851682739180604793 -75 45609133;16216566033972331839129 -7\
    7 45609131;-22303886273145291980865 -77 45609130;-12677395298725704218607 -77 45609128;-137820\
    34443279001023713 -77 45609127;6040146275418392757011 -77 45609126;4979590401696045428437 -77 \
    45609125;883375625380477504677 -74 45609103;-2174710026899017450487 -77 45609101;4398413869417\
    508033649 -77 45609099;-8689465040529836674217 -76 45609098;-24045946299442353717825 -77 45609\
    096;810647781588398808335 -74 45609095;-9428312273994699390727 -77 45609094;-15887326732286906\
    1353 -71 45609093;-559506155242657822561 -75 45609092;16321407135854513648993 -77 45609071;263\
    2227131962028239663 -76 45609069;13179594422608785291007 -77 45609067;-1026606539381339762381\
    1 -76 45609066;-14174614741320846544903 -77 45609064;305249160731060711091 -77 45609063;414736\
    1981516855499957 -75 45609062;-6679790958231136554547 -77 45609061;-15954541447569605046515 -7\
    7 45609060;-1159067838657056655691 -75 45609059;-62274008399767 -51 45609039;-5560020917601154\
    968395 -77 45609037;-9524319829323 -50 45609035;-14639013858662293943235 -77 45609034;-1094106\
    5913846150288771 -76 45609032;67532191838375 -51 45609031;-764864298276300532929 -77 45609030;\
    6952355458779245410893 -77 45609029;-11994171255799993788133 -77 45609028;-3438953948672180325\
    689 -77 45609027;-4737440255689 -49 45609026;-61453467206795 -51 45608431;12529740177569 -50 4\
    5608367;28368583761385 -51 45608365;6639229740971 -49 45608303;37757600681963 -51 45608301;-14\
    60238440723 -47 45608271;-62027660927381 -51 45608269;29340047324009 -51 45608267;556376532699\
    3 -51 45608266;40666316388217 -51 45608207;-17571741395587 -51 45608205;-29788599293341 -51 45\
    608203;11107277722003 -49 45608202;-1503686976565 -49 45608200;20637730597163 -50 45608175;168\
    10015075933 -50 45608173;-2823965803275 -49 45608171;-9049443137691 -51 45608170;-296185388429\
    7 -51 45608168;-1602054529441 -49 45608143;-22486581531305 -51 45608141;-20654542091005 -49 45\
    608139;19205470665513 -51 45608138;-31078452393979 -51 45608136;-5795022900451 -50 45608135;30\
    61389617363 -49 45608134;30475128315895 -50 45608111;-4856574215051 -51 45608109;5805255174964\
    7 -50 45608107;4915789588671 -49 45608106;44697393149591 -50 45608104;-8760870568203 -50 45608\
    103;-17233359880659 -49 45608102;78695513607669 -50 45608101;1388267783511 -50 45608079;282929\
    0658497 -47 45608077;15146152611625 -51 45608075;-334846764995 -48 45608074"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 5245).take 509) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows).drop 125).take 509 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 125 509
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 4957).take 148) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows).drop 349).take 148 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 349 148
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 657
    (certificateNumeral% "597265264580747789481225753109905533238862720880041875138090873822569\
    2406822931432327526431724314602144")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 5245).take 509)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 4957).take 148) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8158176121207 -49 45608072;-207533130917\
    1 -51 45608071;7342236229695 -50 45608070;106682787760373 -51 45608069;24285169057981 -51 4560\
    8068;-20644661889179 -50 45608047;27639416330745 -50 45608045;-8686529077233 -49 45608043;7980\
    218873759 -49 45608042;-28887691382159 -51 45608040;-8505376877797 -51 45608039;-4620737772510\
    1 -51 45608038;-730902937309 -49 45608037;-64940909591265 -51 45608036;-36694454474875 -50 456\
    08035;-1526402939873 -50 45607983;29214223040435 -51 45607981;-38165312700677 -50 45607979;638\
    913430713 -51 45607978;-5659532578063 -51 45607976;-23731687557913 -51 45607975;-1783297443151\
    1 -50 45607974;-41609270158745 -51 45607973;3874314543787 -49 45607972;-31932854376689 -51 456\
    07971;-45459600306063 -51 45607969;-7668880672571 -48 45607951;-16196955237249 -50 45607949;-6\
    3412966844003 -51 45607947;5801403606361 -51 45607946;-7910739023795 -51 45607944;-6486128181\
    3 -51 45607943;-86541696519 -50 45607942;-31402133799557 -51 45607941;6718323182279 -50 456079\
    40;11564597526413 -49 45607939;30034454637363 -51 45607937;4457671110371 -50 45607407;12884070\
    3445435 -51 45607343;5897977107125 -50 45607341;-19306671151285 -50 45607279;31566392943157 -4\
    9 45607277;-135541888373749 -51 45607247;-3058427098121 -45 45607245;14393327236727 -51 456072\
    43;8117360064831 -50 45607242;56414960457541 -50 45607183;-160108514357057 -51 45607181;-40645\
    714030925 -51 45607179;-1114038655201 -49 45607178;-11535475403437 -51 45607176;-1802174353857\
    5 -48 45607151;5084087111443 -51 45607149;-4738376311647 -48 45607147;20808035463595 -51 45607\
    146;-7495980550899 -50 45607144;113847634845311 -51 45607143;8427966735871 -51 45607119;102029\
    05733773 -49 45607117;-69235942557269 -51 45607115;1164929766747 -50 45607114;-79314799177163 \
    -51 45607112;13248629861085 -51 45607111;6032369759293 -50 45607110;237203692821615 -51 456070\
    87;102929105671045 -50 45607085;98511839334121 -51 45607083;3213327384703 -51 45607082;-382248\
    15200687 -50 45607080;15728630278803 -49 45607079;-184103551595673 -51 45607078;6096878425783\
    5 -51 45607077;-2632098123237 -46 45607055;16423583147133 -50 45607053;-55737627874569 -51 456\
    07051;22858686646525 -50 45607050;102976106391977 -51 45607048;334006904787229 -51 45607047;-3\
    52945639083 -46 45607046;286574085825735 -51 45607045;313056743086349 -51 45607044;59302375591\
    839 -50 45607023;137984791301045 -51 45607021;-42745625745817 -50 45607019;226239117335895 -5\
    1 45607018;-42753459422877 -51 45607016;113132878976735 -51 45607015;23465136049987 -51 456070\
    14;-352403438873 -49 45607013;156342001446827 -51 45607012;-16937314515611 -51 45607011;304435\
    18507997 -51 45606959;68747731640135 -51 45606957;45378100524215 -51 45606955;20903486697983 -\
    51 45606954;-30529112833373 -51 45606952;53842209016571 -51 45606951;-49803223939439 -50 45606\
    950;1518359924235 -45 45606949;52048347078655 -51 45606948;-42004335732669 -51 45606947;249031\
    86613173 -51 45606945;-20941667286203 -51 45606383;-134696195142689 -50 45606319;-203161583407\
    19 -49 45606317;-95550600784659 -50 45606255;3220168858317 -47 45606253;77096713640063 -50 456\
    06251;-38529967666021 -49 45606223;5391305724769 -51 45606221;-167794285643089 -51 45606219;49\
    90779304989 -49 45606218;-117126643803681 -51 45606159;-49095572454369 -51 45606157;-142662733\
    121139 -50 45606155;1473970221729 -49 45606154;7306768387309 -51 45606152;16959776244981 -48 4\
    5606127;-106117896186339 -51 45606125;-161753669821313 -51 45606123;882043503981 -51 45606122;\
    1858298681201 -49 45606120;-8371376232753 -48 45606095;-4047795602879 -49 45606093;-3359874991\
    1461 -51 45606091;-4943901883523 -49 45606090;-6019585633567 -50 45606088;1380968958447 -48 45\
    606087;-5528184108031 -51 45606086;-23846431420771 -51 45606063;-23613279576865 -50 45606061;4\
    86723698472051 -51 45606059;-26848992381767 -49 45606058;-8535263618181 -49 45606056;470730161\
    96447 -50 45606055;5106535734107 -50 45606054;-10249211390717 -49 45606053;-352073749561375 -5\
    1 45606031;6434856466427 -49 45606029;-155689483617435 -51 45606027;-30992329944839 -49 456060\
    26;-37137321819241 -49 45606024;-5847041897613 -46 45606023;17169968265535 -51 45606022;645753\
    19553543 -50 45606021;12453128398955 -49 45606020;-13929551168555 -50 45605999;-2382657911064\
    3 -50 45605997;-181039211827447 -51 45605995;36662109199649 -51 45605994;-166634962724137 -51 \
    45605992;1476857444667 -49 45605991;7468875861793 -48 45605990;3952477353955 -47 45605989;-111\
    30651606661 -50 45605988;381611385727 -46 45605987;-142251842796543 -51 45605903;173785781017\
    1 -50 45605901;-214764828192707 -51 45605899;-6402067014101 -49 45605898;2039009026509 -50 456\
    05896;317779314329 -47 45605895;10071876052549 -51 45605894;3531440758279 -50 45605893;-766830\
    60324991 -50 45605892;10170512684929 -51 45605891;-81961158285969 -51 45605359;-21092477526827\
    716533599 -76 45605295;-1164006166648097118235 -74 45605293;-44620053698037 -49 45605231;47991\
    44317325855545089 -76 45605229;109674056121763 -51 45605227;-182456942319722182550515 -77 4560\
    5199;-1873638764678346537811 -74 45605197;-36709185407927268182359 -75 45605195;98677321166577\
    63454817 -77 45605194;-116333091345518016872603 -77 45605135;-14374502508599051614781 -77 4560\
    5133;-49851115270491527629711 -75 45605131;-1024403680975355556753 -74 45605130;27421152678942\
    3211909 -76 45605128;-577512404413573 -51 45605103;-1560899780522560124447 -75 45605101;-22196\
    9685239437 -50 45605099;-3684817165271012533151 -77 45605098;-222593973044617761207 -76 456050\
    96;142426296453535 -51 45605095;-30510609642994791690161 -75 45605071;-2073888258560694646855\
    1 -77 45605069;-1555172501047088551127 -72 45605067;-296655579865965693107 -74 45605066;-33737\
    6194827278426117 -74 45605064;-3847738359039045221777 -77 45605063;2906084711062262311273 -76 \
    45605062;-3372283686451773250731 -76 45605039;-5960523387511094135079 -74 45605037;12530440998\
    459492895957 -75 45605035;-17505440415883690166585 -76 45605034;8472054266774783851239 -76 456\
    05032;80766026690796620575 -77 45605031;3173190806524160732131 -76 45605030;-18114272910846931\
    887251 -77 45605029;-43525226669410898060765 -77 45605007;4137911287709074461341 -77 45605005;\
    -5140892777470675555649 -75 45605003;-83970647187668723768999 -77 45605002;-753531142619915559\
    36373 -77 45605000;3335521036987515837711 -74 45604999;-26248008648345615445505 -76 45604998;-\
    26135792486212188594839 -77 45604997;-1538687670610872780297 -77 45604996;40081585837024537988\
    33 -74 45604975;-14836457063299392888195 -77 45604973;-15134035797438568336177 -76 45604971;-5\
    9398809690867381585357 -76 45604970;-62118290943070790427861 -77 45604968;76946072907896008004\
    35 -77 45604967;-49196583670980593945981 -77 45604966;-21997060410207667742959 -77 45604965;-9\
    513051386828383703865 -76 45604964;173305619699129469081 -74 45604963;6173110341 -42 45604271;\
    5541919671679 -51 45604269;-1634103301719 -51 45604205;-4312033210609 -49 45604015;-7988715560\
    501 -49 45604013;546572967749 -49 45604011;8219287952593 -51 45604010;13374138045019 -51 45604\
    005;-15883891937803 -51 45603983;3820196731805 -48 45603981;536229970343 -48 45603979;-3596597\
    819981 -50 45603978;-3571663256449 -51 45603976;2439441308695 -47 45603973;-16056025231635 -5\
    1 45603972;9815819831039 -51 45603919;24477166396401 -51 45603917;796548123217 -49 45603915;21\
    396299932985 -51 45603914;-12009936601279 -51 45603912;1059709453049 -50 45603909;-14368134223\
    689 -50 45603908;34411920699067 -51 45603906;-7069006512159 -51 45603887;960320691009 -49 4560\
    3885;2577398033007 -50 45603883;-8821043479495 -50 45603882;43741924971837 -51 45603880;692543\
    689773 -50 45603879;-1733638511767 -51 45603878;-6848723402601 -50 45603877;-1890316107887 -5\
    0 45603876;-3197427772677 -50 45603874;19029358431355 -51 45603853;6571677227127 -50 45603851;\
    -3730393062813 -51 45603845;-6555615062223 -50 45603844;-21012340733289 -51 45603842;229642391\
    0317 -51 45603841;47272846000101 -51 45603247;20493670216989 -50 45603245;2339462320649 -49 45\
    603181;-8433301275971 -49 45602991;-65470273810687 -51 45602989;10765473032787 -49 45602987;15\
    178316720699 -51 45602986;23020311549081 -51 45602981;-29518760246669 -49 45602959;-1104664905\
    90739 -51 45602957;-9594388926531 -50 45602955;-50872435832437 -51 45602954;303599622154157 -5\
    1 45602952;14301476535793 -51 45602949;244441413639373 -51 45602948;14662745902285 -51 4560289\
    5;44931052364045 -51 45602893;3225195934007 -50 45602891;-7484190616791 -50 45602890;136423104\
    56895 -50 45602888;-1196469441585 -50 45602886;-9972986218229 -50 45602885;-25720819227473 -5\
    1 45602884;-722093818743 -47 45602882;34580504825703 -49 45602863;9639777517077 -51 45602861;2\
    9867004701241 -51 45602859;-29703403493859 -50 45602858;10416764715085 -51 45602856;2278889865\
    6537 -51 45602855;-29486353766873 -51 45602854;17309942003767 -51 45602853;-558909621531 -47 4\
    5602852;30485287499653 -51 45602850;-21465539858263 -51 45596079;764187025799 -45 45596077;-19\
    857306390265 -51 45596013;-102699024429491 -51 45595823;-2286081435237 -47 45595821;1525512091\
    47 -45 45595819;24504678870523 -50 45595818;37996458949701 -51 45595813;46063480755111 -50 455\
    95759;-7039146173841 -51 45595757;9550211300913 -50 45595755;-7921279180595 -48 45595754;-4062\
    440808735 -50 45595752;21266211937989 -51 45595749;-187607777593 -48 45595747;-7747985639307 -\
    50 45595725;7459688093959 -50 45595722;6880105380615 -51 45595720;-650514441997 -50 45595717;3\
    116571927879 -50 45595715;-4064906956331 -49 45595695;853885456969 -47 45595693;1088806693123\
    1 -50 45595691;50878255217059 -51 45595690;-11123329964665 -51 45595688;17054032096443 -51 455\
    95687;-7263202915121 -50 45595686;17280346110703 -51 45595685;-32347617330287 -51 45595683;229\
    7017711073 -51 45595682;-10882463775403 -50 45595681;1760151935417 -50 45595663;-850829856964\
    5 -51 45595661;-225428608953 -51 45595659;10926299367391 -51 45595653;-49895078895 -45 4559565\
    1;165217186393 -48 45595650;5052101950283 -51 45595649;8153192491386498453137 -77 45595055;736\
    3465894924283416693 -77 45595053;2013717400853033567137 -76 45594989;-16440227239908785193423 \
    -77 45594799;-5620055802179793985977 -76 45594797;561537726997102874709 -77 45594795;272611095\
    696960513541 -75 45594794;932768121401560463579 -74 45594789;3907967198900083315465 -77 455947\
    35;-5944466671254559889167 -76 45594733;-23635820993730137233 -71 45594731;2739909179553700132\
    53 -73 45594730;-1564717704630994145027 -77 45594728;-3003289193248581022943 -77 45594725;1714\
    74733095157614765 -76 45594723;489309986152256278061 -77 45594701;-249561690108062920879 -77 4\
    5594698;889163585225155279129 -77 45594696;408009808482814164569 -77 45594693;6063997070974025\
    1619 -75 45594691;1600934470380776858955 -76 45594671;15792829939639294899521 -77 45594669;-12\
    05338858689456832087 -76 45594667;-7319397382250293074359 -77 45594666;-150414536921911123879 \
    -77 45594664;2219758554872199490651 -77 45594663;-2013152541981073587007 -76 45594662;-5247201\
    52455532741461 -75 45594661;-2395844671127230132551 -77 45594659;-1768011192381408197441 -77 4\
    5594658;109955664870550167689 -75 45594657;28529316572605 -51 45546991;9654118423803 -51 45546\
    927;8993341222109 -50 45546925;-30730327070957 -51 45546863;-10245780847703 -51 45546861;-5889\
    260487973 -51 45546859;9487694636963 -51 45546831;-44171637303001 -51 45546829;-953452503169 -\
    49 45546827;2922499215349 -49 45546826;-22256400224105 -50 45546767;-8388137792579 -50 4554676\
    5;-14758398799065 -50 45546763;-11799288072511 -50 45546762;23469255178177 -51 45546735;286017\
    64800805 -51 45546733;-26638786288219 -51 45546731;-15255370867647 -51 45546730;1550387575377 \
    -50 45546728;561411851967 -48 45546727;21283086280905 -51 45546671;-34549790765435 -50 4554666\
    9;-6496911146261 -51 45546667;-12970303473707 -51 45546666;4288540758297 -51 45546664;15579008\
    47125 -50 45546663;15865427419317 -51 45546661;4885423885767 -51 45546639;-31123145704803 -51 \
    45546637;-17778347282257 -50 45546635;18075937779761 -51 45546634;358270266375 -50 45546632;-4\
    515627298411 -49 45546631;-9608260897715 -49 45546629;-13129597897487 -51 45546628;21079956290\
    23 -48 45546607;9698281530575 -50 45546605;32700408201687 -51 45546603;-2068051552211 -48 4554\
    6602;279796248669 -48 45546600;9112516874875 -49 45546599;29816008887369 -50 45546597;-3476924\
    39255 -46 45546596;-2302730229011 -50 45546595;15085576015949 -51 45546575;-23810819872873 -5\
    0 45546573;-4052776339833 -49 45546571;-9949338336763 -49 45546570;11918394482001 -50 45546568;\
    7789472135573 -49 45546567;11164164383563 -51 45546565;-24750329893911 -51 45546564;-23860143\
    400949 -51 45546563;356173876041 -46 45546562;-5974732131829 -51 45546543;-19957854167681 -51 \
    45546541;7088186458187 -50 45546539;8840438869559 -51 45546538;-25871692910669 -50 45546536;12\
    556358573909 -51 45546535;-34415858835249 -51 45546533;-1881418425593 -49 45546532;68975257879\
    13 -51 45546531;3476820080493 -51 45546530;-24032318408413 -51 45546529;27013995476153 -51 455\
    46511;27112174106839 -51 45546509;-30292323900809 -51 45546507;-866840565399 -51 45546506;-851\
    8063736261 -51 45546504;4432450675857 -49 45546503;-128482453209 -45 45546501;-2696599827831 -\
    48 45546500;1812254294095 -51 45546499;22345444686969 -51 45546498;-13048373540133 -50 4554649\
    7;11003980892069 -50 45545967;-14672752983931 -51 45545903;-14399508641493 -51 45545901;-41062\
    46914889 -51 45545839;-33651035081347 -51 45545837;879958191755 -48 45545835;480944863811 -51 \
    45545807;-53548311202413 -51 45545805;1312388145487 -50 45545803;-1554317829197 -50 45545802;7\
    899441178063 -50 45545743;45998698337147 -51 45545741;45462411403 -42 45545739;-4205139008912\
    7 -51 45545738;-22482280460497 -51 45545711;-6769401531593 -48 45545709;-57537701998991 -51 45\
    545707;3227163333485 -49 45545706;-5474658637827 -51 45545704;-1263381810215 -48 45545703;-170\
    5441071091 -47 45545647;9319138532269 -49 45545645;89111114019769 -51 45545643;-1751926678219\
    1 -50 45545642;5769335802251 -49 45545640;1553644646245 -51 45545639;1160159641159 -47 4554563\
    7;-12619578946815 -51 45545615;-40074994424901 -51 45545613;10228525687811 -50 45545611;-28658\
    71145 -48 45545610;-11515161475439 -51 45545608;-19063549052535 -49 45545607;29968074908625 -5\
    0 45545605;13756964511179 -50 45545604;-16596753667109 -51 45545583;10843509346063 -51 4554558\
    1;-2455865346829 -47 45545579;28773923638333 -51 45545578;13663200406465 -51 45545576;62830137\
    636795 -51 45545575;-34732673850779 -51 45545573;-10220999708423 -50 45545572;13865658084139 -\
    51 45545571;33862510996285 -50 45545551;153873965274171 -51 45545549;-16833820573305 -51 45545\
    547;11745933867835 -49 45545546;-129240564955 -44 45545544;27073878703353 -51 45545543;-427975\
    3504713 -51 45545541;-1511433376929 -46 45545540;99028899016435 -51 45545539;23729692312901 -5\
    0 45545538;16909615633575 -51 45545519;11062876653949 -49 45545517;24317530606675 -51 45545515;\
    -1560150417119 -49 45545514;-4106405112151 -48 45545512;8290889976041 -50 45545511;2491535986\
    0771 -51 45545509;40881911041853 -51 45545508;3453955216115 -50 45545507;-4153438056491 -48 45\
    545506;43036554935285 -51 45545505;-230854899561 -46 45544943;3235270804521 -50 45544879;-1736\
    699449423 -47 45544877;-717777788399 -51 45544815;10464534986289 -48 45544813;-475803705085 -5\
    1 45544811;3058202078441 -47 45544783;-14158981738251 -48 45544781"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 5754).take 491) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows).drop 122).take 491 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 122 491 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 5105).take 275) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows).drop 497).take 275 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 497 275 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 766
    (certificateNumeral% "117030000420920350367839779956592018557747966362272012452598650571767\
    4550842191444334852274509037547440094149410881676153446276345164841103429209029575240002\
    1581861641162781109833861260005884891051045167179221544066580385821880996454723144919531\
    2088702579711340107630890967544578920700167295487725402524221440")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 5754).take 491)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 5105).take 275) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "31000532387851 -51 45544779;3761061641995\
    7 -51 45544778;-4356730449203 -48 45544719;-59094827057971 -51 45544717;-25494056865101 -51 45\
    544715;27182842403433 -51 45544714;-3001207150547 -51 45544687;50361333380737 -51 45544685;272\
    14415677713 -50 45544683;19707871490359 -51 45544682;3435206747559 -50 45544680;-267124898923\
    7 -48 45544679;-21644978217 -47 45544623;97946221609479 -51 45544621;89312983558013 -51 455446\
    19;-19748269064539 -51 45544618;1906245101267 -48 45544616;47571373544109 -51 45544615;2989350\
    1374903 -50 45544613;61622973917373 -51 45544591;51393541239497 -51 45544589;-4977410132505 -4\
    9 45544587;1313938327563 -49 45544586;-8474186320657 -51 45544584;18514860430531 -50 45544583;\
    2003469113437 -45 45544581;12493996072639 -51 45544580;4639654826131 -49 45544559;146752817683\
    623 -51 45544557;47476411981951 -51 45544555;39475077704083 -51 45544554;5629844501535 -51 455\
    44552;-7764633309973 -50 45544551;44774226780845 -50 45544549;19197681337329 -49 45544548;4998\
    3608871155 -51 45544547;-12624474737879 -51 45544527;56196745961241 -51 45544525;-59647621871\
    1 -48 45544523;40688318760433 -50 45544522;368558996163 -51 45544520;4879052135673 -49 4554451\
    9;-52504613962199 -51 45544517;-9064304889481 -51 45544516;63071393187917 -51 45544515;-191110\
    8311361 -47 45544514;18020804305337 -49 45544463;68982514990459 -51 45544461;4317817361559 -5\
    1 45544459;7924495120837 -49 45544458;14336068718713 -50 45544456;29077122399663 -51 45544455;\
    38881411371657 -51 45544453;-28417164688095 -51 45544452;27865574752709 -51 45544451;-32104505\
    391971 -51 45544450;625206203725 -46 45543919;129601608045125 -51 45543855;-20580736147225 -4\
    6 45543853;-92816006171 -48 45543791;424594147667439 -51 45543789;139547102241569 -51 45543787;\
    -54645302506411 -51 45543759;-6702606691507 -48 45543757;32903953579025 -51 45543755;17416182\
    496197 -50 45543754;-18966843547465 -51 45543695;-251169026836199 -51 45543693;-9781582118255 \
    -48 45543691;-119022645069305 -50 45543690;-5101398615543 -51 45543688;-27508351586459 -49 455\
    43663;200322980392585 -51 45543661;9572746597463 -51 45543659;-36348759606937 -47 45543658;156\
    254444248377 -50 45543656;-16978711269305 -49 45543655;-8551977341257 -49 45543599;59713183291\
    6827 -51 45543597;121192113334957 -50 45543595;-218589127042319 -50 45543594;80205894589095 -4\
    8 45543592;-622429425957407 -51 45543591;-198548736316083 -51 45543589;-95893816473 -51 455435\
    67;-35333132310151 -49 45543565;265092076584351 -51 45543563;-245648384557969 -50 45543562;-27\
    4978046352767 -51 45543560;-491816485067133 -51 45543559;-34181305541547 -51 45543557;-1247319\
    74904701 -50 45543556;-68635123418493 -50 45543535;-384612542031 -45 45543533;157315073048647 \
    -51 45543531;-2954261043741 -49 45543530;-2046979652807 -45 45543528;-182919030131693 -51 4554\
    3527;398044806559879 -51 45543525;-99807461598491 -51 45543524;-48268907893209 -50 45543523;61\
    638257911793 -50 45543503;956246664247881 -51 45543501;151156483284833 -51 45543499;-190204629\
    093649 -51 45543498;1247514100887 -45 45543496;12790129361161 -47 45543495;-214186604334331 -5\
    0 45543493;-517548754361105 -51 45543492;188717587989 -48 45543491;-4737440255689 -49 45543490;\
    -61453467206795 -51 45542895;-9697821689705 -49 45542831;-60966553419899 -50 45542829;-581727\
    5964573 -50 45542767;-110155945075285 -51 45542765;-4785888299299 -49 45542763;-3029504104091\
    3 -50 45542735;-77638067670495 -51 45542733;-41812099874225 -51 45542731;-33325701469719 -50 4\
    5542730;27235586379663 -50 45542671;-4365781805907 -49 45542669;-21363455270171 -50 45542667;-\
    9885500822561 -48 45542666;33326166946705 -51 45542639;-10542410363437 -50 45542637;-941948496\
    69497 -51 45542635;-75642480051673 -51 45542634;-9924474672731 -49 45542632;-44949958668183 -5\
    1 45542631;21632519737537 -49 45542575;-13424957469615 -50 45542573;121158661381 -49 45542571;\
    -39567572160217 -51 45542570;20049405074951 -51 45542568;-25050393875619 -51 45542567;72145891\
    195837 -51 45542565;1360672056813 -49 45542543;31392527976453 -51 45542541;-24307305367629 -5\
    1 45542539;-26158216431761 -50 45542538;4313825403795 -49 45542536;-72786413131 -44 45542535;5\
    3827491543173 -51 45542533;8437397313935 -49 45542532;-290235518289 -43 45542511;7034211143569\
    7 -51 45542509;6947619438031 -50 45542507;47929847507123 -51 45542506;9221105737105 -51 455425\
    04;-3769109537265 -50 45542503;-11233882716443 -51 45542501;-136800723426471 -51 45542500;-193\
    37631944823 -51 45542499;-178188504497 -46 45542447;-15317749906683 -51 45542445;-130677180448\
    69 -51 45542443;-23658581750033 -51 45542442;6247539721371 -50 45542440;-19727848682717 -50 45\
    542439;20332781671279 -51 45542437;-4231940334233 -51 45542436;-516027008045 -50 45542435;3981\
    61522523 -51 45542433;336593587801 -51 45542415;-43520653603613 -51 45542413;-72070759084687 -\
    51 45542411;-54453795487483 -51 45542410;-27204980065327 -51 45542408;-3856149423159 -49 45542\
    407;23041212849327 -51 45542405;15611745990761 -50 45542404;-6997735011401 -51 45542403;305849\
    07491761 -51 45542401;4457671110371 -50 45541871;-23843205861077 -51 45541807;-19903715532019 \
    -49 45541805;-87860793025805 -51 45541743;-168815066143901 -51 45541741;5178098696763 -51 4554\
    1739;-4267253089349 -46 45541711;97971976544181 -51 45541709;23525643940247 -50 45541707;-4385\
    6080709549 -50 45541706;3019603764307 -46 45541647;-1167629253439 -48 45541645;-5522318693026\
    3 -50 45541643;-79829890990953 -51 45541642;-46692309115797 -51 45541615;-151241136371115 -51 \
    45541613;59850464716839 -51 45541611;713297502829 -50 45541610;-76119515423143 -51 45541608;45\
    411311122341 -49 45541607;-41251136399997 -50 45541551;-86647889576549 -50 45541549;-585136892\
    5457 -49 45541547;-180277449536149 -51 45541546;-28757261575249 -49 45541544;-22940001639573 -\
    50 45541543;13810630345283 -50 45541541;-108958825858127 -50 45541519;-6049088258401 -51 45541\
    517;295562621626089 -51 45541515;63907098393361 -50 45541514;-2061521906703 -49 45541512;46706\
    7792031007 -51 45541511;341220272614603 -51 45541509;125586599819037 -50 45541508;130549180921\
    9 -48 45541487;43053540464499 -51 45541485;63072700011175 -51 45541483;159481971852269 -51 455\
    41482;-56917938082603 -51 45541480;125542126486125 -51 45541479;-40452734275913 -51 45541477;1\
    444515676499 -49 45541476;-14927320121647 -49 45541475;-177892897462849 -51 45541423;-27937267\
    162001 -48 45541421;-145197680097587 -51 45541419;-8496354986439 -50 45541418;-19118228837611\
    9 -50 45541416;-32919772378301 -49 45541415;39147921901331 -50 45541413;18699093543419 -47 455\
    41412;119292457591207 -51 45541411;-1360550797267 -51 45541409;-11933256683645 -50 45540847;16\
    7959904936599 -51 45540783;4670337905129 -49 45540781;14966308606669 -49 45540719;-17498570683\
    535 -50 45540717;91765373368679 -51 45540715;-183068035103557 -51 45540687;-228598028074983 -5\
    1 45540685;-162931708599 -41 45540683;-5639087754967 -51 45540682;-29205890736699 -51 45540623;\
    -161973476422059 -51 45540621;-27386129164651 -50 45540619;-51024077550029 -51 45540618;-2050\
    03325472867 -50 45540591;-72192330181129 -48 45540589;-762886879659051 -51 45540587;-670082357\
    27521 -50 45540586;-116216144817055 -51 45540584;-41365435784707 -49 45540583;-295355189405 -4\
    6 45540527;143099052895615 -50 45540525;261375308357783 -50 45540523;-110994926467169 -49 4554\
    0522;-40466173210191 -50 45540520;-470685606922569 -51 45540519;164725104640887 -51 45540517;-\
    151306629689313 -50 45540495;82037628408079 -50 45540493;-81621617569103 -50 45540491;-3256229\
    27854481 -51 45540490;-214953759813399 -51 45540488;-138243836085669 -50 45540487;314875249332\
    827 -51 45540485;12339407499881 -48 45540484;-11125429047547 -50 45540463;63422564115967 -51 4\
    5540461;-229237549581239 -51 45540459;30994812506381 -48 45540458;-65316560066195 -50 45540456;\
    -183732879866563 -51 45540455;-131007556540175 -51 45540453;-1581908495405 -48 45540452;88217\
    913985019 -51 45540451;-928153458407623 -51 45540367;-156304063992185 -49 45540365;-4521158541\
    7181 -48 45540363;-1456413129343 -45 45540362;-100612655343937 -51 45540360;-51882118738643 -5\
    0 45540359;-472976346542105 -51 45540357;-410655929224691 -51 45540356;-221156853625563 -51 45\
    540355;14800380193209 -51 45539823;-94698067914103 -49 45539759;-454789053745407 -50 45539757;\
    -627990177124123 -50 45539695;193579240098695 -51 45539693;-130338380717865 -49 45539691;-1542\
    343903912167 -51 45539663;-154930733233423 -48 45539661;-2225135201832799 -51 45539659;1328007\
    7674005 -48 45539658;-384401971723125 -51 45539599;-31829289184941 -48 45539597;-2879182646388\
    11 -51 45539595;62455405750081 -51 45539594;49453448139465 -51 45539592;-692053205764267 -51 4\
    5539567;10445891750841 -46 45539565;-1456334166490419 -51 45539563;-431537659923469 -50 455395\
    62;1261584639139459 -51 45539560;365691458513451 -51 45539559;-432075459048403 -50 45539503;-1\
    22766584266961 -49 45539501;517849806768883 -51 45539499;76551886893017 -51 45539498;-19763651\
    7212275 -51 45539496;-329655429542555 -50 45539495;-16198719964739 -48 45539493;-9168279397314\
    3 -49 45539471;18226557223349 -50 45539469;170181911076817 -50 45539467;-1151987573396629 -51 \
    45539466;66526691586317 -51 45539464;528792146809467 -50 45539463;-625578355476729 -50 4553946\
    1;320833652780717 -50 45539460;-296623443794557 -51 45539439;215493890864437 -51 45539437;-145\
    505477672823 -49 45539435;-46483616193505 -50 45539434;-147658915977267 -50 45539432;766553252\
    585539 -50 45539431;-25699229480623 -49 45539429;-57330254849733 -49 45539428;-20311061539604\
    9 -50 45539427;5541919671679 -51 45538799;269584680505 -51 45538735;4031836050993 -51 45538733;\
    -13946057355325 -51 45538671;-6065206289157 -51 45538669;-5889260487973 -51 45538667;-5339610\
    785259 -49 45538639;-46222680907915 -51 45538637;3808983418111 -51 45538635;2922499215349 -49 \
    45538634;7017932941749 -50 45538575;-720540523061 -51 45538573;1192508961737 -49 45538571;-117\
    99288072511 -50 45538570;2523655395675 -49 45538543;12526203474897 -51 45538541;-890361933447 \
    -50 45538539;-15255370867647 -51 45538538;1550387575377 -50 45538536;561411851967 -48 45538535;\
    -130084614167 -48 45538479;-28573411275013 -50 45538477;-12036691933657 -50 45538475;-2396036\
    695017 -48 45538474;-1846641104253 -49 45538472;-14797351869279 -50 45538471;13374138045019 -5\
    1 45538469;-13890784777105 -50 45538447;-32246215587231 -51 45538445;-21569980194947 -51 45538\
    443;2128890879 -40 45538442;-4157772240915 -50 45538440;-2915885900021 -51 45538439;2439441308\
    695 -47 45538437;-16056025231635 -51 45538436;4340351201877 -50 45538383;4288213688537 -49 455\
    38381;-3195417407727 -51 45538379;24454071498523 -51 45538378;-20119266943015 -51 45538376;-25\
    89542615591 -50 45538375;1059709453049 -50 45538373;-14368134223689 -50 45538372;3441192069906\
    7 -51 45538370;-7788431947753 -50 45538351;-3895964057831 -50 45538349;1296683168423 -49 45538\
    347;2013899162281 -49 45538346;13670875107461 -51 45538344;13150030344205 -51 45538343;-684872\
    3402601 -50 45538341;-1890316107887 -50 45538340;-3197427772677 -50 45538338;-7652162803063 -5\
    1 45538319;18663440272127 -50 45538317;-1072308822201 -50 45538315;-866840565399 -51 45538314;\
    -8518063736261 -51 45538312;4432450675857 -49 45538311;-3730393062813 -51 45538309;-6555615062\
    223 -50 45538308;-21012340733289 -51 45538306;2296423910317 -51 45538305;20493670216989 -50 45\
    537775;12504095097673 -49 45537711;9160018250145 -51 45537709;9778463460933 -51 45537647;-3845\
    544848505 -50 45537645;879958191755 -48 45537643;-14207677474229 -48 45537615;-64162257467231 \
    -50 45537613;3936697596739 -50 45537611;36175691882053 -51 45537610;44724377011325 -51 4553755\
    1;-1811287345959 -45 45537549;41701022096065 -51 45537547;-64333735198129 -49 45537546;-805631\
    95883585 -50 45537544;4545180059565 -50 45537519;20023013751035 -50 45537517;31905501679797 -5\
    1 45537515;17504230449155 -51 45537514;60312237692985 -51 45537512;-1263381810215 -48 45537511;\
    4865439129331 -50 45537455;54710793356551 -51 45537453;96333545110425 -51 45537451;-486477725\
    44017 -51 45537450;74373297397599 -51 45537448;69255119686307 -51 45537447;27316128346265 -51 \
    45537445;-30169704750647 -49 45537423;-14221919739009 -48 45537421;62577133175235 -51 45537419;\
    -64629784726863 -50 45537418;-11475364546049 -46 45537416;-30445520763397 -50 45537415;-33233\
    0599445449 -51 45537413;-19912778139041 -48 45537412;9549869220599 -49 45537359;14949118615135\
    1 -51 45537357;31175579080361 -51 45537355;-25058849663743 -51 45537354;30426992476849 -51 455\
    37352;-11210542081173 -49 45537351;-41527070677499 -50 45537349;-104982875976463 -51 45537348;\
    -722093818743 -47 45537346;9549512980079 -47 45537327;-11732870137527 -50 45537325;53638571928\
    907 -51 45537323;74400291617241 -50 45537322;-99467571165177 -50 45537320;62016946158405 -51 4\
    5537319;-188765746920397 -51 45537317;-953778773765639 -51 45537316;-3844623530153 -50 4553731\
    4;-120618754418575 -51 45537313;-11607644919633 -51 45534639;-27708803708277 -49 45534637;-131\
    152997151995 -51 45534573;-4785888299299 -49 45534571;-56923381814505 -51 45534383;-1875461336\
    0127 -50 45534381;-43163370797839 -50 45534379;-4853788411889 -50 45534378;-33325701469719 -5\
    0 45534373;-1090400505619 -47 45534351;3241543824169 -50 45534349;-18848509595747 -50 45534347;\
    -15320607063047 -51 45534346;-2809234944525 -50 45534344;-9885500822561 -48 45534341;-3712493\
    3813921 -50 45534255;-52374220022829 -51 45534253;-54440953545889 -50 45534251;-253697637523 -\
    44 45534250;9055098045965 -51 45534248;-17402394844125 -51 45534247;-75642480051673 -51 455342\
    45;-9924474672731 -49 45534244;-44949958668183 -51 45534241;-2912533098985 -47 45534221;-24054\
    910004959 -51 45534219;-54453795487483 -51 45534213;-27204980065327 -51 45534212;-385614942315\
    9 -49 45534209;6193178460941 -50 45533615;-9817001746525 -49 45533613;-284986529153887 -51 455\
    33549;5178098696763 -51 45533547;-4979222758293 -45 45533359;-100582670237711 -50 45533357;-26\
    0806024510081 -51 45533355;5182877689461 -48 45533354;46107802246605 -50 45533349;-20808910467\
    331 -48 45533327;-72007769351905 -51 45533325;-119051519703605 -49 45533323;-98991280990793 -5\
    1 45533322;-15854114526323 -47 45533320;-124104430049883 -50 45533317;10324312349249 -49 45533\
    316;-105096127755639 -51 45533231;-277985085722469 -51 45533229;-68893179496421 -51 45533227;-\
    468325837118863 -51 45533226;-1006434493772315 -51 45533224;-185372749058737 -51 45533223;-662\
    65722724833 -50 45533221;-16138830935543 -49 45533220;-110378030993133 -51 45533217;-770232305\
    09681 -51 45530543;-23915315988813 -50 45530541;684405452579 -48 45530479;-26043014649207 -50 \
    45530477;16985913220161 -51 45530475;26937844623699 -50 45530447;-22292350700791 -49 45530445;\
    18089750671717 -49 45530443;14163015269105 -50 45530442;-47615509892091 -51 45530383;-17109486\
    486295 -50 45530381;10697033716669 -50 45530379;-38220333390475 -51 45530378"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 6245).take 383) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows).drop 101).take 383 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 101 383 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 5380).take 443) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows).drop 260).take 443 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 260 443 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 826
    (certificateNumeral% "283808189971159568043763644867542609392861884022379043139498287892727\
    5977691708011364044852631847079565273507218722280619760733650405919770017184831944584398\
    0545532154559429270629211729930347833360632742189381444204565835315556080188214462605317\
    747621162248071060991648758423632275002602090339352821364074118")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 6245).take 383)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 5380).take 443) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1003827330653 -49 45530351;-1081887887781\
    5 -51 45530349;13258193369355 -49 45530347;24478332932383 -51 45530346;1163458225435 -51 45530\
    344;-9096083834577 -51 45530343;-4318958664909 -49 45530287;-25589115694575 -51 45530285;47054\
    58730847 -51 45530283;-4638199758823 -48 45530282;19703034542849 -51 45530280;5623887372945 -4\
    8 45530279;1147299367783 -50 45530277;12652718481961 -50 45530223;-31770155404485 -51 45530221;\
    -3903366452529 -50 45530219;-2546769841405 -51 45530218;693063284101 -49 45530216;63866179195\
    81 -50 45530213;5950908819399 -51 45530211;338469714753 -47 45530191;23009948903 -43 45530189;\
    -6591614675459 -51 45530187;25714522020615 -51 45530186;-8600103030447 -51 45530184;4436055585\
    743 -50 45530183;-594562387233 -51 45530181;4787674874335 -51 45530179;-19986793552349 -51 455\
    30159;-3548629152613 -48 45530157;-2902684800595 -49 45530155;-4023380880939 -49 45530154;8137\
    059822213 -49 45530152;-9364739464151 -50 45530151;-496907042705 -49 45530149;-35462046174529 \
    -51 45530147;19110205030115 -51 45530146;-10181843696859 -50 45530145;10877428960203 -50 45530\
    127;-1141454513755 -51 45530125;12971857592815 -51 45530123;-9626060354277 -51 45530122;-37782\
    49314375 -50 45530120;-1321821435099 -51 45530119;1623406177047 -50 45530117;-8669162067861 -5\
    1 45530115;5362430804059 -50 45530114;-13370450985601 -51 45530113;12013038260469 -51 45529519;\
    -32917856676837 -51 45529517;-1280938397467 -49 45529455;52805620851847 -50 45529453;-1772368\
    6724213 -51 45529451;38021413639407 -49 45529423;-198398256246881 -51 45529421;59912917867729 \
    -50 45529419;125636651229455 -51 45529418;-13323908060847 -51 45529359;-10896478780747 -51 455\
    29357;-124115786993119 -51 45529355;-264166601593539 -50 45529354;16350406116209 -50 45529352;\
    -30541754482133 -51 45529327;-12881153175073 -47 45529325;-33835417954219 -50 45529323;-362752\
    58997215 -50 45529322;-6732316332215 -50 45529320;-11471410665369 -49 45529319;78625654599287 \
    -50 45529263;118383431421379 -51 45529261;12187460512891 -48 45529259;-141154527651825 -51 455\
    29258;-66293799055149 -51 45529256;-11490646930833 -51 45529255;-34052971106963 -50 45529253;2\
    1444941011959 -51 45529199;83077656666041 -50 45529197;-13179063058549 -51 45529195;-161268417\
    674215 -51 45529194;41350503234853 -51 45529192;-40972734723529 -50 45529191;559137431281 -44 \
    45529189;-27588494232285 -51 45529187;-25852431497463 -51 45529167;167984757710745 -51 4552916\
    5;13478517316023 -50 45529163;-23742116978813 -49 45529162;199326162318743 -51 45529160;-16142\
    642244527 -51 45529159;-2940012984815 -50 45529157;14099427132501 -49 45529155;10197686866102\
    3 -51 45529135;124353235750483 -50 45529133;105056445487431 -51 45529131;-67973792574743 -49 4\
    5529130;17964443756641 -49 45529128;42104700328473 -51 45529127;41566046095607 -50 45529125;-3\
    4614898147969 -51 45529123;88432017641 -46 45529122;68862451049781 -50 45529121;6942957886671 \
    -51 45528495;157954576481319 -51 45528493;-3108340043259 -51 45528431;11504441029167 -49 45528\
    429;-2983604777495 -50 45528427;101503481674151 -51 45528239;89263084817193 -51 45528237;-4288\
    00356561 -48 45528235;-5196105732037 -50 45528234;115998840259911 -51 45528229;-4617664282777 \
    -51 45528173;26476220632125 -51 45528171;85313136344467 -51 45528170;35881159916843 -49 455281\
    65;98921781474011 -51 45528143;6671328303613 -50 45528141;40273466092199 -51 45528139;55963503\
    970153 -51 45528138;10238163138571 -48 45528136;72619769442419 -51 45528135;14593404334809 -4\
    8 45528133;2212041008103 -48 45528131;26445619334443 -51 45528130;2179349576533 -50 45528079;1\
    0067185633255 -51 45528077;-4795134410761 -50 45528075;3411144470311 -48 45528069;257994401952\
    13 -50 45528067;5063070532577 -50 45528066;-4980705183161 -48 45527471;-49614916751087 -51 455\
    27469;35236338317557 -50 45527407;-1128005784127 -46 45527405;-8908924118027 -47 45527403;-140\
    225707702973 -51 45527215;-28888959518009 -48 45527213;-308800992399349 -51 45527211;-20503656\
    6185913 -51 45527210;-46830182044513 -50 45527205;52519609759571 -51 45527149;12482209572441 -\
    51 45527147;-2234078040471 -47 45527146;-9862816615009 -51 45527141;-12648200003265 -49 455271\
    19;-289334320564167 -51 45527117;-39895792838917 -49 45527115;-187639076579893 -50 45527114;41\
    008467034307 -51 45527112;-31312356959231 -50 45527111;-264961027791995 -51 45527109;-45941889\
    224051 -50 45527107;-155362911701947 -51 45527106;-2662343588227 -50 45481455;-57409338616435 \
    -49 45481295;3946884216963 -51 45481293;-24243326986741 -51 45481290;-31584724058737 -49 45481\
    231;-75709723246751 -51 45481229;-14702041112293 -48 45481227;-212135525107947 -51 45481226;-3\
    3589685939235 -51 45481224;-151603938522921 -51 45481167;-111427820124497 -51 45481162;-163780\
    55562647 -47 45481160;-11743498337517 -49 45481158;315229977319601 -51 45481103;6171249862001 \
    -47 45481101;14827511739021 -49 45481099;47362716801885 -51 45481098;109319918255841 -50 45481\
    096;-4373351252347 -49 45481094;-17421159756909 -51 45481093;13495472449317 -50 45481092;21642\
    5959046273 -51 45481039;-123550732451837 -51 45481037;42820806025323 -50 45481035;75625900271\
    3 -47 45481034;60183484099343 -51 45481032;69862077188649 -51 45481030;6346649128073 -51 45481\
    029;8041423778641 -49 45481028;-708544123745 -51 45481027;1403094713083 -48 45481026;-85470631\
    221459 -51 45480975;-22507928604757 -50 45480973;-24558439164867 -51 45480971;10383706791585 -\
    49 45480970;2145201160729 -51 45480968;-7259682384223 -49 45480966;34211062334213 -51 45480965;\
    -18283826229137 -51 45480964;-10299138400259 -50 45480963;3749632560667 -49 45480962;-6081202\
    681201 -49 45480961;-39597251147091 -51 45480960;39259825091669 -51 45479407;-127468414894931 \
    -49 45479343;-110191934124039 -51 45479341;-200418232580887 -51 45479279;-104021733464867 -49 \
    45479277;-232055677045615 -51 45479275;104298273118023 -50 45479247;4298628694361 -50 45479245;\
    -16304283138363 -50 45479243;-24982877088383 -49 45479242;-87675203530483 -51 45479183;-54265\
    2851799 -43 45479181;-89012057210485 -49 45479179;317756146641051 -51 45479178;26785477653195 \
    -51 45479176;470295003639373 -51 45479119;-122588630397001 -50 45479117;-113748960298331 -51 4\
    5479115;152460142167313 -50 45479114;251517247012895 -51 45479112;48521740657551 -49 45479110;\
    382324877587393 -50 45479087;249547929961347 -51 45479085;60706660818717 -49 45479083;44834008\
    782573 -50 45479082;284082256180619 -51 45479080;24226451957065 -49 45479078;22147947180809 -4\
    9 45479077;195743110079599 -49 45479055;140651523839895 -50 45479053;44858876134407 -50 454790\
    51;5170604458359 -47 45479050;162164632938577 -50 45479048;185672020763463 -51 45479046;393332\
    56595467 -50 45479045;-13264221171051 -51 45479044;12170407632099 -47 45479023;17504994451675 \
    -51 45479021;110980915337599 -51 45479019;29971003509163 -50 45479018;-4422005478425 -48 45479\
    016;16019171635523 -49 45479014;-44585603517279 -51 45479013;11402571666877 -48 45479012;44807\
    51775113 -48 45479011;353498673321159 -50 45478991;115106215620341 -50 45478989;3108313398694\
    9 -50 45478987;-5138699105991 -46 45478986;421048553668979 -51 45478984;70052422027481 -50 454\
    78982;3748955228321 -47 45478981;-75507425300901 -51 45478980;40627298347991 -50 45478979;8510\
    060325735 -51 45478978;19088500989769 -47 45478927;32319825480605 -49 45478925;54450518645697 \
    -51 45478923;10908085953439 -51 45478922;320209345583113 -51 45478920;184408818397551 -51 4547\
    8918;-19448259573489 -49 45478917;-116777639107057 -51 45478916;-61998223535695 -51 45478915;-\
    70182055783989 -51 45478914;-7887532377525 -49 45478912;-5309020813233 -50 45478383;6019207243\
    58984706117 -76 45478223;5372192581505599672279 -75 45478221;7362856339672850617779 -76 454782\
    18;6945815300952138133059 -77 45478159;-2567301690654278621713 -77 45478157;-76281970059833763\
    26633 -75 45478155;-20422114824428292697321 -77 45478154;-2143647905020411067653 -76 45478152;\
    24727489942577018841855 -76 45478095;24475795699977770317293 -77 45478090;32956055622238990270\
    81 -76 45478088;12893205248222894592751 -77 45478086;45222415096748609238931 -75 45478031;1803\
    1973033893088490919 -76 45478029;66696351537167123462173 -76 45478027;-7181569575565357764353 \
    -77 45478026;91939071235023164344047 -77 45478024;81868873545848204159715 -77 45478022;-239447\
    625929030440681 -71 45478021;19193661237869649760593 -77 45478020;119451036543666059701927 -7\
    7 45477967;25386168883445853512049 -77 45477965;1362313986446390641319 -74 45477963;-290066068\
    88163622464237 -77 45477962;16634271711271705447015 -75 45477960;65100387116502345003899 -77 4\
    5477958;-10283556626831905889107 -76 45477957;-2306995704781497038499 -74 45477956;-3182088409\
    376402148665 -77 45477955;-956013280968222886219 -75 45477954;2154377728307 -46 45473263;-2119\
    86191889041 -51 45473199;-84365566597339 -51 45473197;-17587179259043 -48 45473135;-2116110316\
    57289 -51 45473133;-33589685939235 -51 45473131;-12404971549389 -48 45473103;-43788154406617 -\
    50 45473101;13122832831891 -49 45473099;-38284304090187 -50 45473098;-69691070037825 -50 45473\
    039;-7620202214503 -47 45473037;-208352075977669 -51 45473035;14990219449619 -50 45473034;-786\
    16853067921 -51 45473032;-36585807183093 -50 45472975;-56414102110245 -50 45472973;-2297877951\
    35 -43 45472971;-41694702313629 -51 45472970;-274077823864595 -51 45472968;8131797256521 -51 4\
    5472966;-35169288068191 -50 45472943;12164359732343 -51 45472941;121979271221631 -51 45472939;\
    80304923129831 -50 45472938;-10144566197163 -49 45472936;-19952914192261 -50 45472934;20141058\
    385369 -51 45472933;16885762044047 -47 45472911;82779686149685 -50 45472909;159945998661725 -5\
    0 45472907;15981857314001 -49 45472906;257761454194213 -51 45472904;1322185210231 -46 45472902;\
    -1099155990087 -51 45472901;44622671933255 -50 45472900;19588430300919 -50 45472847;-43934950\
    240299 -51 45472845;45819422718043 -51 45472843;17178721583227 -51 45472842;-56284678820605 -5\
    1 45472840;7189833411843 -48 45472838;-10126069800893 -49 45472837;-40667728936623 -50 4547283\
    6;-23399841777249 -50 45472834;-107610514133901 -51 45472815;16674161987323 -51 45472813;56383\
    833585531 -51 45472811;-11557582215189 -51 45472810;-9487177746495 -50 45472808;391462751951 -\
    50 45472806;20339826643997 -51 45472805;-9610605365215 -49 45472804;37241829629743 -50 4547280\
    2;3835587175051 -49 45472783;-46251484661229 -51 45472781;14399508626137 -48 45472779;60239054\
    16517 -49 45472778;-36477684789097 -50 45472776;1320902835375 -51 45472774;15737214727225 -50 \
    45472773;-32209752245821 -50 45472772;-4202896173909 -51 45472770;5888973000477 -49 45472769;-\
    45459600306063 -51 45472768;5260735115737 -48 45472239;-164687427324083 -51 45472175;827845812\
    5805 -51 45472173;-331119006899765 -51 45472111;17574383845363 -50 45472109;26785477653195 -5\
    1 45472107;-146362676818291 -50 45472079;-706943823536659 -51 45472077;31796063664561 -49 4547\
    2075;14897838570781 -51 45472074;-305299852157657 -49 45472015;-799062041775289 -51 45472013;-\
    662596677535959 -51 45472011;-336926882451943 -51 45472010;377586217207801 -51 45472008;466873\
    458421779 -51 45471951;305484427084059 -51 45471949;32989316777613 -49 45471947;4635687414685 \
    -49 45471946;-2095188196457 -45 45471944;79930232588857 -50 45471942;-661036885756717 -51 4547\
    1919;-646853361422953 -51 45471917;-212747072248179 -51 45471915;101863694788755 -50 45471914;\
    -408932279974973 -50 45471912;-151316617670667 -51 45471910;24681042174205 -50 45471909;262921\
    99764559 -48 45471887;21339419530723 -49 45471885;-303287255765415 -51 45471883;1318019008885\
    5 -48 45471882;159382992286129 -50 45471880;28514959750093 -51 45471878;485308398132001 -51 45\
    471877;43372407449239 -51 45471876;-40297598117047 -51 45471823;-306075544163977 -51 45471821;\
    -167425680590191 -51 45471819;-222492202670851 -51 45471818;-69934050730299 -48 45471816;-2893\
    6168720239 -50 45471814;16770812870861 -49 45471813;-23276069503135 -49 45471812;-839932185888\
    63 -51 45471810;275648730790273 -50 45471791;149429495158427 -51 45471789;140309462722669 -50 \
    45471787;-19571229325395 -51 45471786;4422229683877 -46 45471784;100079713536749 -50 45471782;\
    -122043426896935 -51 45471781;11695779008045 -48 45471780;-82379390341545 -50 45471778;-163273\
    903390773 -51 45471151;-40746432109293 -51 45471149;-338676237063277 -51 45471085;-23205567704\
    5615 -51 45471083;-6909619931069 -50 45470895;20231878952173 -47 45470893;227774494426351 -51 \
    45470891;-18364248741643 -51 45470890;-101631807473497 -50 45470885;859969369351489 -51 454708\
    63;193188327153459 -51 45470861;-762669999738145 -51 45470859;-52156437535105 -51 45470858;423\
    671006285867 -51 45470856;36747591863221 -50 45470853;-80541231557851 -51 45470852;30504967158\
    9143 -50 45470799;233149161703197 -50 45470797;-191666842547067 -50 45470795;1963639979943 -4\
    6 45470794;466444597946507 -51 45470792;210412448814649 -51 45470790;145318065088583 -51 45470\
    789;11733962335783 -50 45470788;-1057803805 -51 45470786;58216721195799 -49 45470733;-12725906\
    389409 -48 45470731;-154092747931891 -51 45470725;158383545691689 -50 45470724;-7326422871064\
    1 -51 45470722;24903186613173 -51 45470720;-35843621139847181998813 -75 45470127;-254171109014\
    63221396459 -77 45470125;-42771981868937370236565 -76 45470061;-2143647905020411067653 -76 454\
    70059;-71512076149781557997805 -76 45469871;-51111809865325504560901 -75 45469869;-36571412439\
    058033588425 -76 45469867;-1600938711537750230139 -77 45469866;-4615270532378237884095 -77 454\
    69861;-29610433230827992462633 -75 45469839;4999917916908024073483 -75 45469837;-4274730123508\
    9088537351 -75 45469835;-5191981221930139659959 -73 45469834;4032314221334372603631 -76 454698\
    32;1741924036139044808831 -76 45469829;128666588089880737094509 -77 45469828;68056224885326904\
    842713 -76 45469775;-158043843247970679841665 -77 45469773;-56460732563923227023365 -77 454697\
    71;-12663429524204946387085 -75 45469770;88613801998108748366085 -77 45469768;2840430740442532\
    7960043 -77 45469766;-46764024724865378272361 -77 45469765;-44738855008530733341077 -77 454697\
    64;13626945497603481524151 -77 45469762;-7075001497609 -49 45469167;-98292485393615 -50 454690\
    07;-42081486250397 -51 45469005;-130335640323945 -51 45469002;1913976846185 -50 45468943;60889\
    19203929 -51 45468941;-7853120299785 -48 45468939;25419548525097 -51 45468938;-39546328386503 \
    -50 45468936;27880583709719 -49 45468879;-4240272649407 -49 45468874;1198204354313 -46 4546887\
    2;55105790606589 -51 45468870;38462111200903 -51 45468815;110381731378999 -51 45468813;9536770\
    0700595 -50 45468811;131191071955827 -51 45468810;103522971152799 -51 45468808;59998153734145 \
    -50 45468806;27182842403433 -51 45468805;37610616419957 -51 45468804;194573041261345 -51 45468\
    687;32384279595709 -50 45468685;204640085712349 -51 45468683;-18891318820691 -50 45468682;6048\
    1605116097 -51 45468680;64916564998295 -51 45468678;19284196989233 -50 45468677;4838000892778\
    5 -51 45468676;29077122399663 -51 45468673;-2671248989237 -48 45468672;-12930566840073 -50 454\
    15919;12442407356081 -50 45415759;-76304132731895 -51 45415757;874640044319 -47 45415754;23374\
    345381167 -49 45415695;-17671656578213 -50 45415693;-6847679113401 -50 45415691;3591048390793\
    9 -50 45415690;-2510242113137 -47 45415688;40726307093133 -51 45415567;28823998769805 -51 4541\
    5565;-4548563365901 -48 45415563;46801801548169 -50 45415562"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 6628).take 442) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows).drop 484).take 442 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 484 442 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 5823).take 246) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows).drop 191).take 246 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 191 246 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 688
    (certificateNumeral% "119670652131183008547270002395152373977984593546448959381257477532730\
    0849597083830450509828490244057215236162357719296303342158443497437900318214068465641566\
    9702904309992576817715504743395243205120853834548384338200271197492135447020420216490212\
    6790967129532518423758589602570999685045755570545072082877326677")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 6628).take 442)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 5823).take 246) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "968994203141 -46 45415560;-4658400085681 \
    -49 45415557;21925844736605 -51 45415556;-1534542368303 -48 45415503;19709977483013 -51 454155\
    01;-15485387292491 -50 45415499;-44497375142323 -51 45415498;21081054179531 -51 45415496;-5973\
    317404747 -51 45415493;44645363296123 -50 45415492;-26059639095979 -51 45415491;-2381350800427\
    9 -51 45415490;-24065509912581 -51 45415439;29890689634767 -51 45415437;-16654375724631 -49 45\
    415435;22035205687553 -49 45415434;2749447033033 -49 45415432;-2636974328041 -51 45415429;-625\
    9958888227 -49 45415428;-3610895640259 -50 45415427;578720858595 -48 45415426;-448952331519 -5\
    1 45415425;-24032318408413 -51 45415424;5648547354557 -48 45413871;25631648049641 -50 45413807;\
    34439515894151 -51 45413805;22144555825607 -49 45413743;51334469446297 -51 45413741;-77146093\
    69259 -49 45413739;78256848735157 -51 45413711;2791984411407 -47 45413709;-60726204710799 -51 \
    45413707;21147082965587 -51 45413706;-23784174946337 -50 45413647;11154461700585 -49 45413645;\
    130807997173437 -51 45413643;36385282701835 -50 45413642;-15421466292521 -51 45413640;41621647\
    414897 -50 45413551;243237122244627 -51 45413549;11115410556799 -50 45413547;42065901458455 -5\
    1 45413546;36645167895945 -50 45413544;88098017528393 -51 45413541;38871115319335 -50 45413519;\
    -1794926974679 -48 45413517;4379397071797 -47 45413515;11544223233189 -51 45413514;-104462601\
    1743 -51 45413512;120249523138349 -50 45413509;-9624177733097 -50 45413508;5076964217655 -50 4\
    5413487;17671959823249 -51 45413485;-15123045103907 -49 45413483;31701123488115 -51 45413482;-\
    12865062065531 -51 45413480;-69545659782085 -51 45413477;16658516418675 -48 45413476;251524845\
    03501 -50 45413475;-67056775402689 -51 45413455;-77197430888407 -51 45413453;46469490940673 -5\
    1 45413451;-7615636488007 -47 45413450;-58269835172819 -51 45413448;32842973900453 -50 4541344\
    5;-19039865948825 -51 45413444;24533881050703 -49 45413443;-11101299591179 -51 45413442;-16014\
    977718919 -50 45413391;30464029833217 -51 45413389;-99093010600895 -51 45413387;-1068339462629\
    9 -50 45413386;-21945370430467 -51 45413384;-6659271806529 -49 45413381;-12734381389979 -49 45\
    413380;-12336516087865 -50 45413379;6292583079519 -51 45413378;43036554935285 -51 45413376;-63\
    568684806029 -51 45412847;-45134124296443 -51 45412687;-100461990019897 -51 45412685;-35843326\
    8478455 -51 45412682;224947185140155 -51 45412623;-160269611697967 -51 45412621;28261784063267\
    1 -51 45412619;-61191582617033 -50 45412618;13744789359067 -50 45412616;-2284074296479 -48 454\
    12495;-206684411632717 -50 45412493;131587291058975 -48 45412491;-147032980826917 -51 45412490;\
    -57797877740599 -51 45412488;-174966680606353 -50 45412485;-163761770666915 -51 45412484;-960\
    23621546889 -50 45412431;364258487308503 -51 45412429;-56410833376465 -49 45412427;-2668888452\
    49559 -51 45412426;-328103283421681 -51 45412424;-46385805464399 -49 45412421;-96403651018239 \
    -50 45412420;36333172380659 -51 45412419;-8311777864455 -50 45412418;24623670401555 -49 454077\
    27;92709629417637 -51 45407663;11102641942865 -50 45407661;10507122412815 -47 45407599;3081567\
    920911 -49 45407597;-71401584569581 -51 45407595;1630111012047 -50 45407567;19137097839609 -4\
    9 45407565;-17031223421285 -51 45407563;23225771542793 -51 45407562;15267795594803 -50 4540750\
    3;27875045104179 -51 45407501;-301142947531 -45 45407499;-39529500101625 -50 45407498;-5588555\
    5773365 -51 45407496;-38766339457571 -50 45407407;-30241814979769 -51 45407405;22945421345485 \
    -50 45407403;38606464399827 -50 45407402;40869637190773 -50 45407400;3700684822891 -48 4540739\
    7;-112430906723 -49 45407375;121816076848175 -51 45407373;-30521538212965 -50 45407371;3982795\
    7702683 -51 45407370;-27804375142141 -51 45407368;-53954452207287 -51 45407365;4000207847009 -\
    51 45407364;-116599028940675 -51 45407311;-29556869349173 -51 45407309;20194783420853 -50 4540\
    7307;80621404018309 -51 45407306;-13644312386945 -50 45407304;-56182046519389 -50 45407301;-89\
    645728840453 -51 45407300;7251593450429 -51 45407298;-14506929776273 -49 45407279;238690114551\
    11 -51 45407277;4556343371633 -48 45407275;11785758171647 -51 45407274;14815895275283 -49 4540\
    7272;38126672260961 -51 45407269;2000115648503 -48 45407268;21227534142433 -51 45407266;152606\
    91859987 -51 45407247;-32504265752543 -49 45407245;-38973124638927 -51 45407243;1369260608912\
    9 -48 45407242;9681171550545 -50 45407240;11745230945069 -51 45407237;-1238726330809 -50 45407\
    236;13348952093345 -50 45407234;12053172428153 -50 45407233;398161522523 -51 45407232;13806486\
    795989 -47 45406703;18200049545567 -49 45406639;2633341080345 -47 45406637;7353408307157 -50 4\
    5406575;164675276469159 -51 45406573;-118864427491129 -51 45406571;-181067634303207 -51 454065\
    43;-14349533701247 -50 45406541;261526830046595 -51 45406539;-325862745004559 -51 45406538;-13\
    4319035637135 -51 45406479;-807074902170669 -51 45406477;-13152133003437 -48 45406475;15586791\
    4525961 -51 45406474;-134957740464933 -50 45406472;35378547316695 -51 45406383;-11686832123175\
    9 -50 45406381;91870996362345 -50 45406379;-65667795135013 -51 45406378;837647262705249 -51 45\
    406376;2550957073717 -49 45406373;-222887950038469 -51 45406351;-102660385567807 -51 45406349;\
    -45311850292531 -50 45406347;15321591618807 -51 45406346;700109039533565 -51 45406344;-6558430\
    0035539 -51 45406341;-31865542861655 -47 45406340;-513166631341 -50 45406287;-1551289094867 -4\
    7 45406285;340617056735 -44 45406283;69556299360381 -50 45406282;-16571256271507 -50 45406280;\
    12538945717343 -47 45406277;22660903415443 -51 45406276;119481490616067 -51 45406274;393219514\
    728503 -51 45406255;-267656749846349 -51 45406253;94630299498119 -49 45406251;-394337907553 -4\
    2 45406250;348222508661655 -51 45406248;-93155925045897 -50 45406245;-100185020242575 -48 4540\
    6244;127645108501837 -50 45406242;-38469356316545 -50 45406241;23971667384639 -51 45405679;345\
    950994927481 -51 45405615;-45319125759355 -51 45405613;39989806398369 -51 45405551;-4709419622\
    50285 -51 45405549;-271252370320397 -51 45405547;140620346744917 -51 45405519;-16922309113648\
    5 -51 45405517;-440354182423341 -51 45405515;17073160998147 -49 45405514;7955024190783 -45 454\
    05455;-191624799030927 -51 45405453;-118516963614169 -50 45405451;-81765130456255 -51 45405450;\
    -197587604140381 -50 45405448;-44112655183603 -48 45405359;128928911673447 -51 45405357;84081\
    79631673 -48 45405355;43811170696391 -51 45405354;-166731684307199 -50 45405352;-5874927311961\
    9 -50 45405349;713192554815835 -51 45405327;-47472309202063 -50 45405325;-401685043680187 -51 \
    45405323;-324942499689811 -51 45405322;32710675747413 -50 45405320;-178451866375981 -50 454053\
    17;14349295750273 -51 45405316;-60599607741753 -51 45405263;44641464610207 -47 45405261;-12436\
    7831316395 -51 45405259;423731722015967 -51 45405258;-79274304631453 -51 45405256;246211791222\
    185 -51 45405253;73207920227775 -50 45405252;-9624940153409 -48 45405250;-215692451792129 -51 \
    45405199;161071128526111 -50 45405197;-460675311390209 -51 45405195;47321188624359 -50 4540519\
    4;-235778671066631 -51 45405192;-51575634715511 -50 45405189;297182824390489 -51 45405188;2019\
    21712132887 -51 45405186;-69275395874487 -51 45405184;35818833075033 -50 45404589;-28891572646\
    07635 -50 45404429;-68535042503723 -49 45404426;527650834315245 -51 45404424;-990829670894593 \
    -51 45404335;-547820216507993 -49 45404333;-573779851819 -42 45404330;-3072670210791877 -51 45\
    404328;254607149692843 -51 45404325;-898779656707175 -51 45404303;-101758220667015 -51 4540430\
    1;121411858355547 -50 45404299;-3798194673758349 -51 45404298;-1450835230516371 -50 45404296;-\
    199433441579275 -48 45404293;-132259506750215 -51 45404292;-239913635243729 -48 45404237;-3020\
    605230778875 -51 45404232;-600483070635353 -49 45404229;-576427363242711 -50 45404228;-1039996\
    697908791 -51 45404226;-304193349167663 -51 45403631;-66149280564729 -50 45403471;-49890940712\
    065 -50 45403469;39787162775615 -51 45403466;-420776062652169 -51 45403407;-61648960885737 -5\
    0 45403405;-156162159724459 -51 45403403;60781025506109 -51 45403402;-88181809489115 -49 45403\
    400;-183755197658621 -51 45403279;-126755469772749 -51 45403277;-180763666163151 -51 45403275;\
    -49766399960943 -50 45403274;-217942815259515 -51 45403272;-51024077550029 -51 45403269;-56390\
    87754967 -51 45403268;-216994815215673 -51 45403151;-285740584220927 -51 45403149;-27287300716\
    7377 -51 45403147;-51699637290369 -50 45403146;-254708082299847 -51 45403144;-209426585095007 \
    -51 45403141;-234629126798979 -51 45403140;-51882118738643 -50 45403137;-41365435784707 -49 45\
    403136;202565622106483 -51 45401519;-63700856789809 -48 45401517;-4156879119955 -50 45401453;-\
    251315361320085 -51 45401451;-7910927938605 -49 45401263;-21737247554595 -50 45401261;-6034773\
    44857 -41 45401259;27073922281567 -51 45401258;32687989768069 -51 45401253;-101111459598945 -4\
    9 45401231;-558498466216811 -51 45401229;-1022147845374717 -51 45401227;338648026005613 -51 45\
    401226;31205020888237 -50 45401224;204352679989295 -50 45401221;-128457374036007 -49 45401220;\
    -119284075348365 -48 45401101;-380693436086321 -51 45401099;-275749839237959 -49 45401093;4556\
    12760138393 -51 45401092;-401976818635625 -51 45401088;60926896050677 -51 45400202;97997626172\
    39 -51 45400200;-9712346299337 -51 45400197;114759826584911 -51 45400196;-68883937808123 -51 4\
    5350221;-119793236229 -45 45350218;-20125141517561 -51 45350095;-24457200848473 -51 45350090;7\
    501024141641 -50 45350087;-36840142574161 -51 45349999;5181625921369 -50 45349994;-14386633814\
    773 -51 45349991;-21480499619379 -51 45349990;8975979398383 -50 45349988;-5703472814307 -51 45\
    349987;15061904948915 -50 45349901;6118664609689 -51 45349899;17116499908545 -51 45349898;4644\
    8190467799 -51 45349894;-33113971123743 -51 45349893;-14252439038505 -51 45349891;-49086017536\
    59 -51 45349889;-530968607263 -49 45349888;99134469024713 -51 45346287;-34554445830029 -50 453\
    46127;450810161667 -46 45346125;5025610341315 -49 45346122;-60485309661315 -51 45346031;-88291\
    048560571 -51 45346029;-14462070494927 -51 45346027;-27873898191795 -49 45346026;2042371006925\
    5 -51 45345999;-8419957305763 -51 45345994;-21436299546875 -49 45345991;956671987545 -47 45345\
    935;2465373312491 -51 45345933;71735165571335 -51 45345931;-68608350166109 -51 45345930;-38501\
    535234767 -51 45345927;-123360405720399 -51 45345926;-42149683267501 -51 45345925;666830711580\
    79 -51 45345924;-15186660215403 -49 45345903;857001919007 -47 45345898;-100150284228833 -51 45\
    345895;-20536477247757 -51 45345894;23323894058017 -49 45345892;16120925768379 -50 45345891;46\
    413920052611 -51 45345807;84118852760877 -51 45345805;37984563798917 -51 45345803;120756113160\
    65 -51 45345802;77466568234769 -51 45345799;-20162096844797 -51 45345798;83848839521023 -50 45\
    345797;141626362090149 -51 45345796;-24475041700431 -50 45345795;-2691669176269 -51 45345793;-\
    12109504156863 -51 45345792;-202723367407573 -50 45344175;-58326854287579 -51 45344173;-483389\
    737493571 -51 45344109;110274362322451 -50 45344107;87177290939901 -50 45344077;5146858297033 \
    -45 45344075;-1781202544113 -50 45344074;111590363627205 -50 45343951;45546323399 -49 45343949;\
    117333993519109 -50 45343947;-56946085561399 -50 45343946;-115442186451451 -50 45343943;39600\
    791552021 -51 45343917;216218172780845 -50 45343915;-15439141706891 -50 45343914;-517650235630\
    67 -51 45343910;64956074900525 -50 45343909;189207434905129 -51 45343855;-337868885166243 -51 \
    45343853;247338041287225 -51 45343851;-31536017250471 -51 45343850;-77504243049045 -50 4534384\
    7;24144626910817 -47 45343846;374999189516453 -51 45343845;17490332997845 -47 45343844;1273594\
    982717 -43 45343843;101219921907161 -50 45343757;427005652124393 -51 45343755;-11812649507017 \
    -50 45343754;184117053901399 -51 45343750;85391823128593 -51 45343749;9627747977507 -45 453437\
    47;17927563683281 -51 45343744;-1042773215526373 -51 45343053;-546091545380451 -51 45343050;51\
    5770405583239 -50 45342927;-327616838150003 -50 45342922;353716109614135 -50 45342919;22894911\
    663057 -48 45342918;-213166612435215 -49 45342831;-1122941950525419 -51 45342826;4375616809465\
    41 -50 45342823;1226959926658681 -51 45342822;-271798447300179 -51 45342820;-594637775542697 -\
    51 45342819;-12141685840505 -51 45088175;15386843380599 -51 45088173;9759067212885 -50 4508810\
    9;15094295747579 -51 45088015;-259696376623 -45 45088013;-16701391069509 -51 45088011;-6604324\
    99963 -51 45087951;23163905453163 -51 45087949;18986238271117 -50 45087947;-73702216521 -51 45\
    087917;-10900411246345 -51 45087915;28085771991507 -51 45087912;-11164782791733 -51 45087910;1\
    2655335016739 -51 45087909;-5405866297759 -48 45087855;7864084828991 -51 45087853;-56419295536\
    61 -51 45087851;36907988430975 -51 45087849;-21531280507871 -51 45087848;-8257435429249 -51 45\
    087847;11033987823695 -50 45087846;-3337296094261 -49 45087845;-4669413266943 -50 45087844;290\
    84402710103 -51 45087843;3696385436767 -51 45087791;-11283236316415 -50 45087789;153488273334\
    5 -49 45087787;-19451785825775 -51 45087785;-23779756476053 -51 45087784;-10015902974815 -50 4\
    5087783;1585872105973 -51 45087782;-44429572351689 -51 45087781;-18775554384119 -49 45087780;1\
    1949197545393 -51 45087779;1778650455377 -50 45087778;6385886635637 -50 45087777;-294609485443\
    29 -51 45087757;36084316287349 -51 45087755;7827259557729 -50 45087749;557053009203 -51 450877\
    47;-2159011457997 -49 45087745;-5156802051801 -50 45087151;10673671986201 -51 45087149;1199933\
    4723521 -51 45087085;-87888113449381 -51 45086991;-43826151695653 -51 45086989;10814546815863 \
    -50 45086987;2035873450095 -48 45086927;3832354705795 -47 45086925;31867443522183 -50 45086923;\
    47768732209249 -51 45086893;-34663532653829 -51 45086891;-3412639133211 -51 45086888;75501520\
    99777 -51 45086886;-2282227094541 -49 45086885;16893207392805 -51 45086831;-156033885623 -46 4\
    5086829;59387174195485 -51 45086827;10687951847485 -51 45086825;2235229886777 -50 45086824;175\
    00463524815 -51 45086823;-2497084819879 -48 45086822;-747542308869 -48 45086821;-84571300099 -\
    51 45086820;-12942144114529 -50 45086819;-1870945135955 -50 45086767;-12354442716821 -49 45086\
    765;-4550771798757 -50 45086763;42753570599445 -50 45086761;55933148378589 -51 45086760;-13300\
    071621877 -49 45086759;-84005025771089 -51 45086758;13311368807107 -50 45086757;-9542558691338\
    7 -51 45086756;17145528932379 -51 45086755;-2489919329159 -48 45086754;-2797012988249 -50 4508\
    6753;-9882525413007 -50 45084143;8895890971641 -50 45084079;3556441275523 -48 45084077;6747533\
    239903 -50 45084015;1377694784831 -48 45084013;-38584776980399 -50 45083951;7327155770929 -49 \
    45083949;-40704659750381 -50 45083947;34197341272869 -51 45083919;-2920016014685 -47 45083917;\
    -29501741855501 -51 45083915;25674224139433 -50 45083887;10699054393709 -50 45083885;-90539081\
    02833 -49 45083883;-29106401219681 -51 45083855;2677371099289 -50 45083853;26572369494199 -50 \
    45083851"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 7070).take 441) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows).drop 414).take 441 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 414
    441 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 6069).take 314) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows).drop 437).take 314 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 437
    314 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 755
    (certificateNumeral% "305453660194644231285812429366152853851945313890755844670010832085225\
    7274195846092697459016498509762027113459220882466931676964120618593009555696580798724370\
    4261694506550251980234108239443909745160248375831208155877071428587071795770561223142109\
    1424898")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 7070).take 441)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 6069).take 314) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "18450709368645 -51 45083823;-492864223578\
    37 -51 45083821;9787003482753 -49 45083819;-34085773330309 -51 45083817;39278764262913 -51 450\
    83816;-33277652024201 -50 45083815;6685205606697 -49 45083814;-507029633069 -51 45083813;16130\
    399160925 -49 45083791;23242754633871 -50 45083789;-13272318412863 -49 45083787;-1219095786141\
    9 -50 45083785;5638658760001 -49 45083784;-15098969824831 -51 45083783;-1037313313667 -49 4508\
    3782;20315801453553 -50 45083781;2478449121993 -51 45083780;-18861804750965 -51 45083759;72313\
    032636803 -51 45083757;-2892875120797 -51 45083755;21131134676305 -50 45083753;-7299838650569 \
    -50 45083752;-5974531051171 -50 45083751;11317704952663 -50 45083750;-1074026291431 -47 450837\
    49;-6347523734521 -48 45083748;-24352580452227 -51 45083747;37856074609277 -51 45083695;897391\
    6574025 -51 45083693;22881847641063 -51 45083691;-1819025670845 -46 45083689;9313757194129 -4\
    9 45083688;-269194095709 -44 45083687;1974968489505 -47 45083686;82300921145209 -51 45083685;2\
    4004177866183 -51 45083684;-31725069653861 -51 45083683;1922067267887 -48 45083681;47367530316\
    9 -50 45083663;25005135428061 -51 45083661;20799167764335 -51 45083659;-1126480838055 -48 4508\
    3653;-461397695729 -47 45083652;22267601054023 -51 45083651;-6050039473107 -49 45083649;733789\
    0582117 -48 45083119;5179652775955 -49 45083055;29291961611979 -51 45083053;126029905422315 -5\
    1 45082991;129275534033 -51 45082989;-97093190681219 -50 45082927;7912266026831 -51 45082925;-\
    190189387533817 -49 45082923;1738658307181 -49 45082921;83175560183353 -50 45082895;-318091206\
    425 -47 45082893;45755336194955 -50 45082891;1944997582153 -48 45082889;-31025674584773 -49 45\
    082863;-19015849902267 -51 45082861;139638060279435 -51 45082859;-15559008392985 -51 45082857;\
    6265802592297 -50 45082856;26689410999417 -49 45082855;4000111287091 -49 45082831;907988723622\
    1 -49 45082829;476031621532579 -51 45082827;-21932549386179 -51 45082825;-1359914229663 -50 45\
    082824;11894005097503 -51 45082823;55177898190103 -51 45082799;-18123285496589 -50 45082797;18\
    5953314231347 -51 45082795;-111708977271491 -51 45082793;61495025623233 -51 45082792;596241992\
    44249 -49 45082791;151545768606325 -51 45082790;89164326352973 -50 45082789;56390910171 -44 45\
    082767;107166848363349 -51 45082765;23823741711815 -49 45082763;13152981752723 -51 45082761;28\
    785579462153 -51 45082760;26731394265875 -50 45082759;-12163083652413 -51 45082758;18671693391\
    201 -48 45082757;14003714803791 -50 45082756;21617148740385 -51 45082735;-83617401049701 -51 4\
    5082733;7245433364477 -50 45082731;1076128986749 -48 45082729;-21690488410495 -51 45082728;179\
    25968683567 -50 45082727;176169887078795 -51 45082726;94331774012081 -51 45082725;145192070132\
    009 -51 45082724;-19219666778093 -51 45082723;-66667596916885 -51 45082671;27721927353041 -51 \
    45082669;-12204616246769 -48 45082667;6136083547931 -49 45082665;-88147768249 -44 45082664;-31\
    614250089131 -51 45082663;80815359594857 -51 45082662;-70840163955763 -50 45082661;68417269754\
    07 -47 45082660;69727871236465 -51 45082659;4955807048061 -50 45082657;-16852469889339 -51 450\
    82031;-6727046678365 -47 45082029;170901906714197 -51 45081965;191881469269139 -51 45081963;57\
    19395230431 -50 45081871;-49660115063869 -51 45081869;-15962472062419 -50 45081867;-8846748190\
    529 -48 45081807;67999148470277 -51 45081805;-63549638683119 -51 45081803;-53094801378627 -49 \
    45081773;326468497934919 -51 45081771;24417030511619 -50 45081768;83259150391465 -51 45081766;\
    -22632501566133 -49 45081765;137111553059661 -51 45081711;24436460106207 -51 45081709;-2445269\
    7943257 -48 45081707;-15060208041123 -51 45081705;50296109205567 -51 45081704;-16935451298045\
    5 -51 45081703;624025425293 -47 45081702;-14766644555449 -48 45081701;35891146934953 -50 45081\
    700;855827472687 -46 45081699;-123738505767145 -50 45081613;-198826341661257 -51 45081611;6428\
    9692242759 -51 45081605;-143381577134337 -51 45081603;-155658850310659 -51 45081007;7081605863\
    427 -51 45081005;2212547239881 -45 45080941;-120606228838927 -50 45080939;202553892817223 -51 \
    45080847;-274293929974911 -51 45080845;299666026590323 -51 45080843;7036771402815 -50 45080841;\
    -2838276742375 -49 45080840;61389618719319 -51 45080783;-43799197176973 -51 45080781;-1017167\
    72428143 -51 45080779;553317876981 -48 45080777;-71789076369117 -50 45080776;-22353579852927 -\
    49 45080775;-7803915551475 -47 45080774;394690687999389 -51 45080749;503028274389951 -51 45080\
    747;176480762300871 -50 45080744;-194381737945017 -51 45080742;-364496343356643 -51 45080741;-\
    55311621513121 -50 45080687;-546301161284785 -51 45080685;-313446875859357 -51 45080683;-50722\
    150242221 -51 45080681;-64340228893831 -51 45080680;152570945582923 -51 45080679;-121003511293\
    841 -51 45080678;20477092594817 -47 45080677;-177571651066451 -51 45080676;-252215658310769 -5\
    1 45080675;-783655630923 -47 45071791;3030875517373 -50 45071789;665017943309 -50 45071725;266\
    97250635357 -51 45071663;20275478040385 -51 45071661;1338878423103 -48 45071659;2426094595057\
    7 -51 45071631;-22356432974433 -51 45071629;6992645621755 -51 45071627;4681254726297 -50 45071\
    567;20898275574959 -51 45071565;6445993639059 -51 45071563;-20954535952319 -51 45071535;-16111\
    53872901 -49 45071533;-2278465972389 -51 45071531;-935148655037 -50 45071529;3652593422963 -5\
    1 45071528;-7749683939719 -50 45071526;2693237334623 -47 45071525;2197553620925 -48 45071471;-\
    27872967926369 -51 45071469;-7476614966779 -51 45071467;3727340070833 -51 45071465;-1628814330\
    9849 -50 45071464;606855374049 -48 45071462;2622271144173 -49 45071461;11765754422131 -50 4507\
    1459;2975314305239 -51 45071437;17559242964277 -51 45071433;2820001010455 -49 45071432;-632175\
    398213 -49 45071430;4088769138459 -51 45071429;3183714216951 -51 45071427;1779401852417 -48 45\
    071407;5655512862869 -49 45071405;864241864443 -47 45071403;-6131598277267 -51 45071401;-43352\
    15745419 -49 45071400;-1294920128321 -50 45071398;-7125798774065 -51 45071397;10518971650711 -\
    51 45071395;-12210041791295 -50 45071394;-18832063517 -50 45071393;4259737563159 -49 45071375;\
    -4025971874973 -50 45071373;6119090419801 -51 45071371;1891510810243 -51 45071365;-41673203346\
    89 -51 45071363;-5036152021081 -51 45071362;1451703073951 -48 45071361;-39937282617023 -51 450\
    70767;20892579344503 -50 45070765;213637895731 -51 45070703;-20811060125089 -50 45070701;-1739\
    17257958657 -51 45070639;-101727748762197 -51 45070637;-14332355297323 -51 45070635;4993592434\
    3807 -50 45070633;-2956248798101 -51 45070607;-42810526847249 -50 45070605;2739477367463 -48 4\
    5070603;111467686371343 -51 45070601;-23593955605937 -50 45070600;-12891158997681 -51 45070575;\
    11024642789563 -49 45070573;-2043144768799 -50 45070571;91912461345597 -51 45070569;-22421328\
    187111 -51 45070568;1499499145151 -49 45070567;-22225512417539 -51 45070543;2931613764291 -48 \
    45070541;6629442941101 -50 45070539;2412045823253 -51 45070537;51774667818633 -51 45070536;538\
    8742421049 -51 45070535;-118217539618511 -51 45070511;-18716698621671 -50 45070509;23898528167\
    479 -51 45070507;338400968494431 -51 45070505;2158276225357 -50 45070504;85732145377215 -51 45\
    070503;-3364616027569 -51 45070502;197383430184125 -51 45070501;-43416967797051 -51 45070447;-\
    10763235449697 -50 45070445;3670901281145 -49 45070443;45228821490957 -50 45070441;-9744662348\
    327 -49 45070440;47693923156017 -51 45070439;12024493758045 -50 45070438;133712474884815 -51 4\
    5070437;70184103612067 -51 45070435;3970226102609 -49 45070415;17253271470903 -51 45070413;113\
    5289998371 -51 45070411;57904617048315 -50 45070409;2770646816673 -49 45070408;8603114733061 -\
    49 45070407;91767589729 -45 45070406;1582313804899 -46 45070405;41561536988123 -51 45070403;50\
    64243239461 -48 45070402;-962042409383 -50 45070383;53072285450935 -51 45070381;3500176219541 \
    -49 45070379;-6766736635303 -50 45070377;10431623027691 -51 45070376;-4318443088771 -49 450703\
    75;425370649315 -50 45070374;-21021696660229 -51 45070373;-20397630847187 -51 45070371;1514579\
    0944993 -51 45070370;13503654755629 -50 45070369;-5400308133279 -51 45069743;1876852301941 -4\
    8 45069741;-11974870397903 -51 45069679;1866732652563 -50 45069677;9809124507319 -51 45069675;\
    -27221085674113 -51 45069615;-636551449983 -48 45069613;-11070958157921 -51 45069611;-11204639\
    194643 -51 45069551;-14048184229347 -51 45069549;-482630792945 -49 45069547;-22331273242839 -5\
    1 45069519;-638747013385 -47 45069517;7199537117431 -50 45069515;-287302845329 -51 45069487;-6\
    564899014313 -49 45069485;39735386495603 -51 45069483;-9402335724285 -51 45069481;-33180021292\
    03 -50 45069479;1956897109117 -51 45069478;45202514157073 -51 45069477;-8212138473621 -51 4506\
    9421;3262523805841 -50 45069419;-21021984902267 -51 45069417;6694448170993 -50 45069415;-54110\
    20411263 -50 45069414;8642999986277 -51 45069413;-1449354631995 -51 45069391;51659251025903 -5\
    1 45069389;13951062407097 -51 45069387;818771393639 -50 45069385;-2394804501125 -51 45069383;-\
    4388186144583 -50 45069382;3423732082977 -48 45069381;-4841330653989 -50 45069379;114106985405\
    45 -50 45069378;13265654149343 -51 45069327;-967263838657 -49 45069325;5970696878641 -50 45069\
    323;5414319170955 -50 45069317;3461166298495 -49 45069315;-30053309485 -45 45069314;2805155496\
    8985 -50 45068719;43510601967357 -49 45068717;25898568369721 -51 45068655;27383758763481 -49 4\
    5068653;35936985787559 -51 45068651;71215820353227 -51 45068591;127848339207803 -51 45068589;-\
    2773473097713 -46 45068587;-166938478709059 -51 45068585;19180196657039 -51 45068559;116014450\
    14845 -51 45068557;919858041287 -51 45068555;-41702710113859 -50 45068553;9162650717509 -50 45\
    068552;-7405342729495 -51 45068527;29369793409309 -50 45068525;24662156066601 -50 45068523;-25\
    454539518863 -50 45068521;5414680269139 -48 45068520;26444879126105 -51 45068519;5618078968107\
    1 -50 45068495;1168124332443 -51 45068493;-34279523633383 -51 45068491;-392349035591097 -51 45\
    068489;-93075294568211 -51 45068488;35943154995199 -51 45068487;-3169928506529 -50 45068486;13\
    3811356632173 -51 45068463;-159440271000423 -51 45068461;2018588928729 -47 45068459;-826507684\
    00549 -50 45068457;-132305912545205 -51 45068456;-284704437423 -43 45068455;-238365418701977 -\
    51 45068454;-112836384478955 -51 45068453;2978389641481 -51 45068399;-16067798085135 -49 45068\
    397;13581977383755 -51 45068395;-55585650693635 -51 45068393;5687945416689 -48 45068392;-21729\
    52763225 -51 45068391;-54176546714915 -50 45068390;-46004874326161 -50 45068389;5557721797087\
    7 -51 45068387;16858010689379 -51 45068367;-96355324073809 -51 45068365;7687795858265 -48 4506\
    8363;11311619537911 -50 45068361;1157479582603 -51 45068360;-1428492086017 -49 45068359;-11174\
    9952495607 -51 45068358;171349901466553 -51 45068357;2927800284243 -50 45068355;1529026364854\
    3 -50 45068354;-61677319511129 -48 45067695;-6836508145525 -50 45067693;-123135702667583 -51 4\
    5067631;-63485179388207 -49 45067629;-8636107447891 -48 45067627;156997232376189 -50 45067567;\
    39981157847835 -48 45067565;155550353081295 -51 45067563;37996458949701 -51 45067561;813245786\
    02921 -51 45067535;-16166967385893 -50 45067533;7122463101791 -50 45067531;-650514441997 -50 4\
    5067529;201065777077303 -50 45067503;72064572741895 -51 45067501;12036161830281 -51 45067499;2\
    1266211937989 -51 45067497;3116571927879 -50 45067496;-187607777593 -48 45067495;2923728672165\
    7 -51 45067471;40357538948717 -50 45067469;12375739000301 -50 45067467;10926299367391 -51 4506\
    7465;165217186393 -48 45067464;-49895078895 -45 45067463;-161051195752575 -50 45067439;-210649\
    409276785 -51 45067437;101172553898321 -51 45067435;-29336110866411 -49 45067433;1737954696398\
    9 -51 45067432;63624391283637 -51 45067431;-29833305765683 -50 45067430;100063907723429 -51 45\
    067429;-59330681460205 -51 45067375;-90279561479483 -51 45067373;-153006072799711 -51 45067371;\
    152186457349881 -50 45067369;-8109495736027 -48 45067368;181016842476737 -51 45067367;1389851\
    13308279 -51 45067366;-142330225657145 -50 45067365;-36111272839719 -51 45067363;1097289892888\
    9 -51 45067311;-39978545601841 -49 45067309;-43888691591003 -51 45067307;209224285930515 -51 4\
    5067305;6182568747335 -50 45067304;180746930843343 -51 45067303;17156514083049 -50 45067302;-8\
    047713931293 -49 45067301;-78193287967961 -51 45067299;-3145379916591 -50 45067297;23168381545\
    15 -46 45067279;7593020836383 -49 45067277;105729218588997 -51 45067275;17280346110703 -51 450\
    67273;2297017711073 -51 45067272;-32347617330287 -51 45067271;5052101950283 -51 45067270;-1711\
    1469935533 -51 45067269;70071215636067 -50 45067267;6637732881845 -47 45067265;-1088246377540\
    3 -50 45067264;-286868060618835 -51 45066671;-41106082081977 -51 45066669;-6536184135387 -51 4\
    5066607;42421065324007 -51 45066605;27400003130199 -49 45066603;-14658274130923 -47 45066543;-\
    28355728429907 -50 45066541;-71105127764113 -50 45066539;-18218553576601 -51 45066537;-7733313\
    6628663 -51 45066511;-118046423838327 -51 45066509;-18394637555699 -50 45066507;-2070771371423\
    5 -51 45066505;-51513089725433 -50 45066504;2679926595323 -49 45066479;59466988230681 -50 4506\
    6477;-2798634585537 -48 45066475;-13787340860601 -49 45066473;-15133968237805 -50 45066472;782\
    07611202107 -51 45066447;-53576908708683 -51 45066445;148336467100591 -50 45066443;31579276633\
    991 -50 45066441;9424859838403 -49 45066440;42367244281415 -51 45066439;-643688183954023 -51 4\
    5066415;-49845667287151 -50 45066413;-17662600754381 -49 45066411;-40619696262875 -51 45066409;\
    82167463876629 -51 45066408;-59316504589147 -50 45066407;110141382147181 -51 45066406;-303862\
    443632665 -51 45066405;1609202538009 -49 45066351;133685478285145 -51 45066349;-2463983980309 \
    -51 45066347;-80799407193465 -51 45066345;-131154076219081 -51 45066344;16582071107925 -48 450\
    66343;91452944261545 -49 45066342;-18475731350259 -47 45066341;-27719852390763 -51 45066339;30\
    532406804645 -51 45066287;-96739328294935 -51 45066285;248545485268695 -51 45066283;-503498628\
    64503 -50 45066281;-132649033296065 -51 45066280;21089609469379 -50 45066279;25806783404923 -4\
    8 45066278;-2791979132831 -51 45066277;223826908028459 -51 45066275;73934504129087 -50 4506627\
    3;-8688409456591 -50 45065711;20261897245555 -50 45065647;39394315879 -51 45065645;-1054387980\
    8707 -51 45065583;37482895440993 -51 45065581;-40327815026391 -51 45065579;-18031919494705 -5\
    0 45065519;-21234203900459 -51 45065517;-4798383989595 -49 45065515;1147299367783 -50 45065513;\
    -1906169125637 -51 45065487;50897168967507 -51 45065485;-20810950011723 -50 45065483;-5945623\
    87233 -51 45065481;11980492182007 -49 45065455;-54299581932583 -51 45065453;3986721950315 -49 \
    45065451;6386617919581 -50 45065449;4787674874335 -51 45065448;5950908819399 -51 45065447"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 7511).take 367) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows).drop 343).take 367 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 343 367
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 6383).take 312) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows).drop 239).take 312 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 239 312
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 679
    (certificateNumeral% "185039514499913452802639413538435128384336110928795799208950239036701\
    0331682602551332166407250258029127437156790706173662525859031195013279387797353505445683\
    2097667651350371409802218484403159426462213104901537659891207776373415550233930858728349\
    76262690655350004359192614699139026827732210927695492789829632")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 7511).take 367)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 6383).take 312) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6394040078375 -49 45065423;8302817733337 \
    -50 45065421;-10214908237001 -51 45065419;1623406177047 -50 45065417;5362430804059 -50 4506541\
    6;-8669162067861 -51 45065415;-72495437399891 -51 45065391;52795586748083 -50 45065389;-320737\
    89135835 -51 45065387;21105349906473 -50 45065385;86075593522669 -51 45065384;-43951323653991 \
    -51 45065383;14903857779195 -49 45065382;6949774921107 -51 45065381;12789959290871 -51 4506532\
    7;-18607984490565 -51 45065325;-24294712217785 -51 45065323;125406981335 -48 45065321;34228357\
    371 -51 45065320;-4885684738839 -49 45065319;5354518853571 -51 45065318;-24816178712577 -51 45\
    065317;-40209537154787 -51 45065315;-16511649612839 -51 45065231;4613139628969 -50 45065229;-9\
    89386475327 -48 45065227;-496907042705 -49 45065225;19110205030115 -51 45065224;-3546204617452\
    9 -51 45065223;-13370450985601 -51 45065222;37947777514455 -51 45065221;30930649998293 -51 450\
    65219;-10181843696859 -50 45065216;-14666676154033 -50 45064687;31285891717439 -51 45064623;44\
    706609857225 -51 45064621;-36703532768463 -51 45064559;-236694237996725 -51 45064557;532290189\
    52065 -49 45064555;220932800605879 -50 45064495;5333472846335 -49 45064493;144571955381199 -5\
    0 45064491;33095972590111 -50 45064489;79318721429877 -50 45064463;-150815637409651 -50 450644\
    61;279835771933979 -51 45064459;294132133976317 -51 45064457;193860742728883 -51 45064456;1530\
    0240536193 -51 45064431;25865446915977 -51 45064429;35287601151453 -51 45064427;3648702589078\
    1 -48 45064425;40942697948703 -50 45064424;283279927591247 -51 45064399;-104895188363169 -50 4\
    5064397;402633964378537 -51 45064395;429775853683677 -50 45064393;346796022135345 -51 45064392;\
    77288919306983 -49 45064391;329229941634373 -51 45064390;-41573211565317 -51 45064367;3119816\
    49278069 -51 45064365;-19091903029367 -49 45064363;-61048160527837 -51 45064361;-1818047268511\
    55 -51 45064360;-20903327294465 -50 45064359;-247288761764835 -51 45064358;145077242004497 -5\
    0 45064357;42300373992321 -50 45064303;-19951938096641 -50 45064301;66674096307033 -50 4506429\
    9;23434761516941 -49 45064297;63919511222045 -49 45064296;44272476389389 -49 45064295;24915618\
    2288359 -51 45064294;51942271212811 -50 45064293;53674224449665 -50 45064291;-8323893799671 -4\
    9 45063599;20325482539381 -50 45063439;21851545350377 -51 45063437;-6234325541397 -50 45063433;\
    -164597085073 -50 45063432;-1498363408623 -49 45063375;5070867196629 -51 45063369;-5674045708\
    11 -50 45063368;-451895527157 -50 45063367;52369034601997 -51 45063341;-14442227961071 -50 450\
    63336;380538013603 -49 45063334;18857817589055 -50 45063333;2491059676735 -48 45063215;-183285\
    28797467 -51 45063209;11150238502635 -51 45063208;-490888702363 -49 45063207;-4424797638761 -5\
    0 45063205;-278678720455 -48 45063202;33488520291783 -51 45063181;-9471543109985 -51 45063176;\
    -2484299902009 -49 45063174;15856857911709 -51 45063173;-1388111626989 -51 45063169;-133723758\
    9085 -50 45063168;3563318180523 -50 45062575;338469714753 -47 45062509;-5061336713865 -50 4506\
    2415;6053158699831 -49 45062413;23869112367 -51 45062411;-38220333390475 -51 45062409;14163015\
    269105 -50 45062408;49418009083135 -51 45062351;1003827330653 -49 45062349;4436055585743 -50 4\
    5062347;-4231301064421 -50 45062345;16921834303633 -51 45062344;-1321821435099 -51 45062343;-9\
    096083834577 -51 45062342;-55014402867435 -51 45062317;3228663492791 -51 45062315;-11955743061\
    8511 -51 45062312;-8234242833919 -50 45062310;-41549418975393 -51 45062309;-5209531467439 -50 \
    45062191;684405452579 -48 45062189;-6591614675459 -51 45062187;10656690197159 -51 45062185;591\
    64864977835 -51 45062184;-24841121661199 -51 45062183;13258193369355 -49 45062182;-56787193208\
    49 -49 45062181;-13152059836719 -50 45062178;16985913220161 -51 45062177;-1274654798211 -51 44\
    957167;-31835032890075 -51 44956975;10220899396755 -50 44956973;15386843380599 -51 44956969;-3\
    033481786819 -51 44956943;-17806311875067 -49 44956941;-34906156106249 -51 44956939;9759067212\
    885 -50 44956937;-660432499963 -51 44956879;23163905453163 -51 44956873;18986238271117 -50 449\
    56872;4501307231133 -51 44956847;-11352575062737 -51 44956841;8852896071155 -50 44956840;-1116\
    4782791733 -51 44956838;-60317652667 -49 44956837;7494068708343 -51 44956815;-17007783045485 -\
    50 44956809;-22502596824677 -51 44956808;-8257435429249 -51 44956806;-18843450155137 -51 44956\
    805;9381021620489 -51 44956804;27573291628447 -51 44956751;14106742573009 -51 44956749;-466063\
    57364277 -51 44956747;-11999030814797 -51 44956745;42417714985751 -51 44956744;63630303055 -4\
    6 44956742;6437561462893 -51 44956741;-39915482471439 -51 44956740;-28497189523367 -50 4495673\
    9;49753026607963 -51 44956738;-36828382837905 -51 44956687;-16754447654235 -50 44956685;565047\
    44079211 -51 44956683;-11283236316415 -50 44956681;1534882733345 -49 44956680;1585872105973 -5\
    1 44956678;-31553252651485 -51 44956677;-30677804530187 -50 44956676;13405055812383 -51 449566\
    75;17774346162831 -51 44956674;-14919997529259 -51 44956673;6385886635637 -50 44956672;-154461\
    25921447 -51 44955119;-66018771514333 -51 44955055;-9882525413007 -50 44955053;-18620635688268\
    3 -51 44954991;6747533239903 -50 44954989;-11244604777007 -48 44954927;-46887374755331 -50 449\
    54925;-23987764045235 -48 44954923;10673671986201 -51 44954921;51808832808083 -51 44954895;-91\
    320472312127 -51 44954893;-93121251212751 -50 44954891;11999334723521 -51 44954889;18842548194\
    089 -50 44954831;25674224139433 -50 44954829;-9053908102833 -49 44954827;3832354705795 -47 449\
    54825;31867443522183 -50 44954824;-117833468200381 -51 44954799;-25983319305415 -50 44954797;-\
    6329730720817 -51 44954795;-59257329922767 -51 44954793;-211315597259817 -51 44954792;-5900515\
    1948625 -51 44954790;-6171722097017 -49 44954789;-105247906243263 -51 44954767;-4758326745017\
    9 -51 44954765;-16101637486083 -49 44954763;-44604014402467 -51 44954761;-36564641541 -45 4495\
    4760;5551401422473 -51 44954758;2321581975781 -48 44954757;308447653611 -47 44954756;216408154\
    501 -44 44954735;6935490393835 -47 44954733;157655979415011 -51 44954731;22332676278903 -51 44\
    954729;-33115243786603 -50 44954728;-68299256312339 -51 44954726;169878648482681 -51 44954725;\
    67131192568247 -51 44954724;16769180153991 -51 44954723;-23935037697399 -50 44954703;224715231\
    47205 -51 44954701;-44462493753975 -51 44954699;5757465047861 -48 44954697;-84059507941689 -5\
    1 44954696;-6804190351223 -48 44954694;22255958181465 -49 44954693;-85950844810037 -51 4495469\
    2;-1988605898951 -50 44954691;-60553464924955 -51 44954690;-17729194670813 -50 44954639;150980\
    22347377 -48 44954637;127673756085759 -51 44954635;-12354442716821 -49 44954633;-455077179875\
    7 -50 44954632;-84005025771089 -51 44954630;30646467702321 -51 44954629;-69352448250831 -51 44\
    954628;-6729925584955 -51 44954627;-2677412612289 -50 44954626;-2797012988249 -50 44954624;-10\
    700290679683 -51 44954095;-61760082590001 -51 44953903;15059811563685 -50 44953901;73378905821\
    17 -48 44953897;-108410294375493 -51 44953871;-400235977352723 -51 44953869;-907390120532845 -\
    51 44953867;43034538351499 -50 44953865;29966134982797 -50 44953864;-42082577533763 -50 449538\
    07;-20729546920529 -50 44953801;3770123357811 -49 44953800;193801949488309 -51 44953798;-24638\
    6252820585 -51 44953775;-378214190442211 -51 44953769;-647094493404919 -51 44953768;5353092003\
    909 -45 44953766;-220264381865151 -51 44953765;33250222230399 -51 44953743;-132830583334327 -5\
    1 44953737;-210358872278559 -51 44953736;19647441608287 -50 44953734;14506354685899 -51 449537\
    33;-99259091638057 -51 44953732;-46101827332471 -51 44953679;-54054577990613 -51 44953677;8295\
    223384805 -47 44953675;11377931839921 -50 44953673;-124583381891691 -50 44953672;1034815146585\
    57 -51 44953670;15815023808609 -49 44953669;17801957532867 -51 44953668;-32500447386561 -50 44\
    953667;78425474546785 -51 44953666;36711476705185 -50 44948975;6400148101137 -51 44948911;-127\
    9860795321 -49 44948847;-5024499328033 -50 44948783;38472478756567 -51 44948781;-3233829295290\
    1 -50 44948779;3556441275523 -48 44948777;-29404054617455 -51 44948751;-181471479327937 -51 44\
    948749;-21667599427589 -50 44948747;1377694784831 -48 44948745;-29106401219681 -51 44948687;26\
    77371099289 -50 44948681;26572369494199 -50 44948680;-76936117453389 -51 44948655;-27635306813\
    805 -48 44948653;-2834614961135 -50 44948651;-77755039637835 -51 44948649;48211766548249 -51 4\
    4948648;6685205606697 -49 44948646;58998516532755 -51 44948645;-11652672306773 -50 44948623;-5\
    171628127969 -51 44948621;-20768219650807 -51 44948619;986939926105 -48 44948617;-837396412845\
    7 -50 44948616;-1037313313667 -49 44948614;-2040328011157 -51 44948613;12962565388211 -51 4494\
    8612;-6072539799877 -47 44948559;-47375148902605 -51 44948557;-54460245475373 -51 44948555;561\
    1625136395 -48 44948553;15308598330733 -51 44948552;11317704952663 -50 44948550;-3086845404576\
    5 -51 44948549;-65613789443869 -51 44948548;7442418888649 -51 44948546;-549719690259 -47 44948\
    527;35961552865045 -51 44948521;6819384023559 -51 44948520;-5259079939041 -50 44948517;4655591\
    622539 -50 44948516;34248295072931 -51 44948514;-10650262263123 -51 44948495;-75219267555387 -\
    51 44948493;-4002620923443 -51 44948491;8973916574025 -51 44948489;22881847641063 -51 44948488;\
    1974968489505 -47 44948486;11131384615327 -49 44948485;5564339221203 -49 44948484;-7189870383\
    77 -51 44948482;-4135685646343 -51 44948481;1922067267887 -48 44948480;-1595351319443 -44 4494\
    7951;-112378813483853 -50 44947887;-29205954825073 -51 44947823;5116350187691 -51 44947821;-87\
    034285125713 -51 44947759;-190029663132281 -51 44947757;-56425004271021 -49 44947755;134509626\
    11369 -50 44947753;-341941299155987 -51 44947727;-596681420091529 -51 44947725;-37664167468466\
    9 -51 44947723;42955074898539 -48 44947721;84388542137331 -49 44947720;-21561966586697 -48 449\
    47663;-175436796689 -49 44947661;-6199556526167 -49 44947659;-27978063817933 -50 44947657;-376\
    53830247321 -48 44947656;-5228550792187 -49 44947654;34458361523971 -51 44947631;3303448913935\
    9 -49 44947629;-83987296668677 -51 44947627;107876532394659 -50 44947625;133653182030367 -48 4\
    4947624;58517935053917 -50 44947622;18701013886857 -50 44947621;31693872287455 -50 44947599;-9\
    7077622577135 -51 44947597;-9243099233697 -49 44947595;159512042268837 -51 44947593;-308825119\
    11107 -48 44947592;-195282156605405 -51 44947590;1868717746999 -46 44947589;19438050022521 -5\
    1 44947588;-268397729921479 -51 44947535;-56553402424893 -50 44947533;-42090457536799 -51 4494\
    7531;-233612142411889 -51 44947529;-55722834991595 -51 44947528;-458738003967 -47 44947526;920\
    24916712509 -50 44947525;-13767485287857 -50 44947524;-196955679584421 -51 44947522;-122469303\
    803505 -51 44947503;13472287635177 -51 44947501;-33036578697271 -51 44947499;71999420372217 -5\
    1 44947497;126957149637741 -51 44947496;-56761863914163 -51 44947494;-5183517960729 -50 449474\
    93;-50110549717917 -49 44947492;59656648825753 -51 44947490;-3270768038107 -47 44947489;-14096\
    64683239621895409 -75 44946927;-5359268518216655374627 -75 44946863;183991583133352894415 -77 \
    44946799;-2240252178431583106043 -74 44946797;-6094278520007112230799 -75 44946795;62460927350\
    2759587665 -77 44946735;15241153692653 -51 44946733;6992597360341850388761 -77 44946731;292919\
    61611979 -51 44946729;-37541137896016380365 -77 44946703;-60127162631430687783429 -76 44946701;\
    -16166871078671434751185 -77 44946699;416685342714762133081 -77 44946697;93276812140156046357\
    9 -74 44946696;299666564187553516915 -74 44946639;-5009512162927125675415 -76 44946637;-699393\
    52873238803719 -70 44946635;669980888380631214563 -75 44946633;28942652155880734657313 -77 449\
    46632;171474733095157614765 -76 44946630;-2918121220441575832597 -74 44946607;2964671413212525\
    0401 -70 44946605;9145612028695616272979 -77 44946603;-4869215541833541972435 -77 44946601;-17\
    52509457910219370209 -74 44946600;-300470382823629852775 -73 44946598;98884308656547474403 -7\
    4 44946597;2397828187795789354211 -74 44946575;-7247959233749 -46 44946573;-433000841563091670\
    6759 -75 44946571;1932703343267 -50 44946569;-6058939331089332213161 -77 44946568;-95881969214\
    70520702887 -76 44946566;20385483904519575842075 -76 44946565;-6248227448635 -49 44946564;-355\
    0856724815813563631 -75 44946511;-6354995380397632642823 -75 44946509;-9757474249499555148623 \
    -77 44946507;-774875499004287538085 -77 44946505;-20088463533295868706789 -77 44946504;1276709\
    813678497506099 -76 44946502;29401410020083993372423 -77 44946501;-38141941602300927636019 -7\
    7 44946500;-27496846190599877954379 -77 44946498;-13078047621641389698735 -77 44946447;2556487\
    043590943083667 -76 44946445;15249962918961514198309 -77 44946443;92375860171700257983 -77 449\
    46441;-2162796016208755262293 -75 44946440;3027582305035123379897 -77 44946438;-76055811349734\
    6126625 -76 44946437;34267085019172379123 -67 44946436;822966178709508709989 -74 44946434;2762\
    44955469833724041 -75 44946432;-425533215040387 -51 44945903;261827895745049 -51 44945839;3072\
    32912907311 -51 44945775;589463377096067 -51 44945773;192588842039289 -50 44945771;-3444285569\
    4407 -47 44945711;-1251219178905545 -51 44945709;-1765163015338379 -51 44945707;33275123324120\
    7 -51 44945705;-445175331320647 -51 44945679;-2578101188988533 -51 44945677;-30202656842275 -4\
    6 44945675;-95903132170001 -50 44945673;275610987495453 -51 44945672;170273818029373 -50 44945\
    615;270777450807833 -50 44945613;22075192564281 -51 44945611;-434130633082187 -51 44945609;-32\
    6702752159513 -50 44945608;56538521910029 -50 44945606;-11464826470829 -46 44945583;5674076892\
    10839 -51 44945581;-234269841156509 -51 44945579;-100266671711715 -49 44945577;-53907856077184\
    5 -50 44945576;-205985042045783 -50 44945574;-452150874370051 -50 44945573;134227590401953 -5\
    0 44945551;-913066128139785 -51 44945549;-327451529296089 -51 44945547;-287902835481375 -50 44\
    945545;-395044098173383 -50 44945544;754061685635577 -51 44945542;397940432325205 -51 44945541;\
    -116100743824683 -49 44945540;143215603818353 -51 44945487;-135762818111231 -49 44945485;-912\
    4116295909 -45 44945483;-1449706206037899 -51 44945481;-1351621684938241 -51 44945480;-5015788\
    2365673 -49 44945478;-387189085595593 -51 44945477;-216340472879385 -50 44945476;-749253486951\
    543 -51 44945474;13305194224287 -50 44944879;3354474559077 -51 44944687;1599732966567 -49 4494\
    4655;422955471261 -46 44944653;4070609683333 -50 44944651;4447777999845 -49 44944649;281775582\
    63123 -50 44944648;-18104841906915 -51 44944591;-22422623665027 -51 44944585;-9046932482929 -5\
    1 44944584;-1576831785603 -51 44944559;33464854010241 -51 44944553;123991050011989 -51 4494455\
    2;-17046827280479 -51 44944550;12637942399725 -49 44944549;-41741971768479 -51 44944527;-22331\
    42567953 -50 44944520;-7890382331871 -50 44944518;27618508502619 -51 44944517;14314726756829 -\
    49 44944399;-4595274252807 -49 44944397;1218528411795 -50 44944395;7946187257037 -50 44944393;\
    42870679255569 -50 44944392;-17778478829647 -51 44944390;78599701834713 -51 44944389;206132635\
    98473 -50 44944388;981000347623 -47 44944385;6864151162015 -49 44944384;-92840469723583 -50 44\
    942831;41592606016611 -50 44942767;-27137131983209 -51 44942765;21264483007549 -51 44942703;-2\
    9390987466155 -50 44942701"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 7878).take 389) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows).drop 198).take 389 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 198 389 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 6695).take 258) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows).drop 39).take 258 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 39 258 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 647
    (certificateNumeral% "105567656747774020102535923344749238354019867978430792766854327397267\
    1764726667910904239394352482055380207767720816862933000205936489806159983559612841822436\
    7326144153084779603116190616488647179886428748108931241589078198007714380944208607657326\
    2111426743135872432978820542742584507221909671738965400807448598")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 7878).take 389)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 6695).take 258) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice023
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "40285846988599 -50 44942699;372680580205\
    1 -50 44942639;-17477315121873 -49 44942637;130613590235405 -51 44942635;-35550265241405 -48 4\
    4942607;184832292358587 -51 44942605;-49986224575007 -51 44942603;-35577320077219 -50 44942601;\
    -217222415301639 -51 44942600;-369447989473747 -51 44942543;42349610186975 -51 44942541;25032\
    763160045 -50 44942539;-5492788151839 -50 44942537;-47350027099235 -51 44942536;-5990657885953\
    7 -50 44942534;-212908427792149 -51 44942511;-11360809033047 -49 44942509;9591812846261 -51 44\
    942507;25571425957465 -50 44942505;-3073871179307 -51 44942504;5102625447661 -48 44942502;-128\
    01143440079 -48 44942501;-7945277455717 -50 44942479;-74227940696053 -50 44942477;-10752616096\
    0069 -51 44942475;27327833031445 -50 44942473;28036460016083 -51 44942472;34266717306481 -49 4\
    4942470;85265926699867 -51 44942469;-60153034541951 -51 44942468;-329636638474901 -51 44942351;\
    195799063524131 -51 44942349;-64088650696205 -51 44942347;1109457884953 -46 44942345;-1977013\
    24782599 -51 44942344;-42440541064921 -49 44942342;-109188288918923 -50 44942341;136607030062\
    5 -51 44942340;-52089738974037 -50 44942336;95646015847435 -51 44941807;-98180839469847 -51 44\
    941615;-73440373041351 -51 44941613;-69129993969981 -50 44941609;-21104976864253 -50 44941583;\
    58423690756985 -51 44941581;-18844684384153 -51 44941579;-46292453649213 -51 44941577;-6903880\
    616387 -49 44941576;-1856764919749 -48 44941519;-27520994916063 -51 44941513;9224149894667 -4\
    8 44941512;98823760210703 -51 44941487;-60222170656995 -49 44941481;-274717521930527 -51 44941\
    480;-69866123724143 -50 44941478;-28472845838659 -51 44941477;-138635712111457 -51 44941455;-1\
    8489995383577 -51 44941449;-22527903477385 -51 44941448;7129478721657 -50 44941446;-4864539211\
    721 -47 44941445;-4158338278379 -49 44941444;14158760540589 -51 44940591;20275478040385 -51 44\
    940589;3030875517373 -50 44940585;24260945950577 -51 44940559;-11645405589609 -51 44940557;699\
    2645621755 -51 44940555;665017943309 -50 44940553;4681254726297 -50 44940495;20898275574959 -5\
    1 44940489;6445993639059 -51 44940488;-20954535952319 -51 44940463;-4157456400839 -50 44940457;\
    687063725287 -50 44940456;-7749683939719 -50 44940454;2693237334623 -47 44940453;219755362092\
    5 -48 44940367;837831797009 -48 44940365;-16288143309849 -50 44940363;-2578431240523 -49 44940\
    361;3803389075041 -51 44940360;581535349885 -49 44940358;14577853715151 -51 44940357;318371421\
    6951 -51 44940355;11765754422131 -50 44940354;7818541267993 -49 44940303;-14183542027213 -51 4\
    4940301;-11221772561875 -51 44940299;5655512862869 -49 44940297;864241864443 -47 44940296;-129\
    4920128321 -50 44940294;-2617143981911 -50 44940293;-28587403917279 -51 44940291;274140981481\
    5 -50 44940290;1451703073951 -48 44940289;-18832063517 -50 44940288;-90484868300943 -51 449386\
    71;-23693994104159 -51 44938669;6436942961481 -51 44938607;-10066777708365 -51 44938605;-31529\
    29465997 -51 44938603;-16452827329429 -51 44938543;-22811385006015 -51 44938541;-6896057320229\
    9 -51 44938539;20892579344503 -50 44938537;-637302575073 -51 44938509;303152875831 -46 4493850\
    7;-20811060125089 -50 44938505;-3442787237041 -50 44938447;20952571626103 -49 44938445;3627826\
    20763 -48 44938443;2931613764291 -48 44938441;6629442941101 -50 44938440;-30919053611889 -49 4\
    4938415;-7877867896203 -49 44938413;39586727510053 -51 44938411;-18282288232503 -49 44938409;1\
    0920032753495 -51 44938408;51617348403191 -51 44938406;-39943459367173 -51 44938405;-227400546\
    57167 -51 44938349;98439099158465 -51 44938347;-10582501302287 -51 44938345;6053529832855 -50 \
    44938342;-157387775716115 -51 44938341;-10756911854949 -51 44938319;16597978667719 -49 4493831\
    7;18736416806165 -51 44938315;-18795949257653 -51 44938313;1261092624893 -48 44938312;23997598\
    669275 -50 44938310;1755953626943 -49 44938309;-1992382000637 -49 44938307;49551337734289 -51 \
    44938306;3448895448597 -50 44938255;-6910217224419 -51 44938253;-410046266075 -48 44938251;530\
    72285450935 -51 44938249;3500176219541 -49 44938248;425370649315 -50 44938246;15414543889815 -\
    49 44938245;-7856430443645 -49 44938243;-6029523536351 -50 44938242;13503654755629 -50 4493824\
    0;62994097390427 -51 44937519;22646600943 -43 44937517;59999409607741 -50 44937513;-6251283213\
    869 -51 44937487;-168897501899511 -51 44937485;-3468568180275 -49 44937483;131851729617291 -5\
    1 44937481;9304514701493 -49 44937480;99779539651773 -51 44937423;236501937600257 -51 44937417;\
    -2976928940591 -49 44937416;-9661312297497 -50 44937414;413959957099 -51 44937391;-2125420708\
    08205 -51 44937385;74032614070999 -51 44937384;-51830426823409 -49 44937382;165738092089579 -5\
    1 44937381;80141270992535 -51 44937295;21693258348749 -48 44937293;15635013366077 -49 44937291;\
    -124177540416683 -51 44937289;-74531834552995 -51 44937288;-8148666127029 -48 44937286;188127\
    051380319 -51 44937285;43712767957905 -51 44937283;6832640349531 -48 44937282;381970009464833 \
    -51 44932527;81324578602921 -51 44932463;-40793016470335 -51 44932399;101786039160087 -50 4493\
    2397;-5906663869963 -48 44932395;-24540101736323 -51 44932393;-52529164671429 -50 44932367;297\
    583027165443 -51 44932365;7364820822967 -51 44932363;-33081878173911 -51 44932361;-13013992965\
    3379 -51 44932360;6255980129885 -48 44932303;4789028292285 -48 44932297;2976474129343 -49 4493\
    2296;4790341193055 -46 44932271;-37465422443483 -51 44932269;32875518242603 -51 44932267;18819\
    798713185 -51 44932265;160177481529965 -51 44932264;-51586129185663 -51 44932262;3522465987547\
    7 -51 44932261;-59330681460205 -51 44932175;162294916242627 -50 44932173;-8109495736027 -48 44\
    932171;6659086124881 -51 44932169;-24216268786503 -49 44932168;5121166201859 -46 44932166;1055\
    228267031 -47 44932165;-36111272839719 -51 44932162;170119151183671 -51 44932143;2000938420405\
    3 -49 44932137;102578443949091 -51 44932136;-56670310399003 -51 44932133;161790073543639 -51 4\
    4932130;28146242583611 -48 44932111;189421899947755 -51 44932109;-4688894601773 -51 44932107;5\
    3014487478861 -50 44932105;25073674623409 -51 44932104;37171762268911 -51 44932102;74023617870\
    497 -51 44932101;-68690643842595 -51 44932098;87899517808109 -51 44932097;9650092154361 -48 44\
    932096;54516998642707 -50 44931567;-33294028059945 -51 44931503;-6638046000107 -51 44931439;-2\
    5852431497463 -51 44931437;-27942603352173 -50 44931375;16570125161065 -51 44931373;-145456130\
    05155 -51 44931371;34323663549483 -51 44931369;126548382533635 -51 44931343;22076424488419 -4\
    9 44931341;121371535238733 -51 44931339;32790082925029 -51 44931337;-57804681652281 -51 449313\
    36;52256014129083 -50 44931279;-30541754482133 -51 44931277;-16142642244527 -51 44931275;24956\
    49582549 -46 44931273;-36955626689323 -51 44931272;-11471410665369 -49 44931270;-3419197447153\
    1 -51 44931247;-733027288731 -51 44931245;-17631505267887 -49 44931243;94168195720029 -51 4493\
    1241;-24001302179513 -51 44931240;-3122994616821 -49 44931238;83774961009371 -51 44931237;6772\
    9132026651 -50 44931151;5943311586087 -51 44931149;-4858610134151 -51 44931147;-5951304082465\
    5 -50 44931145;-11300206955283 -50 44931144;63593717003721 -51 44931142;3037147861541 -49 4493\
    1141;-15658705893491 -51 44931138;-38290329504871 -50 44931119;-1280938397467 -49 44931117;134\
    78517316023 -50 44931115;-33595352408145 -51 44931113;38398373025057 -51 44931112;-33835417954\
    219 -50 44931110;3794194589361 -47 44931109;11579737011099 -48 44931106;-17723686724213 -51 44\
    931105;-46251395741353 -50 44891403;289252657389 -48 44891401;-1274654798211 -51 44891400;-625\
    7134217935 -51 44891304;-12896605627407 -51 44891301;-22365127356269 -51 44891149;159155686662\
    35 -50 44891147;11729579063143 -51 44891144;-917451865227 -50 44891141;-16978534339103 -50 448\
    91139;-15517729508693 -50 44891137;30049645518349 -51 44891136;-315684526134595 -51 44875055;-\
    29404054617455 -51 44875053;36711476705185 -50 44875049;30486344240467 -50 44875023;-255768969\
    779585 -51 44875021;-762496592057 -44 44875019;-231409777398117 -51 44875017;-15446125921447 -\
    51 44875016;-363648745786119 -51 44874927;-141206804403233 -51 44874921;-149138070898789 -50 4\
    4874920;2746722884745 -47 44874917;-47020199978337 -51 44874831;219531496739193 -51 44874829;-\
    5444873041387 -50 44874827;20225432252627 -49 44874825;-1304695626395 -46 44874824;12972413447\
    8883 -51 44874821;29882975425059 -51 44874819;27253296420209 -51 44874818;-7888583860605 -46 4\
    4874767;-41463921032741 -50 44874765;-122872782766041 -51 44874763;-174815053024775 -51 448747\
    61;-149227865364305 -51 44874760;31058705468145 -50 44874757;32329799902191 -51 44874755;24930\
    855544837 -50 44874754;-27430095447227 -50 44874753;2060985102755 -51 44874752;-1465086698753 \
    -44 44873133;3418114466535 -46 44873005;-65468580766243 -50 44873003;-16218071213873 -49 44873\
    001;-156391180373219 -49 44872973;-1310122939823 -51 44872971;-20036327352343 -51 44872969;322\
    823834263707 -50 44872877;11185444966459 -47 44872873;19827016680567 -48 44872872;-18725252182\
    289 -51 44872869;127873670710197 -51 44872813;87756549473639 -50 44872809;-506239336705 -51 44\
    872805;-156022244179627 -51 44872719;46331215046113 -49 44872717;-38503238986897 -51 44872715;\
    -87332796504525 -50 44872713;-62205718745375 -51 44872712;26436004299763 -51 44872709;11872723\
    6633041 -51 44872707;-10689817704165 -48 44872706;-15729307445701 -48 44872704;-59308313657394\
    1 -51 44866991;-162872711247205 -51 44866925;-10700290679683 -51 44866923;531474834401081 -50 \
    44866831;69540184619051 -49 44866829;-4232972558683 -50 44866827;279997691469011 -50 44866825;\
    29645234672849 -51 44866824;-1547389299201453 -51 44866733;-271728077456403 -51 44866731;-6411\
    74537860257 -51 44866728;-317309506758257 -50 44866725;481536170854501 -50 44866607;-186984905\
    765413 -51 44866605;-48665336752151 -50 44866603;95819427277169 -50 44866601;454776649905945 -\
    51 44866600;-2092148429739 -46 44866597;489433199065081 -51 44866594;31748257725189 -50 448665\
    93;-48307612797395 -51 44866573;5767656545881 -48 44866571;174555015053061 -50 44866568;-26362\
    250790875 -49 44866565;491459648796293 -51 44866561;-51742436529363 -50 44866560;644365858604\
    9 -48 44865967;136226973770227 -51 44865965;56346639325129 -51 44865901;-13606592827091 -48 44\
    865807;-140677786149433 -51 44865805;-159311050753 -43 44865803;-158394541538255 -50 44865801;\
    57120174639819 -51 44865800;-79198389636277 -50 44865709;-8026558966109 -49 44865707;-10961623\
    434353 -47 44865704;-7177764619089 -50 44865701;167188785595759 -51 44865583;60240914220349 -5\
    1 44865581;73728253180661 -51 44865579;-10622931036925 -50 44865577;43142507757405 -50 4486557\
    6;-25407154871629 -50 44865573;198226875363823 -51 44865570;-38051711440591 -49 44865569;-2552\
    17005671 -51 44039599;9371349557069 -50 44039597;-36356158884727 -51 44039341;-1201631451109 -\
    50 44039338;2177458657501 -50 44039333;-5866708442609 -51 44039215;1838091645305 -48 44039213;\
    5237980304709 -51 44039210;-42853005382879 -51 44039209;-20253062282251 -50 44039207;-86946229\
    67069 -49 44039206;-2369144259495 -49 44039205;-16511544069387 -51 44039204;-3990672267897 -4\
    9 44039202;14107144322173 -51 44039201;-7015007816435 -51 44039181;2141078816919 -51 44039173;\
    -8771819842199 -50 44039169;-5384030575333 -51 44038575;-9144130328375 -51 44038573;-212565257\
    38209 -51 44038317;-632214457663 -47 44038314;-3439519488999 -49 44038309;-35935660290217 -51 \
    44038191;-25161292162799 -50 44038189;-52775054708447 -51 44038186;1932804404113 -51 44038185;\
    -1547705339161 -49 44038183;9064408438073 -50 44038182;-3883702939693 -47 44038181;-3866974139\
    75 -48 44038180;-3361323998641 -49 44038178;9397982219021 -50 44038177;11300769925521 -50 4351\
    5375;-1664092290603 -51 43515311;30763325632097 -51 43515309;-56954596810637 -51 43515215;3093\
    4388639483 -50 43515213;255555798783 -51 43515210;-28940940786431 -50 43515119;-4751578261670\
    5 -50 43515117;-13098401969545 -50 43515114;-13614393485307 -50 43515112;-1788564157209 -51 43\
    515111;-10642223995493 -49 43515087;4869995882747 -48 43515085;-8742666931979 -50 43515082;187\
    63593565167 -49 43515079;22729269216391 -51 43515078;-21991501124779 -51 43515055;396566229521\
    7 -51 43515053;1416011218339 -49 43515050;-4103041384475 -50 43515047;4879618895085 -50 435150\
    46;-3632778984641 -49 43515045;-7235211654405 -49 43515023;-13005534632993 -50 43515021;202862\
    5650763 -46 43515018;-2793519244633 -49 43515015;-35534728826049 -51 43515014;-17315636657517 \
    -51 43515013;135841722725 -49 43515012;1359132221049 -49 43514959;-15560678797487 -48 43514957;\
    28710608345183 -50 43514954;13288559032993 -50 43514952;-4064720225545 -48 43514951;-10118128\
    18997 -50 43514950;-5290699030479 -51 43514949;-15041283032537 -49 43514948;7601219570995 -51 \
    43514947;3075508903417 -49 43514946;7888838206497 -49 43514927;13066360737967 -50 43514925;831\
    4108297175 -51 43514922;9965260181673 -48 43514919;29617586067853 -51 43514918;-1029810740307\
    7 -51 43514917;-8293073910813 -49 43514916;-21115760895565 -50 43514914;27179047546555 -51 435\
    14913;-11329638007755 -50 43514895;8120798731881 -51 43514893;3366498625729 -50 43514890;-3145\
    97476493 -44 43514887;1096813279961 -49 43514886;-27876474366847 -51 43514885;-9429905485489 -\
    50 43514884;14028036438743 -51 43514882;-30139077326327 -51 43514881;527929013601 -48 43514351;\
    16296445021797 -50 43514287;19121989059867 -49 43514285;23116311906519 -51 43514191;-51342162\
    59603 -50 43514189;-39053872974273 -50 43514186;15315165970367 -50 43514095;-2012602696705 -5\
    0 43514093;-96694302019681 -51 43514090;-10636958044909 -48 43514088;-4100432548989 -48 435140\
    87;-10615859117713 -50 43514063;156179876777 -48 43514061;-113231716176081 -51 43514058;102066\
    015220803 -51 43514055;8422343434473 -51 43514054;52101893340589 -51 43514031;-23113234572805 \
    -50 43514029;-27892364356859 -50 43514026;122755514101713 -51 43514023;-5374045138017 -48 4351\
    4022;-28148994364203 -51 43514021;5936317245421 -48 43513999;7311147522097 -51 43513997;-15078\
    162328033 -49 43513994;-47575930098731 -51 43513991;1841975808789 -47 43513990;3912466611019 -\
    50 43513989;37223680764441 -51 43513988;17564863580073 -50 43513935;-61413526412067 -51 435139\
    33;1317824943085 -50 43513930;187689174629 -44 43513928;157500823671961 -51 43513927;677283354\
    60739 -51 43513926;-8357659326211 -51 43513925;-65686083019137 -51 43513924;3801289113069 -51 \
    43513923;52634910381483 -51 43513922;-16282507352475 -51 43513903;-21701858893225 -51 43513901;\
    -38564675563617 -51 43513898;56385201347341 -51 43513895;42961828020753 -50 43513894;-3900922\
    492843 -48 43513893;-1131686915899 -50 43513892;17646276174535 -51 43513890;818240119885 -47 4\
    3513889;1605072120691 -51 43513327;10288653434545 -51 43513263;16973873778999 -51 43513261;-38\
    02532399039 -48 43513007;-18731669433145 -50 43513005"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 8267).take 389) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows).drop 75).take 389 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 75 389 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 6953).take 210) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows).drop 297).take 210 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 297 210
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 599
    (certificateNumeral% "481965048952430774820852211471983872540264470369948556084013574228017\
    9963227020464499339306159450695916704724081884999775120321085657627983203400711715429148\
    86928897004499169104339287890698098811804436768203030750099581593")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 8267).take 389)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 6953).take 210) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2989875665 -48 43513002;19960483877817 -5\
    1 43512997;-42568895061771 -51 43512975;32107626366703 -51 43512973;280297300863 -44 43512970;\
    7456914184269 -50 43512966;-47514090555369 -51 43512965;16806558881347 -51 43512964;-437410933\
    77353 -51 43512911;38114825445183 -50 43512909;-7218691449203 -50 43512906;-17119733758287 -5\
    1 43512904;-2412607022143 -51 43512903;-10257281338055 -51 43512902;65689464936113 -51 4351290\
    1;4798724524501 -49 43512900;-6101070112829 -51 43512899;-11659811416707 -51 43512898;42135385\
    6133 -49 43512847;62861712064281 -51 43512845;16750812284541 -51 43512837;2235207844885 -50 43\
    512836;-11294398458779 -50 43512834;-5243986260823 -51 43512303;6445029077264156189147 -77 435\
    12239;-10979373751463844363911 -77 43512237;8112763618176287206489 -77 43511983;-2596958609978\
    523944387 -75 43511981;18717489226473430921 -72 43511978;3383445023019393130383 -76 43511973;2\
    24908907028900872489 -76 43511951;781173552691100243267 -77 43511949;-3442265215029417798653 -\
    77 43511946;-5722119943796023010161 -77 43511942;3112363586731413951477 -76 43511941;236324080\
    7615222128471 -75 43511940;4311196825373479104343 -76 43511887;6114507779274666309931 -77 4351\
    1885;21752704982840153609287 -77 43511882;10769941884838920573755 -76 43511880;861063533651631\
    1671199 -77 43511879;21809042954300059142461 -76 43511878;-6328694569599132481045 -76 43511877;\
    -2031261785833504361547 -75 43511876;-1139397404281166590665 -74 43511875;-109893386669650675\
    9317 -77 43511874;5415708667635 -51 43507119;21689584642783 -51 43507117;30749601282681 -51 43\
    506863;-69586650402767 -51 43506861;-35216433391905 -51 43506858;16306632145495 -50 43506853;2\
    5274367526873 -51 43506831;-39727677952921 -50 43506829;500533198343 -47 43506826;217304530427\
    53 -50 43506824;-186832470409 -48 43506821;7250592277027 -51 43506820;3225987354135 -47 435067\
    67;-7057373162613 -47 43506765;-16052469429957 -49 43506762;-509645957695 -45 43506760;1045205\
    837199 -46 43506758;20853461403671 -50 43506757;11754957048059 -50 43506756;18634975848373 -4\
    9 43506754;-2222286267171 -46 43506735;-31855619564411 -51 43506733;58109863255919 -51 4350673\
    0;129042408476471 -51 43506728;23971516739763 -51 43506727;14320290271599 -50 43506726;5745016\
    700037 -49 43506725;-42832352691529 -51 43506724;40975118631637 -51 43506722;10393206858899 -5\
    0 43506721;9144600258799 -51 43506701;72310032178887 -51 43506693;9249697657613 -51 43506692;5\
    0014109478925 -50 43506690;15907690998293 -49 43506689;77735865127 -49 43506095;9335537071383 \
    -48 43506093;-20530903493633 -50 43505839;-36316948356663 -51 43505837;-52211078179303 -50 435\
    05834;-25391841386965 -51 43505829;57021819396789 -51 43505807;-16653540155563 -50 43505805;-4\
    1570380290411 -50 43505802;269430088818679 -51 43505800;6948661867913 -49 43505797;15381589241\
    9549 -51 43505796;166942374374913 -51 43505743;-5026588761063 -49 43505741;-63167497427351 -5\
    0 43505738;-6280144392309 -49 43505736;-17141024487927 -50 43505734;-40324666984783 -50 435057\
    33;43628395735355 -50 43505732;17943153182125 -50 43505730;52986804227355 -50 43505711;1124664\
    6056725 -50 43505709;39095556445755 -51 43505706;23859715340945 -48 43505704;74820914716981 -5\
    1 43505703;209005847570763 -51 43505702;-8991997113713 -50 43505701;-164118800882511 -51 43505\
    700;45975391139587 -51 43505698;-13863599942655 -50 43505697;5862301412493 -51 43498991;-13180\
    44409339 -51 43498927;-71736942806955 -51 43498925;2046169083459 -50 43498671;163338690376609 \
    -51 43498669;59596098350243 -51 43498666;25164094055549 -50 43498661;-31846813583765 -50 43498\
    575;15329169934347 -50 43498573;61932380102533 -50 43498570;-555119017257 -50 43498568;3228552\
    5716547 -50 43498567;-10495677404097 -50 43498565;-9071642022457 -50 43498563;-1070749199 -41 \
    43498562;19637231792609 -50 43498543;-59223140852665 -51 43498541;87342527034371 -51 43498538;\
    101551960442353 -50 43498535;778574685695 -45 43498534;-8275295471093 -51 43498533;24885031977\
    765 -49 43498530;-5463224453319 -50 43498529;558160649717 -50 43498511;43444199510383 -51 4349\
    8509;1869327784191 -50 43498501;13563568172683 -51 43498498;-5156379709447 -50 43498497;904299\
    7206941 -51 43497967;1182053017091502802315 -77 43497903;2489700113602025291417 -76 43497901;5\
    518457758699986645807 -77 43497647;3021512133927285803941 -77 43497645;-136079927651178024933\
    1 -75 43497642;-1019347685149887995747 -75 43497637;-2806316740019996758059 -77 43497551;18406\
    151580779678411833 -77 43497549;1421497262237637499789 -76 43497546;-10565946884611639274475 -\
    77 43497544;1263589010437719435297 -77 43497543;-642897925846551049925 -77 43497541;-465031788\
    6425019287335 -77 43497539;-888626272486313358765 -76 43497538;-2204304445775476589193 -77 434\
    97519;-526129584712079806949 -72 43497517;3835893100881566015283 -77 43497514;1247382531466205\
    9762605 -76 43497511;-259862206415353699021 -74 43497510;654611550597897449781 -77 43497509;-1\
    2066218784359964269797 -76 43497506;982201405917474270427 -77 43497505;-2003460675589 -51 4344\
    9839;-1011364509725 -51 43449775;-1304734865929 -51 43449773;-1908081003679 -50 43449679;-3670\
    785220191 -50 43449677;-149392087237 -47 43449583;1207565631229 -51 43449581;19942234012771 -5\
    1 43449519;5434115522707 -50 43449517;2677557559283 -51 43449514;-282357976101 -50 43449511;-1\
    504647535629 -49 43449509;-1115253221229 -50 43449423;-9809647760277 -50 43449421;-22579271804\
    253 -51 43449418;19610272241659 -51 43449416;-5026674516775 -50 43449415;6342604252871 -50 434\
    49413;1358565836627 -47 43449411;988420270359 -47 43449410;-15704882340651 -50 43449391;-18408\
    733925851 -51 43449389;22946632630993 -50 43449386;-1437765214313 -47 43449383;-10330260027 -4\
    9 43449381;4606166609847 -49 43449380;-19764923401701 -51 43449378;-32147704291329 -51 4344937\
    7;1436599421851 -50 43449359;-1384510693127 -49 43449357;-2808761654209 -51 43449349;-41115064\
    55653 -50 43449346;-10296755005737 -51 43449345;2162282615121 -50 43448815;-8300735903499 -50 \
    43448751;-556148264353 -50 43448749;2112132086799 -48 43448655;9054842261919 -50 43448653;1114\
    3592656091 -51 43448559;-15403817215333 -51 43448557;-8421449072243 -51 43448495;1769204428286\
    9 -51 43448493;5560622762591 -50 43448490;2324213797841 -50 43448487;1255449143205 -48 4344848\
    5;19160224123779 -51 43448399;-5362183452635 -51 43448397;51772225402061 -51 43448394;-6383436\
    766073 -49 43448392;32270784737089 -51 43448391;17148826999277 -51 43448389;-1330019538829 -4\
    9 43448387;17469282223949 -50 43448386;615388022679 -48 43448367;12403324282407 -51 43448365;3\
    241754402547 -48 43448362;-10264774444597 -51 43448359;28702780516231 -50 43448357;78212687103\
    75 -49 43448356;-44798391386627 -51 43448354;24379286928719 -51 43448353;399057822581 -46 4344\
    1647;-6399435898565 -51 43441583;4832895600501 -51 43441581;20638838557865 -50 43441487;-24217\
    83572641 -51 43441485;-6770117688331 -51 43441423;18251373514549 -50 43441421;417256239721 -4\
    9 43441391;9891788229851 -51 43441389;-11131847566659 -50 43441327;-6295645011197 -49 43441325;\
    -16204439932505 -51 43441322;-868114995877 -48 43441320;17636375359045 -51 43441319;373513088\
    2991 -49 43441317;7622652385945 -51 43441231;-39865872306075 -51 43441229;-37458729373141 -51 \
    43441226;-573740888251 -50 43441224;-14927420042735 -50 43441223;-30194106690257 -51 43441221;\
    2508133726523 -51 43441218;6582331030975 -50 43441199;2451834001029 -49 43441197;-318105772720\
    83 -51 43441194;16451267654359 -49 43441192;13977845809081 -49 43441191;11959880959395 -49 434\
    41189;-107641267103 -50 43441188;-33993066260611 -51 43441186;5988754376447 -51 43441185;90083\
    7186049 -48 43441167;-9813283249585 -50 43441165;-1317003971385 -51 43441157;2755156901843 -5\
    0 43441154;6284761862435 -48 43441153;8692325277541 -51 43440623;-11587140036775 -51 43440559;\
    4119632548249 -49 43440557;-7916886031681 -51 43440463;-54249774919729 -51 43440461;7471864771\
    2529 -51 43440458;38405738981495 -50 43440399;-39409172139777 -50 43440397;-156298435421629 -5\
    1 43440394;-69020955334885 -51 43440392;61009258884999 -51 43440367;-32986197525495 -50 434403\
    65;-841756726449 -49 43440362;40835505163701 -51 43440360;-462558918317 -48 43440303;-24886043\
    14785 -46 43440301;-56288979429805 -51 43440298;10348419948723 -49 43440296;46069785521359 -5\
    1 43440295;-5168476496105 -50 43440293;42089787873947 -50 43440207;-1873161865379 -47 43440205;\
    -21338314360291 -48 43440202;-2692709025531 -47 43440200;57110807035337 -51 43440199;-4180933\
    0961375 -49 43440197;-75468853010059 -51 43440194;9293912778257 -48 43440175;-25679869626777 -\
    49 43440173;79331497067377 -50 43440170;-410774607509621 -51 43440168;84309818208683 -50 43440\
    167;-329724173297943 -51 43440165;-316172462010305 -50 43440164;-111768722350465 -51 43440162;\
    -225954805384545 -51 43440161;-1552862931709 -50 43436463;17986465146161 -51 43436207;26196777\
    848103 -51 43436205;24078957389373 -50 43436202;51388699612103 -50 43436197;80809098833777 -5\
    1 43436079;20953865827901 -51 43436077;9559138515755 -49 43436074;-118699994226111 -50 4343607\
    1;224014997124951 -51 43436069;502591230860819 -51 43436068;106884409602681 -51 43436065;16050\
    72120691 -51 43433455;235044148061 -47 43433391;-3510079718253 -51 43433389;-9067864136191 -4\
    9 43433295;42679769901 -43 43433293;1799419478443 -48 43433199;81535134408105 -51 43433197;-20\
    855738153997 -51 43433135;3334139118983 -51 43433133;-23628841819427 -51 43433130;199042158593\
    47 -50 43433127;27151743619515 -50 43433125;-20203495099599 -50 43433039;-9585148556241 -51 43\
    433037;-6837596243547 -50 43433034;43038882719579 -51 43433032;-17565186945171 -51 43433031;13\
    862304774135 -50 43433029;3620719563255 -50 43433027;-6075500707027 -49 43433026;-250346477870\
    57 -50 43433007;32492933787607 -51 43433005;11508009833707 -50 43433002;-15789008120811 -51 43\
    432999;13902884212013 -50 43432997;118809071752881 -51 43432994;11502313163101 -50 43432993;-8\
    355756137699 -51 43432975;21436117201305 -50 43432973;2257436055937 -51 43432965;3492919566609\
    9 -51 43432962;-16777528363199 -51 43432961;-5243986260823 -51 43432431;80770123285747 -50 434\
    32367;334211502259087 -50 43432365;29218145011673 -50 43432271;33595158477237 -49 43432269;325\
    873546480133 -51 43432266;71373535276397 -51 43432175;233305195882517 -49 43432173;75855573251\
    763 -51 43432170;65554460484611 -48 43432168;-192746583885269 -51 43432167;23655329262185 -50 \
    43432111;44213170214113 -48 43432109;117739600854433 -51 43432106;137036041998763 -51 43432103;\
    541591294142257 -52 43432101;77804161967233 -51 43432015;52627666519537 -48 43432013;-2132899\
    03258519 -51 43432010;-81699175403961 -50 43432008;30712212676585 -51 43432007;21513278067879\
    5 -50 43432005;932437990580511 -52 43432003;22215141290337 -51 43432002;5742822303351 -48 4343\
    1983;218705304483827 -50 43431981;69536024377621 -50 43431978;48409511010741 -50 43431975;2715\
    18915957725 -51 43431973;80928722303373 -50 43431970;498634082114987 -51 43431969;223219102568\
    41 -50 43253167;-29368312097 -43 43253165;-109151328447631 -51 43253069;-5542964451879 -49 432\
    53066;-67153963076477 -50 43252943;-42602301806539 -51 43252941;-70439552849865 -51 43252938;-\
    26530232909387 -51 43252935;-19669114406349 -51 43252934;75382187295279 -51 43252909;363800123\
    9835 -50 43252906;7654886649655 -49 43252902;-1224464484575 -50 43252901;11913685882669 -51 43\
    252847;-38383972245047 -51 43252845;3123009241437 -47 43252842;-8539331746305 -49 43252839;-58\
    347100890857 -51 43252838;-7107774046223 -50 43252837;11486696338575 -51 43252836;-13755634322\
    71 -51 43252835;-9848313823203 -49 43252783;89688317742987 -51 43252781;7263234138571 -51 4325\
    2778;-12416202468299 -50 43252775;-1790058079031 -47 43252774;-952619680553 -51 43252773;14068\
    625795407 -51 43252772;-25294252597633 -51 43252771;-19534907146257 -51 43252770;174502809372\
    5 -51 43252769;-162458118021045 -51 43252749;-5089697714341 -50 43252746;8337785523685 -49 432\
    52742;-46804548986185 -50 43252741;7524448273779 -49 43252739;-3995661641619 -48 43252737;-530\
    968607263 -49 43252736;-235726800979753 -51 43252143;-114806241434837 -51 43252141;-1356393837\
    84505 -51 43252045;-10513207571005 -49 43252042;-109287937920983 -51 43251919;-10280412295306\
    3 -51 43251917;-152364420925275 -51 43251914;12966294724413 -51 43251911;-90795960636207 -51 4\
    3251910;79712323008787 -50 43251885;4012570421147 -50 43251882;154729922715859 -51 43251878;52\
    630643293 -47 43251877;134739501099111 -51 43251823;209189618191801 -51 43251821;4089696063051\
    1 -49 43251818;60915147714377 -51 43251815;74858866417443 -51 43251814;13130067985 -43 4325181\
    3;-9650939052065 -49 43251812;56696132875433 -50 43251811;1063413847647 -50 43251759;626677013\
    53771 -50 43251757;15933069408911 -49 43251754;-15550864813525 -51 43251751;224400439091405 -5\
    1 43251750;17833663263577 -50 43251749;74311393975767 -50 43251748;1484583702457 -48 43251747;\
    24750669027153 -51 43251746;-11541348257869 -51 43251745;-73788304523041 -49 43249135;-2882632\
    6974651 -48 43249071;-132051517605571 -51 43249069;-171200679410627 -51 43248975;-389849355588\
    77 -50 43248973;5975087079405 -49 43248970;-48222476774593 -51 43248879;-7438228757279 -51 432\
    48877;-46362930511981 -50 43248874;15533720661339 -51 43248871;68582622394575 -50 43248847;-30\
    666862787573 -51 43248845;-65403718016113 -51 43248842;81816845885853 -51 43248839;-5209735128\
    2709 -51 43248838;-53241276754675 -51 43248815;31064390180757 -49 43248813;39889321992977 -51 \
    43248810;11985263803567 -51 43248807;-39701582789505 -51 43248806;28594895920123 -51 43248805;\
    60701437933335 -51 43248783;-207127348294409 -51 43248781;-51527649941283 -50 43248778;4871260\
    2012007 -51 43248775;-136013169102045 -51 43248774;-22848072746847 -50 43248773;-6702528611661\
    9 -51 43248772;-4227468730719 -49 43248751;-2549622080125 -48 43248749;6498746243249 -51 43248\
    746;-33381897197919 -50 43248743;2789564303501 -51 43248742;-55959644694239 -51 43248741;-7062\
    0717456811 -51 43248740;-12369639869033 -50 43248739;37329967848731 -50 43248687;2644776104149\
    1 -49 43248685;1851191989677 -45 43248682;11839890013739 -50 43248679;59962566965 -41 43248678;\
    129950210252455 -51 43248677;-37037146751755 -50 43248676;-17829169674725 -48 43248675;-81286\
    5150655 -47 43248673;67923244625101 -50 43248655;96158892109681 -50 43248653;18496551158269 -5\
    0 43248650;127463759818847 -51 43248647;20388209618941 -50 43248646;-7245209683217 -50 4324864\
    5;100318573558141 -51 43248644;-485995123653 -45 43248643;-23465965568153 -51 43248641;-121095\
    04156863 -51 43248640;-10797731368393417735639 -76 43248111;-843281897029259922961 -76 4324804\
    7;-72533165489483 -51 43248045;-19681510195015301809749 -76 43247951;742046207364053497043 -7\
    4 43247949;-140617348632454982063 -77 43247946;-76877979985726518209097 -77 43247855;758218839\
    5112092558543 -77 43247853;-1108848864802948415317 -72 43247850;-5378338497985324176167 -77 43\
    247847;-17636223423766060539309 -77 43247823;23822766924563675988301 -77 43247821;-58065484004\
    02945891313 -75 43247818;-2155988946665173754121 -74 43247815;-9684134445378149896717 -77 4324\
    7814;2479807441400648826489 -74 43247791;12554485911914609960167 -77 43247789;-337241202667205\
    2600293 -74 43247786"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 8656).take 491) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows).drop 464).take 491 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 464 491 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 7163).take 187) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows).drop 507).take 187 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 507 187 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 678
    (certificateNumeral% "119846208989078770101965956212703101314972113165887854570591378487445\
    8092555864563355583267146267707674580930153148189701868929236372648120956201728192016572\
    3048845441650189420024850801387747902290620713095325916632035626317152583899949251696144\
    8124494168477463370860530811082581553157430087945204800256212992")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 8656).take 491)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 7163).take 187) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-42625833871001850370575 -77 43247783;957\
    4487477424460058485 -75 43247782;4026972719437153083279 -76 43247781;21978178661509990092063 -\
    77 43247759;-181070831867457 -51 43247757;20458608548897046497945 -77 43247754;541495516604000\
    78604093 -77 43247751;6841350292885902447419 -76 43247750;9054407474642737473447 -77 43247749;\
    246282551404839 -50 43247748;17956010037610097401231 -76 43247727;-26131050128728595269807 -7\
    6 43247725;-32368719881366958474219 -76 43247722;-69113924739506658950983 -77 43247719;2247004\
    431094365509569 -74 43247718;20657982593528694920181 -76 43247717;11052917425878696086291 -76 \
    43247716;5606342226049640832855 -75 43247715;-109984533445288596095 -75 43247663;-521635196687\
    0780235141 -77 43247661;-1414539905117802381575 -72 43247658;257824517161213941985 -72 4324765\
    5;2315676842564515208499 -75 43247654;-17559330746622855877585 -77 43247653;-18560126787183016\
    31177 -74 43247652;-19866373468909337174953 -76 43247651;-3087122995711366551701 -77 43247649;\
    -125537485430055 -50 43247023;-15258710542423 -50 43247021;-17210410253165 -48 43246765;-42267\
    924437857 -50 43246762;-745514249195 -45 43246757;600147320914451 -51 43246703;38695992521624\
    3 -51 43246701;-103410311752073 -51 43246698;-311039521674315 -50 43246695;39338901927375 -51 \
    43246694;126215557032471 -51 43246693;-4515738539925 -45 43246692;-40042669887351 -51 43246691;\
    19733712717715 -46 43246605;147523850089183 -51 43246597;323529804084695 -50 43246595;1792756\
    3683281 -51 43246592;-567208337689413 -51 43245999;-286079930267241 -50 43245997;-832194211083\
    139 -51 43245741;-38564012843823 -48 43245738;-549584385764435 -51 43245733;-281947984274509 -\
    51 43245679;380277112700319 -49 43245677;18373083512213 -47 43245674;806312396059753 -51 43245\
    671;-11655404167549 -51 43245670;-1542734928708247 -51 43245669;-666050121414203 -51 43245668;\
    427970334057849 -51 43245667;-37773627083091 -50 43236847;-33198839462939 -50 43236783;-228633\
    578142803 -51 43236781;-25741296582079 -50 43236687;-47168865981293 -51 43236685;-677669098170\
    95 -51 43236682;-98898048450527 -50 43236591;-49181802455669 -50 43236589;-42843866458465 -51 \
    43236586;-7153229839985 -51 43236583;-19273222311425 -51 43236559;-105794538244679 -51 4323655\
    7;-49135869529471 -51 43236554;-35504680225477 -51 43236551;3579747375015 -50 43236550;-976946\
    46565905 -51 43236527;154006151794683 -51 43236525;21096426921403 -51 43236522;16334889297217 \
    -50 43236519;23370670311553 -50 43236518;102662665357819 -51 43236517;-113371597807023 -51 432\
    36463;-63379512033799 -51 43236461;67811989495939 -51 43236458;-71070350405089 -51 43236455;39\
    838055385435 -49 43236454;-23774131061771 -51 43236453;8603064395377 -51 43236451;-11732567080\
    8585 -51 43236431;-16199212466715 -51 43236429;87403465960619 -50 43236426;101242757923725 -5\
    1 43236423;-31247664520079 -51 43236422;22045280553147 -51 43236421;-6103398514945 -47 4323641\
    9;21478530695231 -51 43236418;-81251069783521 -51 43236399;64060029526963 -50 43236397;3089326\
    9790041 -49 43236394;52903568797907 -50 43236391;-5399390827667 -49 43236390;107138638295767 -\
    51 43236389;1404126841597 -48 43236387;15830074380741 -50 43236386;42757521949937 -51 43236385;\
    -15188232975807 -49 43236367;122842128246963 -51 43236365;-3860116597157 -49 43236362;2414334\
    9936751 -51 43236359;-33912649150999 -51 43236358;35448076181381 -50 43236357;40764100595497 -\
    51 43236355;88167666907879 -51 43236354;81269569624097 -51 43236353;-19874788615123 -48 432358\
    23;-14171894827308763301051 -75 43235759;-6939502540291180459609 -75 43235757;-925749595165685\
    3070525 -75 43235663;-28629575232597714206391 -77 43235661;-18919399629629086515541 -77 432356\
    58;2913073487890328855555 -76 43235567;139108254452478310771 -71 43235565;52471993938666748595\
    1 -76 43235562;-2763163697026186490235 -77 43235559;36367321186852436717471 -77 43235535;-3537\
    7231886827553753755 -77 43235533;-7830490129956209547333 -77 43235530;-5696869997042700396771 \
    -77 43235527;-4051045761243796911635 -77 43235526;-6894898994086417470855 -77 43235503;-578411\
    399795263371565 -75 43235501;-78064727822541138563 -75 43235498;-3876168149692291954205 -76 43\
    235495;13699981924167788689609 -76 43235494;2300003974597443805341 -75 43235493;591678634225 -\
    49 43235439;39123621743176112421765 -77 43235437;379536133478829426341 -76 43235434;-193760597\
    56873221336043 -77 43235431;40489822645394670864901 -77 43235430;9385690311988452844857 -77 43\
    235429;-2893960065051 -51 43235427;-1163941543104533845545 -76 43235407;2965685259702693931815\
    9 -77 43235405;3832943354772205442805 -77 43235402;-834167350355133407123 -76 43235399;1194422\
    0841250905833871 -75 43235398;8449184260030136513025 -76 43235397;-11817186533947270072103 -7\
    7 43235395;-718295234503250998701 -76 43235394;-7445235410362014511085 -76 43235375;2957530157\
    294344208085 -76 43235373;18593588126311856188667 -77 43235370;-534675420272774250289 -75 4323\
    5367;12427327909033758693033 -76 43235366;20323403154564584763701 -77 43235365;927670908693513\
    692501 -74 43235363;3286370449274337463751 -76 43235362;12875168896390808939739 -77 43235361;6\
    3748610124443 -50 43234799;264348959428959 -50 43234735;27768684802981 -48 43234733;1829801621\
    0311 -50 43234639;16702832129171 -50 43234637;-22871311176161 -51 43234634;100159892270293 -5\
    1 43234543;233443151455405 -51 43234541;138474272197159 -51 43234538;-10454609340235 -51 43234\
    535;-63121819625207 -51 43234511;182563410353593 -51 43234509;30354797981867 -51 43234506;1276\
    59408985417 -51 43234503;65516160912061 -51 43234502;16727824991837 -50 43234479;-315758306699\
    89 -51 43234477;-6938550612703 -48 43234474;128438356979993 -51 43234471;28150450028813 -50 43\
    234470;306055990722427 -51 43234415;20233384135437 -47 43234413;53799920178839 -49 43234410;62\
    868217600021 -50 43234407;120661244235613 -51 43234406;35881159916843 -49 43234405;11599884025\
    9911 -51 43234403;122804020941 -47 43234383;80930313424471 -51 43234381;38730824458989 -50 432\
    34378;528881414883 -44 43234375;-29066908949673 -51 43234374;25799440195213 -50 43234373;34111\
    44470311 -48 43234371;4828023584461 -51 43234319;100766619054775 -51 43234317;59463791630637 -\
    50 43234314;147036033995617 -51 43234311;133126121752429 -51 43234310;2212041008103 -48 432343\
    09;14593404334809 -48 43234307;5063070532577 -50 43234306;26445619334443 -51 43234304;21254456\
    175803 -48 43233775;482029613106787 -50 43233711;2904392407095 -51 43233709;299757605390299 -5\
    1 43233615;-30593134939727 -51 43233613;18967480492859 -47 43233610;106063884702599 -51 432335\
    19;239445670229629 -51 43233517;189042490973969 -50 43233514;140093386840835 -51 43233511;1020\
    32549457383 -51 43233487;6716574362971 -46 43233485;220031110348275 -51 43233482;1701986598038\
    09 -50 43233479;-26944694442095 -48 43233478;184233493509731 -50 43233455;-2273151933205 -51 4\
    3233453;124944533819143 -51 43233450;243280887312615 -51 43233447;34636703862535 -49 43233446;\
    -93066307488261 -51 43233445;-1833050018823 -51 43233391;146013107532813 -51 43233389;72169579\
    282597 -51 43233386;-55636050727853 -49 43233383;-76630173691155 -49 43233382;30492277752301 -\
    48 43233381;27159874783641 -49 43233379;164743075923753 -51 43233359;304120839932471 -50 43233\
    357;365339553473599 -51 43233354;6550237506483 -47 43233351;-120703125690895 -51 43233350;1697\
    62585770365 -50 43233349;19104430036059 -51 43233347;-125667543142203 -50 43233346;-2591203394\
    61649 -51 43232751;-172802814724611 -51 43232687;-35198468726621 -50 43232685;-14484014876897 \
    -49 43232431;113793567790133 -50 43232429;85982542619 -48 43232426;53858697326495 -51 43232421;\
    -80685863100349 -51 43232367;-97033749143755 -51 43232365;-2953928904275 -49 43232362;-287623\
    85143441 -51 43232359;18693141052023 -50 43232357;21302596160763 -51 43232355;17494521184281 -\
    49 43232303;2635945202241 -45 43232301;-2879709880677 -48 43232298;-44626774417089 -51 4323229\
    5;22003652136275 -50 43232294;8782443023155 -49 43232293;236480237758585 -51 43232291;-1224673\
    52584397 -51 43232289;74819223097141 -51 43232271;113950726142493 -51 43232269;16773221363661 \
    -49 43232261;-42273360720401 -50 43232259;57860723133381 -51 43232257;-6745702161952947289383 \
    -77 43231727;-80652273349586756238845 -77 43231663;-47368037574419 -51 43231661;-1466139965787\
    44795939051 -76 43231407;7627628303908342304659 -76 43231405;334901655432048673783 -74 4323140\
    2;11169857671013660268113 -77 43231397;-7673466317124532773431 -76 43231343;-93229512442119501\
    04289 -77 43231341;-9293419838326703279805 -74 43231338;16423207548467140801045 -76 43231335;-\
    2326157013785923190613 -72 43231333;-20676276945132595893031 -77 43231331;-1462702905984518478\
    44789 -77 43231279;19663112627046421727885 -76 43231277;-32922218747813339248221 -76 43231274;\
    -13484074975004676845845 -77 43231271;-18510676321467629759699 -77 43231270;-29072649829678810\
    225649 -75 43231269;-819656883066091675913 -74 43231267;-56361164851957748290061 -77 43231265;\
    656732292595 -49 43122159;5218112792807 -50 43121999;-10279298830871 -50 43121997;301536167395\
    57 -51 43121994;825293066329 -48 43121871;19448525549109 -51 43121866;16533229128015 -51 43121\
    807;23301533029361 -50 43121805;-26291492430029 -51 43121802;51162575501221 -51 43121798;-4327\
    6744003577 -51 43121797;3032429689053 -49 43121796;2073409539005 -50 43121743;23601363384365 -\
    50 43121738;-29663325716065 -51 43121734;40952788777627 -50 43121732;21586832154279 -51 431217\
    31;-12424101101329 -49 43121730;-6515118771363 -50 43121679;-1363700794275 -46 43121677;465414\
    0265049 -47 43121674;10798081403629 -51 43121670;4807453092091 -50 43121669;1537016610639 -47 \
    43121668;-1218946676207 -49 43121666;-38381266282865 -51 43121665;-7814186418581 -51 43121664;\
    -2700896668381 -50 43120111;48678602755001 -51 43120047;-133172610128525 -51 43120045;-5198935\
    653549 -50 43119951;16980938430655 -49 43119949;15417664861547 -50 43119946;-14932809426083 -5\
    1 43119823;-18010888847567 -50 43119821;32209668970045 -51 43119818;9446999390733 -51 43119791;\
    40776169514663 -51 43119789;-24355567566135 -51 43119786;-15152472385809 -49 43119782;-135633\
    65295295 -51 43119781;-2613043078831 -51 43119759;28979166400611 -51 43119757;-50351729491391 \
    -51 43119754;29645883102725 -50 43119750;-10415032377251 -48 43119749;-16427256866621 -49 4311\
    9748;-65643285587861 -51 43119695;233880962956027 -51 43119693;-13725427336789 -51 43119690;-6\
    341781327847 -50 43119686;-520435769731 -51 43119685;-52148395051355 -49 43119684;-16182703074\
    19 -50 43119683;25543119612533 -51 43119682;-16618659182313 -51 43119631;30149501777199 -51 43\
    119629;2631709075799 -47 43119626;29069683940859 -51 43119622;30011179342551 -51 43119621;6290\
    128369005 -48 43119620;-15750149051003 -51 43119618;-5883392917893 -49 43119616;-676145951946\
    9 -50 43119087;12200282752499 -48 43118927;757369475245 -50 43118925;-173740912600067 -51 4311\
    8922;-1826262863783 -51 43118799;391067731279129 -51 43118794;-53788615234047 -49 43118790;859\
    15906228617 -50 43118735;-54681371519869 -51 43118733;315242299864183 -51 43118730;10162336004\
    4615 -49 43118726;64874506902421 -50 43118725;-19326272995073 -50 43118724;-51842053822025 -5\
    0 43118671;-5350742318167 -45 43118666;153183552810337 -49 43118662;-221159068907935 -51 43118\
    660;-96720338370127 -49 43118659;-176948871861057 -51 43118658;30317419012693 -50 43113967;206\
    66801921083 -50 43113807;-54978240122737 -51 43113805;-14403329524633 -50 43113802;27474091263\
    29 -47 43113679;27029719100221 -50 43113674;1471388494383 -45 43113615;-12770349065465 -50 431\
    13613;65658435935735 -51 43113610;33608404253649 -50 43113606;11196783424953 -49 43113605;6740\
    735456689 -48 43113604;50992852027565 -50 43113551;1561630173901 -49 43113546;-20563201026067 \
    -50 43113542;37450340396659 -50 43113540;-410027886171 -47 43113538;6762422099293 -49 43113487;\
    -42723655572249 -51 43113485;-56315786259399 -51 43113482;-3885177349303 -51 43113478;-937594\
    69430475 -51 43113477;47721044363947 -50 43113476;-55651105102159 -51 43113474;55571740106933 \
    -51 43113473;-25648033821881 -51 43113472;15630942220851 -46 43111919;-43396538436061 -50 4311\
    1855;-132267082000537 -50 43111853;2815516819557 -51 43111759;-3383484553055 -48 43111757;3474\
    2549131793 -51 43111754;10869565356493 -46 43111631;127331275554489 -50 43111629;-240023408910\
    7 -51 43111626;-46830182044513 -50 43111622;177827133966815 -51 43111599;103453132057985 -51 4\
    3111597;16794856339853 -50 43111594;175347326449929 -50 43111590;-74134534019507 -51 43111589;\
    190660366526401 -51 43111567;-105286647860501 -49 43111565;53782720409949 -50 43111562;-920381\
    3563543 -46 43111558;272507874546295 -51 43111557;-246185363354413 -51 43111556;-3663427446689\
    87 -51 43111503;-96274627504101 -50 43111501;2633693391721 -49 43111498;-273809305975051 -51 4\
    3111494;611528603891537 -51 43111493;75307925449137 -50 43111492;-408438571059623 -51 43111490;\
    -418169723978543 -51 43111439;-407385620952899 -51 43111437;-25565445958303 -50 43111434;-297\
    995126453025 -51 43111430;4643142403543 -46 43111429;126725333108897 -51 43111428;-30734650604\
    0843 -51 43111426;-84115106359159 -51 43111424;-109290286216475 -51 43110895;435061957122001 -\
    51 43110735;33744749010853 -49 43110733;261180648430531 -51 43110730;165728880498207 -51 43110\
    607;-89544527123183 -50 43110602;228288795800137 -51 43110598;-82895845944055 -50 43110543;-23\
    3203273194265 -50 43110541;63452697297549 -49 43110538;5181428868989 -50 43110534;-42249804111\
    8917 -51 43110533;28199678257929 -49 43110532;-29410313775803 -51 43110479;-350221273570463 -5\
    1 43110474;-285026702755617 -50 43110470;212718913997857 -51 43110468;-374192646952113 -51 431\
    10466;1724715619877 -50 43056461;3931664036309 -51 43056458;16816119271723 -51 43056141;308096\
    7082591 -49 43056138;599098016917 -50 43056133;-32515143668877 -51 43056129;-19622037990811 -5\
    1 43056128;18578622215989 -51 42991023;-1642868913589 -50 42991021;5749018512067 -50 42990799;\
    3816082013915 -48 42990797;-790371153745 -47 42990765;-18332800894789 -51 42990758;-3765203696\
    467 -51 42990757;17517057568851 -50 42990639;48794836666985 -51 42990637;-20097668753991 -51 4\
    2990633;-3772550955005 -51 42990631;195897249769 -50 42990630;14676785289633 -51 42990629;4468\
    581127895 -50 42990628;-3684277165043 -51 42990626;-18836804291831 -51 42990625;2479891592107\
    1 -51 42990605;9943407466525 -51 42990597;13237938319797 -50 42990593;8700503962227 -51 429899\
    99;1385469624483 -49 42989997;32964467606049 -51 42989775;10968725562293 -50 42989773;66483049\
    935 -51 42989741;37714300452859 -51 42989734;-870407389693 -47 42989733;4063127814283 -49 4298\
    9615;21228842032243 -51 42989613;-35801187451973 -51 42989609;5516911022823 -50 42989607;23117\
    102783763 -51 42989606;-18147251714775 -51 42989605;-19719261879961 -51 42989604;3799454788257\
    9 -51 42989602;-552858928889 -51 42989601;-6881573093481 -51 42974703;-24848499617635 -51 4297\
    4639;-5062672047631 -50 42974637;-1149024195495 -49 42974511;8945570350043 -51 42974509;228747\
    300943 -51 42974447;-3867824338089 -51 42974445;-130675741699 -51 42974415;-8651495609837 -49 \
    42974413;-872512060315 -48 42974383;36656005697483 -51 42974381;-36492090831485 -51 42974377;2\
    680314199779 -51 42974375;5037275785803 -49 42974374;-15387673062233 -51 42974373;-36017576232\
    03 -49 42974287;7419178063437 -50 42974285;3370101481415 -48 42974281;1037698792273 -49 429742\
    80;-18694595945693 -51 42974279;69737531142005 -51 42974278;-378077002645 -50 42974277;-333660\
    28952943 -51 42974275;32823627524299 -51 42974274;-46165124332207 -51 42974255;3595109583705 -\
    48 42974253"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 9147).take 495) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows).drop 443).take 495 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 443
    495 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 7350).take 305) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows).drop 182).take 305 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 182 305 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 800
    (certificateNumeral% "137576688516263918923967265962609817962652265334720706373838185117172\
    9431680904315490945093183121082198693913389001835142641193098323228667079947096573339766\
    0645379825547761403141990757084509452038694184874164022238848086343441549267705774996256\
    48367100914781976701610")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 9147).take 495)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 7350).take 305) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3650617486429 -51 42974249;6229943882986\
    5 -51 42974247;5814501940211 -50 42974246;-12991298600421 -49 42974245;-15661878330963 -49 429\
    74242;-1194147649023 -51 42974241;3403053752255 -48 42974223;1457206449371 -50 42974221;319603\
    0651193 -49 42974213;49254024974773 -51 42974210;-4242330803 -43 42974209;-4450363965241 -51 4\
    2973679;42088042559595 -51 42973615;8156867765383 -51 42973613;-53643341424081 -51 42973487;21\
    848089209697 -51 42973485;16476671091865 -49 42973481;-48684225212899 -51 42973423;-1833178483\
    9725 -51 42973421;67315327064805 -50 42973417;-31078763817329 -51 42973416;-23593955605937 -5\
    0 42973415;-10848504647 -43 42973391;51625623779 -48 42973389;4922127579 -46 42973385;40772833\
    248303 -51 42973383;-55977661617725 -51 42973359;102270715337259 -51 42973357;19477252296865 -\
    48 42973353;-58548965623361 -51 42973351;18628307316685 -50 42973350;101781986728361 -50 42973\
    349;-31660410576749 -50 42973263;9665404356379 -50 42973261;129560536578009 -51 42973257;-9591\
    1254531539 -51 42973256;108356221971805 -51 42973255;63178486776219 -50 42973254;1278587777289\
    3 -47 42973253;-5622412706787 -49 42973251;13300633418773 -49 42973250;31312561319 -47 4297323\
    1;39821405662377 -51 42973229;1657820436907 -48 42973225;-6951891812723 -50 42973223;-21166223\
    245069 -51 42973222;30188212425513 -50 42973221;39396207783781 -50 42973218;-15529014370999 -5\
    0 42973217;885060052697 -47 42971567;21932042542185 -51 42971375;-11247738941741 -49 42971373;\
    17517751894213 -50 42971368;6029657509575 -49 42971367;86421929777213 -51 42971343;-1034643540\
    69 -49 42971341;-29841011927531 -48 42971337;-20032501981851 -48 42971335;-57625029898727 -51 \
    42971334;6134896203773 -50 42971311;-16980340735419 -50 42971309;-11058249333981 -49 42971303;\
    -8505818965283 -48 42971302;-61750363798879 -50 42971301;1243126395037 -50 42971215;-583823505\
    35895 -51 42971213;34947762863065 -51 42971208;41171030095753 -51 42971207;-275418776501137 -5\
    1 42971206;-7937666449157 -51 42971205;-13870219381461 -51 42971203;19774652557151 -51 4297120\
    2;-398606925913 -43 42966447;-37979118453105 -50 42966445;23074013183613 -51 42966287;95279209\
    66127 -50 42966285;-6234325541397 -50 42966281;-164597085073 -50 42966280;-132021958683709 -5\
    1 42966223;-34512160506255 -51 42966221;5070867196629 -51 42966217;-567404570811 -50 42966216;\
    -451895527157 -50 42966215;-105397807268389 -51 42966189;-177461883179 -46 42966184;-334020888\
    4201 -48 42966182;-23920037644107 -50 42966181;19868469233629 -51 42966063;2440568698363 -49 4\
    2966061;-36342198241363 -50 42966057;39226636955367 -51 42966056;-5450363582163 -51 42966055;2\
    1198794103953 -51 42966054;33450159325099 -50 42966053;16625075585733 -51 42966050;-4906314215\
    5985 -51 42966049;-12400878842941 -49 42966029;-9471543109985 -51 42966024;-2484299902009 -49 \
    42966022;-5904479351933 -50 42966021;368424730799 -47 42966017;-1337237589085 -50 42966016;-18\
    922440990425 -47 42965423;-56784777327289 -49 42965421;-27364026824035 -50 42965263;1789504890\
    0221 -51 42965261;-13787340860601 -49 42965257;-18218553576601 -51 42965256;-78354499525741 -5\
    0 42965199;-39431562101669 -48 42965197;8222654198093 -49 42965193;5414882641795 -49 42965192;\
    9424859838403 -49 42965191;-51513089725433 -50 42965190;-167069474600545 -50 42965165;-1648877\
    87428227 -51 42965160;97253623654813 -51 42965158;-213754676840483 -51 42965157;-3161644517973\
    39 -51 42965039;-48986499472251 -49 42965037;-20923731105453 -49 42965033;662789247475 -47 429\
    65032;47557934996593 -50 42965031;41163208688747 -50 42965030;-121865555900841 -51 42965029;23\
    4066960645 -47 42965026;-60299109471555 -50 42965025;4832895600501 -51 42962415;4341633309013\
    1 -51 42962351;-23483628112161 -51 42962223;16319405959509 -50 42962221;17458646143239 -50 429\
    62217;-556098845319 -48 42962159;36625006339023 -50 42962157;606869286287 -46 42962153;-641228\
    09007497 -51 42962152;7341226494797 -51 42962151;765036657915 -47 42962127;131728947783 -50 42\
    962121;13124338897071 -49 42962119;-89116289873 -47 42962095;-8507962480519 -51 42962093;-9157\
    045524161 -49 42962089;43021852496727 -51 42962087;14598159125395 -50 42962086;-1918071599999\
    9 -51 42962085;7052846464153 -51 42961967;3244208941269 -51 42961961;10517468815183 -50 429619\
    59;-2408464802319 -49 42961957;-65898611037647 -51 42961935;-2194998192479 -51 42961933;260275\
    70405303 -51 42961929;-20017672286125 -49 42961927;1451677008671 -51 42961926;12297504430727 -\
    50 42961925;-353475697705 -47 42961921;4381470405997 -51 42961920;16228804800449 -51 42961327;\
    295016375837 -45 42961199;-37791732887071 -51 42961135;72086875786513 -50 42961133;88250606668\
    115 -49 42961129;230696106854081 -51 42961128;33095972590111 -50 42961127;-13325974443343 -50 \
    42961103;73729335816375 -51 42961101;26549916993159 -50 42961097;311293916113421 -51 42961095;\
    134032665949495 -51 42961094;-1210995613141 -50 42961071;-8532656602891 -51 42961069;-14209223\
    028051 -51 42961065;190484543415 -51 42961063;-27159076065747 -51 42961062;6522410684315 -47 4\
    2961061;-2918381847663 -49 42960943;28123775556079 -51 42960941;97396929683661 -51 42960937;18\
    0159397633807 -51 42960935;38102818135967 -49 42960934;333021915243 -46 42960933;7557179038516\
    9 -51 42960929;-7927554815849 -49 42960303;-536187101007 -48 42960301;-5175047280219 -50 42960\
    079;-11085096053193 -50 42960077;10236069076923 -50 42960073;107835875513761 -51 42960071;4516\
    028006121 -48 42960070;20205557803489 -50 42960045;160812332096301 -51 42960038;6414491774363\
    9 -51 42960037;-31305069022021 -51 42959885;-57275147921283 -50 42959878;51337680232323 -50 42\
    959877;-23381504830893 -50 42959872;12712433151667 -51 41942380;-244245951229 -51 41942379;-51\
    15421759215 -49 41942155;-13083020958939 -50 41942154;-504982646635 -47 41942153;-140496546675\
    99 -51 41942149;-1243158918935 -51 41942148;4976226481385 -51 41942063;7280220381835 -49 41942\
    059;-27991029898179 -50 41942057;-10705250186149 -51 41942055;-2359274873803 -51 41942054;1445\
    4913486009 -51 41942052;-5019678752795 -51 41942050;326073822507 -51 41942049;-1046934824729 -\
    49 41942027;3779524099227 -51 41942020;-13720528756313 -51 41942017;2225989438167 -49 41941356;\
    62632116371 -45 41941355;485803949467 -49 41941131;-2258522954529 -50 41941130;170107035295 -\
    44 41941129;-2981347360371 -50 41941125;8138417413643 -51 41941124;3418438631221 -51 41941039;\
    2269958851321 -51 41941035;-1410150856599 -50 41941033;-889348071837 -47 41941031;6573066499 -\
    50 41941030;-8937271795611 -50 41941028;-615017706605 -47 41941026;235260242183 -48 41941025;-\
    1719437277465 -48 41680271;-3948012366939 -51 41680268;6142305707899 -51 41680236;242572531285\
    9 -49 41680235;56082916454807 -51 41680172;473971555171 -45 41680171;21317445464763 -51 416801\
    70;-26395043428981 -51 41680169;-21155122102677 -51 41680079;-222445731173 -44 41680076;297500\
    67617845 -51 41680075;4183185101651 -51 41680073;-5747816499603 -49 41680071;-2899757703269 -5\
    0 41680070;38892871713291 -50 41680012;-777415926887 -46 41680011;-62527162149875 -51 41680010;\
    -26199465205751 -50 41680009;-71502549586231 -51 41680006;-26196860122455 -50 41680005;-28632\
    90130329 -49 41680004;2463021635265 -49 41679980;-8222538979331 -51 41679979;18480658479933 -5\
    1 41679977;7752081072019 -51 41679974;18075251256907 -51 41679972;338781966925 -48 41679971;50\
    41642689599 -50 41679919;5376098807389 -51 41679916;-65906572543 -51 41679915;8982285742791 -5\
    1 41679913;-6752663404757 -49 41679911;24586913367763 -51 41679910;-12745337540233 -51 4167990\
    8;4094130264731 -49 41679907;-14245875385615 -51 41679906;490234711563 -47 41679905;-272620389\
    55001 -51 41679884;77157150881 -47 41679883;7496871394907 -50 41679881;-259033267473 -48 41679\
    878;-8841573966203 -50 41679876;-656529561921 -47 41679875;-9549834836667 -50 41679873;2006863\
    2400099 -50 41679247;2101534485161 -50 41679244;-18564360601927 -50 41679212;-2182415039441 -5\
    0 41679211;-2878271687147 -49 41679148;24028264568679 -50 41679147;-5656383833509 -51 41679146;\
    -4245276214409 -47 41679145;-10859300967997 -51 41679055;34954098509843 -51 41679052;68083118\
    46769 -51 41679051;-38159609478359 -50 41679049;-12090928758479 -50 41679047;1169519920189 -4\
    7 41679046;219703880586441 -51 41678988;-2292275634987 -51 41678987;-85658580311645 -51 416789\
    86;-14214524807305 -48 41678985;82120026795083 -51 41678982;5827438421197 -49 41678981;-122744\
    09349115 -50 41678980;28244070676849 -51 41678956;393216231435 -51 41678955;-63807612367375 -5\
    1 41678953;-7453834080873 -51 41678950;12146189279267 -50 41678948;-22706540960079 -51 4167894\
    7;21309459674293 -51 41678895;-18663174828671 -51 41678892;-7924789068557 -51 41678891;-662205\
    27539297 -51 41678889;-31026795245171 -50 41678887;141211876705 -48 41678886;28071314264407 -5\
    1 41678884;13563935417587 -51 41678883;-1157484058563 -48 41678882;711295326325 -51 41678881;1\
    25693551205 -49 41676271;-37458292807011 -51 41676143;-12957384882869 -51 41676140;-8753653583\
    07 -48 41676139;64375552443133 -51 41675919;35569773138287 -50 41675916;-31049004569963 -51 41\
    675915;13813644775091 -51 41675914;9460617140503 -50 41675913;16768755935651 -51 41675909;-868\
    5674823899 -51 41675908;17986010451527 -50 41675887;35075798788811 -51 41675884;7803311359921 \
    -49 41675883;10178794674893 -50 41675881;1145086540479 -48 41675879;8413562368637 -51 41675876;\
    15286862894691 -51 41675875;-2011179780565 -49 41675823;28694862637823 -51 41675820;114156099\
    62477 -50 41675819;71697798370335 -51 41675817;-32093406104479 -51 41675815;21168584173229 -5\
    0 41675814;2129182563925 -50 41675812;-10586347920739 -50 41675811;1955356195135 -49 41675809;\
    11884632190029 -51 41675791;-5032145134367 -51 41675787;13424473974397 -50 41675780;2069071045\
    481 -50 41675779;3597146526379 -50 41675777;-50192559979415692017 -74 41675247;448744764076831\
    3726165 -77 41675119;3389463304697 -49 41675116;6495087236075 -51 41675115;5744888640025045506\
    087 -75 41674895;13443248535102518101791 -76 41674892;343912171677276026325 -76 41674891;-3367\
    479292063321564595 -76 41674890;-1371490372711710042471 -75 41674889;2660355985716222477429 -7\
    7 41674885;1514093749277574876297 -77 41674884;2877880483451192378057 -76 41674863;12833162768\
    620290762019 -77 41674860;3308946564335527217091 -77 41674859;579470273045184631675 -77 416748\
    57;356806145055561933977 -76 41674855;2362478578323967277101 -77 41674852;17842770024733142924\
    3 -74 41674851;41415260706599510555 -75 41674799;5343035080669 -49 41674796;7488693410843 -50 \
    41674795;377139029227178991733 -76 41674793;-1558227250680233710681 -77 41674791;2094042337630\
    7 -50 41674790;-5051112205790440073131 -77 41674788;17431969881540502249 -74 41674787;-7380937\
    440673 -51 41674785;-35506587584871 -50 41672079;-1445925623593 -48 41672076;855871172181 -48 \
    41672044;9947147202665 -51 41672043;69360596887793 -51 41671820;32490724390069 -50 41671819;-3\
    922846038817 -51 41671818;2220851662313 -49 41671817;12548071120265 -50 41671813;890772630717\
    3 -50 41671812;-89197888776995 -51 41671727;-1309136829295 -47 41671724;42905248217063 -51 416\
    71723;-3265977252315 -49 41671721;-39334352676811 -51 41671719;10997943321515 -50 41671718;200\
    1698619435 -50 41671716;-12413162362219 -50 41671714;-2168985617775 -49 41671713;-140560944163\
    1 -50 41671692;5428726113009 -50 41671691;104270872095 -48 41671684;-1140672434153 -48 4167168\
    1;4549216172608139299303 -77 41671055;1590143909680068347969 -77 41671052;-4051747627694191269\
    23 -76 41671020;-4186642763313 -50 41671019;-3282732180527309729757 -77 41670796;1380391305832\
    675504777 -77 41670795;-761348850666421828027 -76 41670794;-9644670170574136579867 -77 4167079\
    3;-3050123164590250487435 -77 41670789;-4224625987571782709269 -77 41670788;-13574953017521832\
    45739 -77 41670703;-2670431989369782447977 -77 41670700;-852977712871338106493 -76 41670699;-7\
    95797635516911917217 -74 41670697;-829315626530912057659 -76 41670695;1976189620905283420603 -\
    77 41670694;-36464584804699688701 -76 41670692;-4486544527181933387549 -77 41670690;-142622405\
    686753317993 -76 41670689;-4039924489259 -51 41549295;-34999221244737 -51 41549167;-5157549469\
    0235 -51 41549164;-12504886721615 -51 41549163;1289975223521 -48 41549103;8939937576945 -48 41\
    549099;-10542003663211 -51 41549098;-5043884584023 -50 41549097;-424874055381 -49 41549007;183\
    56649321277 -51 41549003;-5554125094525 -51 41549001;-13788591601365 -51 41548998;-90646074214\
    1 -50 41548943;-92512692674323 -51 41548939;-12420936580603 -51 41548938;-10070000484081 -49 4\
    1548937;-1636417135453 -49 41548934;-2467697568529 -47 41548933;-4754992477579 -51 41548932;-3\
    338100127451 -49 41548879;-1342341739675 -49 41548876;-13126327523987 -50 41548875;35511859145\
    963 -51 41548873;-1436643244587 -50 41548870;10129815935621 -50 41548868;498596202525 -50 4154\
    8867;-5353549311745 -51 41548866;4279817399379 -51 41548847;-2083474559087 -50 41548843;171287\
    52189303 -50 41548841;-14764994719177 -51 41548838;-9152019247549 -51 41548836;-5148941999669 \
    -51 41548834;7517681562501 -51 41548833;-19204693875531 -51 41548815;1307862734063 -51 4154881\
    1;1175051439823 -48 41548809;1331956456613 -50 41548806;-7319562221427 -49 41548804;-185145707\
    9383 -49 41548802;6124805300695 -51 41548801;4267386827879 -51 41548271;4865851834931 -51 4154\
    8143;6272153281745 -51 41548140;-1158868530803 -48 41548139;7053047833697 -47 41548079;1828595\
    74238489 -51 41548075;-32657968191245 -50 41548074;-291059620829 -46 41548073;-8599731176205 -\
    51 41547983;97148233163135 -51 41547979;-84120674857925 -51 41547977;33017590874801 -51 415479\
    74;16677709784939 -50 41547919;-179509092289107 -51 41547915;18461708141397 -50 41547914;-9698\
    712684757 -51 41547913;153054200982263 -51 41547910;22873417810445 -51 41547909;-179798243845\
    1 -51 41547908;-19472432539175 -51 41547855;-52577494136525 -51 41547852;-84970362846131 -51 4\
    1547851;-17238031349101 -51 41547849;2220105532261 -50 41547846;17095960048521 -49 41547844;10\
    304099511537 -51 41547843;-12355941696291 -51 41547842;10556930303491 -51 41547823;-2232064527\
    173 -47 41547819;-7077425216385 -50 41547817;8579470302283 -49 41547814;27290436596213 -51 415\
    47812;3855120226935 -50 41547810;-1170786611139 -51 41547809;-9321694044533 -51 41547247;27103\
    1643979 -47 41547119;29765040983697 -51 41547116;172303428215 -45 41547115;-3900368281345 -49 \
    41547055;118150641954989 -51 41547051;-19258047780957 -51 41547050;26708239871107 -50 41547049;\
    1810217411561 -50 41546959;-28410002412295 -51 41546955;-17006241895273 -50 41546953;19848032\
    996841 -51 41546950;-1689394542597 -47 41546895;-99106596842523 -50 41546891;65626184721685 -5\
    1 41546890;-1138598558997 -49 41546889;4420134242213 -51 41546886;3229318934833 -51 41546885;-\
    12374785727321 -51 41546884;27107156021113 -51 41546831;71276343921159 -51 41546828;3772579719\
    5565 -51 41546827;6849512296923 -51 41546825;447963877687 -46 41546822;-13025020054323 -50 415\
    46820"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 9642).take 452) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.rows).drop 426).take 452 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 426 452
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 7655).take 126) =
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.rows).drop 487).take 126 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 487 126 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 578
    (certificateNumeral% "501022417658417310285790043792124926530770788061011399746086082811080\
    14334891912053656137061399254645157658624")
    ((EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 9642).take 452)
      ((EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 7655).take 126) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge05Part0029Slice027
end
end
end

/- EN.Certificate.ReplayResidualRows.Merge05Part0029 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge05Part0029



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge04Part0058.source ++
    EN.Certificate.ReplayResidualRows.Merge04Part0059.source
/-- Consecutive entries of schedule, part 0. -/
noncomputable def scheduleChunk0 : List (ℕ × ℕ × ℕ) := [
  (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (367, 145,
    (certificateNumeral% "663097648546382189540509664195761120133941534396463623253951969190879\
    329350044500710741")
    ), (512, 0, 0), (512, 0, 0), (483, 240,
    (certificateNumeral% "119143813612884273360568327243710960496353893294133827512681901216644\
    8864297991334053552019535205967859574133401699830464032969943075453857167051126199218084\
    5754326494656077809787369960975127930915766833492242819908232277493890121462278608005163\
    9061124154344653130264785590806379704872081336376181435265974272")
    ), (509, 6, 1686), (486, 182,
    (certificateNumeral% "118419473850166148642093266460548941116526883538317522869422571580609\
    9171463976371263493907713851511466961408816472536937580842189184506841523505073051604041\
    4144564783878690508139547798431511362014606504081460821373609079463924576446285000841196\
    0509048471239812159889718686314424290195501598238149802717085696")
    ), (466, 368,
    (certificateNumeral% "549560587241082591512418343405971350549689383618085725092777821519022\
    2921090682582972865680177589091233281991087745304079228143514475885062352591909505233974\
    9719404324457404356111998662007099883116047137453872538480742204706669288522825640098934\
    81557295394401033624903920298")
    ), (437, 299,
    (certificateNumeral% "119495097047145711857654037643427414489516778274904289255854714381917\
    5931015263844966298688670995256636221036260646689990400098675138698807000329724631987374\
    3268803272135845926588568206602810345047360735875000518670461322115290252953794110806275\
    4857897375707306370142987052224923146098595730827694793633562624")
    ), (363, 356,
    (certificateNumeral% "251231377165341357974058691710032335681426233510157292622178509000059\
    9886149568473484466651960114574434041047416822773103748007028164648511932033261112071440\
    3571210466000460070709923889969859201082940932845425867739877472806479353153075585813982\
    502769774837200857631050924722140235224242499483810682997418")
    ), (332, 343,
    (certificateNumeral% "392806483325628109721125035585004183737326512732754976220019342373463\
    7325339925830293648853399970254813816394730398093111119612784232008650070084868111069742\
    5052476876605327118037660483352980676201967435433882150570652075121898602426955657860173\
    30200462239547485590613123274384684342031271330456829083080021")
    ), (305, 346,
    (certificateNumeral% "116865032316635346282076573997137872156531267805984126430702120912358\
    9647854021899177258766155558199323262795075789425677849897472678016120037344368107444714\
    6752313959176040198221884311450445851833779348237458690310609265819658398255721505812056\
    1345974277832202893783539151975692487981418877242207241415337")
    ), (473, 112,
    (certificateNumeral% "299560661236261479496468959784386427586633541620174085833467477786405\
    6400978615873265073982098191596461960671655332036963961608693350673408126191836800671990\
    9908786291859471651104621814299399879940060398390763194235895682414727414401289442419538\
    829869649140091430734977228063636574814315629914157190217028949")
    ), (509, 148,
    (certificateNumeral% "597265264580747789481225753109905533238862720880041875138090873822569\
    2406822931432327526431724314602144")
    ), (491, 275,
    (certificateNumeral% "117030000420920350367839779956592018557747966362272012452598650571767\
    4550842191444334852274509037547440094149410881676153446276345164841103429209029575240002\
    1581861641162781109833861260005884891051045167179221544066580385821880996454723144919531\
    2088702579711340107630890967544578920700167295487725402524221440")
    ), (383, 443,
    (certificateNumeral% "283808189971159568043763644867542609392861884022379043139498287892727\
    5977691708011364044852631847079565273507218722280619760733650405919770017184831944584398\
    0545532154559429270629211729930347833360632742189381444204565835315556080188214462605317\
    747621162248071060991648758423632275002602090339352821364074118")
    ), (442, 246,
    (certificateNumeral% "119670652131183008547270002395152373977984593546448959381257477532730\
    0849597083830450509828490244057215236162357719296303342158443497437900318214068465641566\
    9702904309992576817715504743395243205120853834548384338200271197492135447020420216490212\
    6790967129532518423758589602570999685045755570545072082877326677")
    ), (441, 314,
    (certificateNumeral% "305453660194644231285812429366152853851945313890755844670010832085225\
    7274195846092697459016498509762027113459220882466931676964120618593009555696580798724370\
    4261694506550251980234108239443909745160248375831208155877071428587071795770561223142109\
    1424898")
    ), (367, 312,
    (certificateNumeral% "185039514499913452802639413538435128384336110928795799208950239036701\
    0331682602551332166407250258029127437156790706173662525859031195013279387797353505445683\
    2097667651350371409802218484403159426462213104901537659891207776373415550233930858728349\
    76262690655350004359192614699139026827732210927695492789829632")
    ), (389, 258,
    (certificateNumeral% "105567656747774020102535923344749238354019867978430792766854327397267\
    1764726667910904239394352482055380207767720816862933000205936489806159983559612841822436\
    7326144153084779603116190616488647179886428748108931241589078198007714380944208607657326\
    2111426743135872432978820542742584507221909671738965400807448598")
    ), (389, 210,
    (certificateNumeral% "481965048952430774820852211471983872540264470369948556084013574228017\
    9963227020464499339306159450695916704724081884999775120321085657627983203400711715429148\
    86928897004499169104339287890698098811804436768203030750099581593")
    ), (491, 187,
    (certificateNumeral% "119846208989078770101965956212703101314972113165887854570591378487445\
    8092555864563355583267146267707674580930153148189701868929236372648120956201728192016572\
    3048845441650189420024850801387747902290620713095325916632035626317152583899949251696144\
    8124494168477463370860530811082581553157430087945204800256212992")
    ), (495, 305,
    (certificateNumeral% "137576688516263918923967265962609817962652265334720706373838185117172\
    9431680904315490945093183121082198693913389001835142641193098323228667079947096573339766\
    0645379825547761403141990757084509452038694184874164022238848086343441549267705774996256\
    48367100914781976701610")
    ), (452, 126,
    (certificateNumeral% "501022417658417310285790043792124926530770788061011399746086082811080\
    14334891912053656137061399254645157658624")
    ), (496, 143,
    (certificateNumeral% "114140639959219211817822500380771216883596612857507427001197444339056\
    1813630009636366639671815025944751663677182713560578586648785425465331947093415976872120\
    3146564368758912646803323152346805813529902775386290704751735702920417594997559936077504\
    1510541838293289251696248814263272700142582239765448156327706624")
    ), (429, 221,
    (certificateNumeral% "235991931042090136637656631309784513168751570444779935733478506276085\
    7195030073731080467332986655775008910537858447849339074467881972351045058626121267596408\
    9263597485430748307383938984830201855885344684709388098851604173007491488942206166639476\
    682542827535711722801145989155173782868")
    ), (444, 213,
    (certificateNumeral% "605068729035504668010674081909706931633400782078005773233702902503813\
    6899356497721890564136318596192144262649995592782591468739312295396974766914123043127945\
    5622551760606497903966277471192319506329569212162679345089160226625584431950613918509791\
    71722161221196479817932622468044117")
    ), (362, 279,
    (certificateNumeral% "455203037221270827493952476022209389783241267126470431691268362475943\
    7077922418812492494142273104796934430582837080863579531807181543810064692461377602591511\
    014828664133054518348803254935264877017678231850140781769793687580902031417166908096512")
    ), (335, 192,
    (certificateNumeral% "110175994747070070923763906531096716417204548407379454242573978965799\
    627678968237249159048540096994339429673101566129034581")
    ), (509, 315,
    (certificateNumeral% "266112041271295974886163886465527594137625008417355134655214279022767\
    7583992178361669713579113378794802853214859852744681098359547657453410125516521807825853\
    4619553967206594944853641937492417259920378416414517421513833460401583456923638783804813\
    035197493819607505418065049329305272769117683712")
    ), (473, 202,
    (certificateNumeral% "117037242033691546158305621123355107512291916823067591308448899399841\
    4080329555094627656596390229311595603720501477313236118131307198551274070576745093610320\
    4934838343654699493192796646530532243114913290711032004537803622857565483189982946827245\
    6773477172393321596344800805330656251399968963139087611545518080")
    ), (443, 251,
    (certificateNumeral% "279038635339080452771628894084138340416134373135337555981825711750603\
    7129610916227644888219737010467074750232102069347935890535783001782843870743472602100566\
    8194816673885200278421854768433449402052954290425056129333735004023341447327380224417412\
    041402045709044806389622060730483507794484668823938729")
    ), (475, 190,
    (certificateNumeral% "664896775027276237124847660246194286792700283320590917178526040190963\
    5465025379367039379517091172668917929955969944284576556095367172473648819331175468108501\
    2490412130236753509560289453785315400007873241724326273549210408713668351247240104990522\
    39249728873360990610876216941445172810755908399267840")
    ), (469, 248,
    (certificateNumeral% "230815402588951238319600903903344062405502009135598392647806627179896\
    3678596656848790154719454860161325071187147288254351177035662123448149652882180272202149\
    0916787316139461867402796448454011969981132310382077668453853203355461572143959256911855\
    441960563775773065702218924032")
    ), (465, 129,
    (certificateNumeral% "117037313465043600513191045599779545611251340193955482496686066046954\
    4706452812413551882801319216757600582690127271609536010268086531720064369899960921432119\
    0713668150727447836864885024444152034821927298850704385679490288151159839489943966398730\
    5435670771258071845790362783508179229939658787655815901741056")
    ), (462, 208,
    (certificateNumeral% "114140639957944631646277293287636843910875379895716530707973505993691\
    6482173493215455504020598828736311017829287835459215811372954164200260685950675984695890\
    5402652277686564064080394562521273002631722444910575098915787272716573399965190509174888\
    2075102469165914287461338848370936516824157217116518329842925568")
    ), (478, 155,
    (certificateNumeral% "406029966883494162304839660191293606435533531117287512717428031626367\
    1587960886196032000260659783276924211123287728367434186920062272278049741456420792843872\
    7480039099920454469278880411994017670844971291348425054266767656056224846567160464591354\
    4823808046973609370399745535814350189625344")
    ), (416, 137,
    (certificateNumeral% "916402278326888929192839131485782474904831880270146125922278250886531\
    6485961661465547295263040784048821581072850703421142764230725882335068540643970410519813\
    9393770298632832216001866653295797060539696083173641440044500799605002842733898762638824\
    576707937334938543952170517693637269922276333515610364442218496")
    ), (350, 299,
    (certificateNumeral% "227127947893859722891193556969710785771721076727072035052835837870833\
    6400615587181645079045034985166537331393033206234504732012501286786911530037514438847795\
    7810831475181551682670547455226889292544472864550316754874237810861527570890626127725024\
    131418280872874712916449548218849447322711697459046597451204644")
    ), (366, 390,
    (certificateNumeral% "288971584576502572597067780165663008551833001306140893691002944376071\
    9079844403711616942558597345695347247075111319440590174476716987352400108145504695741688\
    9947496328763091302928065809995285871937675748411644091382341568184575509853333381894294\
    5116975043722023552716303549504478361514181419909889097275009")
    ), (297, 363,
    (certificateNumeral% "105051975149686395950954765583155396113987078870127949825437033020733\
    5685872011327548429191468682939599376397428730743098487552058428164485039498806530636081\
    7597016879011732576941188874885767726938493030497393148933802443530583284410431498127261\
    9434453700586132607476123239631147329070180920643618693292862036")
    ), (203, 421,
    (certificateNumeral% "584085069030388828307457507792810596156528025647064749971284137533811\
    5241301119764477529527109864662816034240425856747650725385517773300341900744131510125991\
    9875018624312822274303886046686203885457467221361168636087939250909477661145878366973208\
    64730341271853080243130988958264628404301990275437392381240681")
    ), (360, 257,
    (certificateNumeral% "288162337703593729796382860453040365077440884500695144513278615742567\
    7955895186519502445843079428371512772071978567486751953246070700335256067363474902189230\
    2420458201472603159889689677223997236047658083163022692067366629335695597321098662120756\
    927717190618989057698219022785054553932404246353272847210255429")
    )
]

/-- Consecutive entries of schedule, part 1. -/
noncomputable def scheduleChunk1 : List (ℕ × ℕ × ℕ) := [
  (374, 355,
    (certificateNumeral% "243218104671620995711134353868089233279137981692011753245862457832581\
    0246407285952660011036144289833243227135584908194028657454181825514350835826330381653758\
    8936996431156756647813999356061557847856514105574957659157823843981961432700514002534118\
    292276655341116536507022764440745989812888527992285759226946580")
    ), (399, 431,
    (certificateNumeral% "118866243842149951869824989226536985293204711502542019880875704498674\
    9696257701038707503765579612911389359553802560297603561549991800527339466668425681455020\
    2050957678195642828342001724903172547657780484704372335509999198924384463096562778511962\
    5447104107335368312688783391289416459499033947114096654039490906")
    ), (286, 486,
    (certificateNumeral% "113433486597048631275373373783989019724046651689039863428042024840761\
    0592456146337742702092152016191035195697246026820207740709303016977279356369155928166214\
    3293364662190203702031619869838341509610626445990972265523050332777015175481529387890481\
    2873980838374894753657158872724805706516655352971880338901652")
    ), (237, 413,
    (certificateNumeral% "118922940865053922550709309909671385398303099162428429521561610653011\
    0460023221127154540713068227967767659937004824921915474285035966140720150674999990620912\
    6465784354471763088149101226931351389031872981875846215128858296511831252560022271789919\
    6138479106789058656577189387957269156556956390847347822776702294")
    ), (236, 468,
    (certificateNumeral% "731138914745312602332878277071997238756087744412586343029205324204652\
    5529034839939834368895230974493302223901953801957652989505590900873083065530877242063576\
    5230647269367687804826133306833864293677674729985123000452142651639186145058473712976581\
    19601880046427944113442833985751380056619251263756293513761110")
    ), (470, 288,
    (certificateNumeral% "118090542110147258808724214068002885502159878246323662664042304090667\
    3124264057835367966505899415064028421584261666799521068850953660402283452482584074944273\
    6427561883754672598320688973088068744644224477749028660130414121845360878109407592963782\
    6579191928058514749560058163626132228058024498060501778573203098")
    ), (460, 300,
    (certificateNumeral% "179955855101187994696093580807097964400685261490463207431537200261494\
    1920957542235973190455659361514300385429767204260430293496090154805032870136681848481696\
    5575163659139032386304758489804384709198930093728978441320073896671564191448111879263970\
    39900288975190117141774870612253361826182948181243831671327298")
    ), (391, 312,
    (certificateNumeral% "151700589571333195534136875122225144972992994344678599689523138333782\
    3537739944930002357652668901132903789089279147950924832069365445324740868121317023934464\
    0472182858393175424131814967256948990134867062336790441787932053243919337845089509268598\
    46457002459167095433566038151370129125603890174390078737125412")
    ), (392, 422,
    (certificateNumeral% "116155889803518914824237043384571933693318574159804291614006763236164\
    2619366079247585805087591387562502359255817326297188421227196483022110632355384248577414\
    7445521624577615854840275097694101105430443169175846104412573378092851288702963462603604\
    8624041305845798030533090221917124008079698426571272011647591458")
    ), (299, 395,
    (certificateNumeral% "114138920166704891989843056444829830483193808016033969887127748929495\
    0781904004039321120670076376481438276868706082227516716461920372713750361853723181461594\
    1277497947626052405323300007697323555657802392961824188976869053879668690808557239403323\
    6353056670007211497549920408047620968900455415801192261929510213")
    ), (350, 426,
    (certificateNumeral% "105073833780666977974587546622800095561698268820701859259707041300216\
    9395389181218302298456883810915157323794473599103437968438430381983172307229280803219592\
    4414898050336578510286514487910818006987745552050693634124812745202143168505859644473816\
    5337882738296805982040478336950400909712416316078975138")
    ), (457, 279,
    (certificateNumeral% "288193015537549061768511744461419589957078451996305423324733464643401\
    4039652776918864364255923255040658929091876843450875005691163048824578766380371016633295\
    9187245952017096088845288810841345998035542939553829106862393712338107752498119685609061\
    105641101958770282357956862873559952615656064250621068670489941")
    ), (402, 341,
    (certificateNumeral% "112443706169516131682020390486108572411339899917381852562020354371953\
    9976348803941569844451520777487249833017751139205761161285921628342752408576407408366744\
    6292804887466185557698090210833611180914454070235729895976865092556279052725637608371356\
    9398341838392325995610858104516293248643912224111172203123396644")
    ), (320, 312,
    (certificateNumeral% "114135045959364770746760083394632483283855489016885336599788717677542\
    2104242664947520133305430848726916708236135798731876979086969038843997652209047931128467\
    5898965584369213235524117726521880650683772301313039249644893832836316778437044416191629\
    6272777570744517961184609840753569359101692853588054363062405632")
    ), (400, 429,
    (certificateNumeral% "969796467389589747302410014957555923950938869995208114372991877100342\
    8275688320112560979914436206094999891308624091911909354514542039406764502265847008524226\
    2077056278118972675553651681827268611391183590119468360804365782188342436863303990698638\
    099642154809521511658076812796873567304507792002219886426723753")
    ), (301, 445,
    (certificateNumeral% "299551526180710922512245258468375286849565612763007710842645403176370\
    9485752351208584312812062507740154871559093095994671896127181631893785565813174338861669\
    1758488972493378973938982408740157743265026987486686081012811816139698873674349190059474\
    702126366718437499284297158528280360878123695355409440591406438")
    ), (345, 357,
    (certificateNumeral% "105162125658498646544241399152004481578675883952815119431010076373787\
    4052018040371823469614419050254650913866774895602590719561466299045877481080456269848643\
    7234178246775535520368502627000332766176547158837822582678595074746911596702593767155924\
    2572539969282280137032483485670987367550493674166987793978793")
    ), (318, 415,
    (certificateNumeral% "917571461826370146654006456883698806741731579710530840738652095201241\
    5876101944485323726400327881498274566682844128336414669393233293769434149813204062994947\
    1325340751466492211407215802920852476105571367362727731123713363652025994111603587866273\
    211021235712731628416718266178209151584607824581155822073371028")
    ), (458, 344,
    (certificateNumeral% "119839329235817594405625503757370479973342386973356444272378105595669\
    2530852590955493719141643931171012070170711558019235723750036669097470020721361996672897\
    9837842467889724692586792369198397351546633091006654340341175595603522422385697251686077\
    4779829439251375437864498743974644508568472913610687551098751616")
    ), (188, 170,
    (certificateNumeral% "508000035617499920605806162054370453940407748112302677849238985928723\
    267787710286179222163915959827566139195020385386289849598367780705816390280"))
]

/-- The successive input slice sizes used by this coefficient collection stage. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) :=
  scheduleChunk0 ++ scheduleChunk1
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice066.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge04Part0058.rows
    EN.Certificate.ReplayResidualRows.Merge04Part0059.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge04Part0058.rows.drop 25009 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0058Slice048.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge04Part0059.rows.drop 19782 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038.prefixPageLength))
  simp only [schedule, scheduleChunk0, scheduleChunk1, List.cons_append, List.nil_append,
    ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge05Part0029Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice044.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice045.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice046.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice047.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice048.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice049.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice050.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice051.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice052.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice053.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice054.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice055.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice056.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice057.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice058.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice059.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice060.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice061.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice062.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice063.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice064.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice065.checked,
    EN.Certificate.ReplayResidualRows.Merge05Part0029Slice066.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge04Part0058.checked.append
    EN.Certificate.ReplayResidualRows.Merge04Part0059.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge04Part0058.rows
      EN.Certificate.ReplayResidualRows.Merge04Part0059.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge04Part0058.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge04Part0059.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge04Part0058.rows
      EN.Certificate.ReplayResidualRows.Merge04Part0059.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge05Part0029
end
end
