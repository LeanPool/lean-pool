/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P024
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block281.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block306Matrix

/-! Check gluing witnesses and assemble the verified table for block 306. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock306.B0000 -/
section
/- ENReplay.Batches.GluingBlock306.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows000From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00021;v00049;v00024;v00173;v00210;v00050;v00196;v00034;v00123;v00058;v00144;v00144;v0028\
      5;v00379;v00344;v00311;v00022;v00217;v00053;v00182;v00252;v00477;v00509;v00491;v00515;v0\
      0400;v00330;v00330;v00424;v00582;v00641;v00612;v00547;v00660;v00021;v00049;v00021;v00049"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00021/m10071;v00049/m10072;v00024/m10071;v00173/m10074;v00210/m10073;v00050/m10072;v00196/m10\
    074;v00034/m10071;v00123/m10075;v00058/m10072;v00144/m10076;v00144/m10077;v00285/m10080;v00379\
    /m10080;v00344/m10080;v00311/m10081;v00022/m10071;v00217/m10083;v00053/m10072;v00182/m10083;v0\
    0252/m10083;v00477/m10088;v00509/m10084;v00491/m10089;v00515/m10090;v00400/m10091;v00330/m1009\
    1;v00330/m10092;v00424/m10091;v00582/m10093;v00641/m10093;v00612/m10095;v00547/m10093;v00660/m\
    10096;v00021/m10071;v00049/m10072;v00021/m10071;v00049/m10072"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 38) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 38, Row000From000Claim j := by
  exact RowCheck000325.sound (fun j : Fin 38 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 38, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 38) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00014;v00050;v00196;v00262;v00015;v00231;v00058;v00144;v00029;v00115;v00139;v00344;v00429;v0\
    0405;v00335;v00053;v00182;v00019;v00163;v00187;v00491;v00515;v00472;v00499;v00330;v00271;v0030\
    6;v00365;v00612;v00660;v00577;v00542;v00636;v00049;v00014;v00049;v00014"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00014/m10072;v00050/m10072;v00196/m10074;v00262/m10074;v00015/m10072;v00231/m10074;v00058/m1\
    0072;v00144/m10076;v00029/m10072;v00115/m10078;v00139/m10079;v00344/m10080;v00429/m10081;v0040\
    5/m10081;v00335/m10081;v00053/m10072;v00182/m10083;v00019/m10072;v00163/m10083;v00187/m10082;v\
    00491/m10089;v00515/m10089;v00472/m10089;v00499/m10086;v00330/m10091;v00271/m10091;v00306/m100\
    91;v00365/m10091;v00612/m10095;v00660/m10095;v00577/m10095;v00542/m10095;v00636/m10095;v00049/\
    m10072;v00014/m10072;v00049/m10072;v00014/m10072"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 38) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 37, Row001From000Claim (indexAfter (n := 38) 1 j) := by
  exact RowCheck000325.sound (fun j : Fin 37 => Row001From000Test (indexAfter (n := 38) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 38, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 38) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows000From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00026;v00176;v00214;v00051;v00199;v00036;v00125;v00059;v00146;v00146;v00288;v00382;v00347;v\
    00313;v00025;v00218;v00054;v00183;v00253;v00479;v00512;v00492;v00516;v00401;v00331;v00331;v004\
    25;v00584;v00643;v00613;v00549;v00661;v00024;v00050;v00024;v00050"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00026/m10071;v00176/m10074;v00214/m10073;v00051/m10072;v00199/m10074;v00036/m10071;v00125/m\
    10075;v00059/m10072;v00146/m10076;v00146/m10077;v00288/m10080;v00382/m10080;v00347/m10080;v003\
    13/m10081;v00025/m10071;v00218/m10083;v00054/m10072;v00183/m10083;v00253/m10083;v00479/m10088;\
    v00512/m10084;v00492/m10089;v00516/m10090;v00401/m10091;v00331/m10091;v00331/m10092;v00425/m10\
    091;v00584/m10093;v00643/m10093;v00613/m10095;v00549/m10093;v00661/m10096;v00024/m10071;v00050\
    /m10072;v00024/m10071;v00050/m10072"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 38) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 36, Row002From000Claim (indexAfter (n := 38) 2 j) := by
  exact RowCheck000325.sound (fun j : Fin 36 => Row002From000Test (indexAfter (n := 38) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 38, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 38) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00764 v01842;v00785 v01878;v00199;v00801 v01858;v00179;v00759 v01281;v00209;v00779 v01318;\
    v00779 v01298;v01118 v02042;v01140 v02100;v01155 v02079;v01134 v02058;v00174;v01017 v02518;v00\
    197;v01050 v02528;v01072 v02550;v01292 v02640;v01308 v02585;v01350 v02716;v01371 v02673;v0184\
    7 v02625;v01884 v02646;v01884 v02570;v01900 v02680;v02048 v03028;v02064 v02875;v02127 v03043;v\
    02106 v02870;v02148 v02972;v00173;v00196;v00173;v00196"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00764/m10097 v01842/m10111;v00785/m10098 v01878/m10112;v00199/m10074;v00801/m10097 v01858/\
    m10111;v00179/m10074;v00759/m10099 v01281/m10113;v00209/m10074;v00779/m10099 v01318/m10113;v00\
    779/m10100 v01298/m10114;v01118/m10102 v02042/m10115;v01140/m10101 v02100/m10115;v01155/m1010\
    2 v02079/m10115;v01134/m10102 v02058/m10116;v00174/m10074;v01017/m10103 v02518/m10121;v00197/m\
    10074;v01050/m10104 v02528/m10123;v01072/m10103 v02550/m10118;v01292/m10105 v02640/m10124;v013\
    08/m10105 v02585/m10124;v01350/m10105 v02716/m10124;v01371/m10105 v02673/m10125;v01847/m10107 \
    v02625/m10127;v01884/m10107 v02646/m10127;v01884/m10108 v02570/m10127;v01900/m10107 v02680/m10\
    127;v02048/m10109 v03028/m10129;v02064/m10109 v02875/m10128;v02127/m10109 v03043/m10129;v02106\
    /m10109 v02870/m10129;v02148/m10109 v02972/m10128;v00173/m10074;v00196/m10074;v00173/m10074;v0\
    0196/m10074"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 38) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 35, Row003From000Claim (indexAfter (n := 38) 3 j) := by
  exact RowCheck000325.sound (fun j : Fin 35 => Row003From000Test (indexAfter (n := 38) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 38, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 38) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows000From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00838 v01985;v00265;v00859 v01931;v00213;v00796 v01339;v00268;v00853 v01397;v00853 v\
      01356;v01161 v02121;v01203 v02232;v01270 v02195;v01231 v02137;v00212;v01038 v02538;v0026\
      3;v01066 v02544;v01105 v02550;v01329 v02661;v01329 v02606;v01408 v02771;v01408 v02689;v0\
      1863 v02701;v01937 v02756;v01937 v02612;v01953 v02760;v02085 v03048;v02085 v02896;v0220\
      1 v03083;v02180 v02912;v02201 v02993;v00210;v00262;v00210;v00262"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00838/m10097 v01985/m10111;v00265/m10074;v00859/m10097 v01931/m10111;v00213/m10073;v00796\
    /m10099 v01339/m10113;v00268/m10074;v00853/m10099 v01397/m10113;v00853/m10100 v01356/m10114;v0\
    1161/m10101 v02121/m10115;v01203/m10101 v02232/m10115;v01270/m10102 v02195/m10115;v01231/m1010\
    2 v02137/m10116;v00212/m10073;v01038/m10103 v02538/m10117;v00263/m10074;v01066/m10104 v02544/m\
    10122;v01105/m10104 v02550/m10119;v01329/m10105 v02661/m10124;v01329/m10106 v02606/m10124;v014\
    08/m10105 v02771/m10124;v01408/m10106 v02689/m10125;v01863/m10107 v02701/m10127;v01937/m10107 \
    v02756/m10127;v01937/m10108 v02612/m10127;v01953/m10107 v02760/m10126;v02085/m10109 v03048/m10\
    128;v02085/m10110 v02896/m10128;v02201/m10109 v03083/m10129;v02180/m10109 v02912/m10129;v02201\
    /m10110 v02993/m10128;v00210/m10073;v00262/m10074;v00210/m10073;v00262/m10074"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 38) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 34, Row004From000Claim (indexAfter (n := 38) 4 j) := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row004From000Test (indexAfter (n := 38) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 38, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 38) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v00016;v00234;v00059;v00146;v00030;v00116;v00140;v00347;v00431;v00407;v00337;v00054;v0018\
    3;v00020;v00164;v00189;v00492;v00516;v00473;v00501;v00331;v00272;v00307;v00366;v00613;v00661;v\
    00578;v00543;v00637;v00050;v00015;v00050;v00015"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00016/m10072;v00234/m10074;v00059/m10072;v00146/m10076;v00030/m10072;v00116/m10078;v0014\
    0/m10079;v00347/m10080;v00431/m10081;v00407/m10081;v00337/m10081;v00054/m10072;v00183/m10083;v\
    00020/m10072;v00164/m10083;v00189/m10082;v00492/m10089;v00516/m10089;v00473/m10089;v00501/m100\
    86;v00331/m10091;v00272/m10091;v00307/m10091;v00366/m10091;v00613/m10095;v00661/m10095;v00578/\
    m10095;v00543/m10095;v00637/m10095;v00050/m10072;v00015/m10072;v00050/m10072;v00015/m10072"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 38) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 33, Row005From000Claim (indexAfter (n := 38) 5 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row005From000Test (indexAfter (n := 38) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 38, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 38) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows000From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00875 v01911;v00209;v00779 v01318;v00244;v00816 v01377;v00833 v01314;v01155 v02079\
      \x3bv01237 v02174;v01252 v02158;v01197 v02074;v00197;v01050 v02528;v00232;v01011 v02515;\
      v01032 v02533;v01350 v02716;v01371 v02618;v01429 v02783;v01445 v02710;v01884 v02646;v019\
      74 v02722;v01990 v02591;v02011 v02743;v02127 v03043;v02148 v02917;v02259 v03064;v02238 v\
      02891;v02275 v03014;v00196;v00231;v00196;v00231"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00875/m10097 v01911/m10111;v00209/m10074;v00779/m10099 v01318/m10113;v00244/m10074;v008\
    16/m10099 v01377/m10114;v00833/m10099 v01314/m10114;v01155/m10102 v02079/m10115;v01237/m10101 \
    v02174/m10116;v01252/m10102 v02158/m10116;v01197/m10102 v02074/m10116;v00197/m10074;v01050/m10\
    104 v02528/m10123;v00232/m10074;v01011/m10104 v02515/m10123;v01032/m10104 v02533/m10120;v01350\
    /m10105 v02716/m10124;v01371/m10106 v02618/m10125;v01429/m10105 v02783/m10125;v01445/m10105 v0\
    2710/m10125;v01884/m10107 v02646/m10127;v01974/m10107 v02722/m10127;v01990/m10107 v02591/m1012\
    7;v02011/m10107 v02743/m10127;v02127/m10109 v03043/m10129;v02148/m10110 v02917/m10128;v02259/m\
    10109 v03064/m10129;v02238/m10109 v02891/m10129;v02275/m10109 v03014/m10128;v00196/m10074;v002\
    31/m10074;v00196/m10074;v00231/m10074"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 38) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 32, Row006From000Claim (indexAfter (n := 38) 6 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row006From000Test (indexAfter (n := 38) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 38, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 38) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v00042;v00132;v00064;v00155;v00155;v00298;v00392;v00357;v00322;v00035;v00237;v0006\
      1;v00202;v00261;v00488;v00510;v00504;v00520;v00413;v00350;v00350;v00437;v00600;v00649;v0\
      0625;v00565;v00666;v00034;v00058;v00034;v00058"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00042/m10071;v00132/m10075;v00064/m10072;v00155/m10076;v00155/m10077;v00298/m1008\
      0;v00392/m10080;v00357/m10080;v00322/m10081;v00035/m10071;v00237/m10083;v00061/m10072;v0\
      0202/m10083;v00261/m10082;v00488/m10088;v00510/m10085;v00504/m10089;v00520/m10090;v00413\
      /m10091;v00350/m10091;v00350/m10092;v00437/m10091;v00600/m10093;v00649/m10094;v00625/m10\
      095;v00565/m10093;v00666/m10096;v00034/m10071;v00058/m10072;v00034/m10071;v00058/m10072"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 38) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 31, Row007From000Claim (indexAfter (n := 38) 7 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row007From000Test (indexAfter (n := 38) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 38, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 38) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows008From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00732 v00946;v00155;v00743 v00959;v00743 v00909;v00886 v01529;v00935 v01587;v00918 v0\
    1566;v00898 v01471;v00124;v00807 v01374;v00149;v00770 v01311;v00844 v01390;v01281 v01700;v0133\
    9 v01732;v01298 v01715;v01360 v01743;v00946 v01622;v00909 v01559;v00909 v01485;v00974 v01638;v\
    01529 v01781;v01587 v01813;v01546 v01796;v01471 v01765;v01608 v01824;v00123;v00144;v00123;v001\
    44"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00732/m10131 v00946/m10166;v00155/m10076;v00743/m10132 v00959/m10168;v00743/m10133 v0\
    0909/m10167;v00886/m10137 v01529/m10170;v00935/m10137 v01587/m10170;v00918/m10137 v01566/m1017\
    0;v00898/m10139 v01471/m10170;v00124/m10130;v00807/m10143 v01374/m10177;v00149/m10076;v00770/m\
    10143 v01311/m10177;v00844/m10143 v01390/m10177;v01281/m10147 v01700/m10181;v01339/m10147 v017\
    32/m10181;v01298/m10148 v01715/m10182;v01360/m10147 v01743/m10184;v00946/m10151 v01622/m10191;\
    v00909/m10151 v01559/m10191;v00909/m10152 v01485/m10191;v00974/m10151 v01638/m10191;v01529/m10\
    162 v01781/m10195;v01587/m10162 v01813/m10195;v01546/m10163 v01796/m10196;v01471/m10162 v01765\
    /m10195;v01608/m10162 v01824/m10198;v00123/m10075;v00144/m10076;v00123/m10075;v00144/m10076"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 38) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 30, Row008From000Claim (indexAfter (n := 38) 8 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row008From000Test (indexAfter (n := 38) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 38, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 38) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v00039;v00128;v00152;v00357;v00440;v00416;v00353;v00061;v00202;v00033;v00172;v00195;v\
    00504;v00523;v00485;v00500;v00350;v00291;v00319;v00385;v00625;v00669;v00597;v00562;v00646;v000\
    58;v00029;v00058;v00029"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00039/m10072;v00128/m10078;v00152/m10079;v00357/m10080;v00440/m10081;v00416/m10081;v\
    00353/m10081;v00061/m10072;v00202/m10083;v00033/m10072;v00172/m10082;v00195/m10082;v00504/m100\
    89;v00523/m10205;v00485/m10086;v00500/m10087;v00350/m10091;v00291/m10091;v00319/m10091;v00385/\
    m10091;v00625/m10095;v00669/m10094;v00597/m10095;v00562/m10095;v00646/m10096;v00058/m10072;v00\
    029/m10072;v00058/m10072;v00029/m10072"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 38) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 29, Row009From000Claim (indexAfter (n := 38) 9 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row009From000Test (indexAfter (n := 38) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 38, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 38) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows008From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00728 v00943;v00739 v00906;v00918 v01566;v00978 v01645;v00950 v01625;v00913 v01488;\
    v00149;v00770 v01311;v00121;v00751 v01274;v00788 v01332;v01298 v01715;v01356 v01743;v01277 v01\
    696;v01335 v01728;v00909 v01559;v00878 v01522;v00894 v01464;v00927 v01580;v01546 v01796;v0160\
    4 v01824;v01525 v01777;v01467 v01761;v01583 v01809;v00144;v00115;v00144;v00115"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00728/m10134 v00943/m10168;v00739/m10135 v00906/m10169;v00918/m10137 v01566/m10170;\
    v00978/m10139 v01645/m10170;v00950/m10139 v01625/m10171;v00913/m10139 v01488/m10171;v00149/m10\
    076;v00770/m10143 v01311/m10177;v00121/m10078;v00751/m10144 v01274/m10177;v00788/m10144 v01332\
    /m10177;v01298/m10148 v01715/m10182;v01356/m10148 v01743/m10182;v01277/m10148 v01696/m10185;v0\
    1335/m10148 v01728/m10185;v00909/m10151 v01559/m10191;v00878/m10153 v01522/m10191;v00894/m1015\
    3 v01464/m10191;v00927/m10153 v01580/m10191;v01546/m10163 v01796/m10196;v01604/m10163 v01824/m\
    10196;v01525/m10163 v01777/m10199;v01467/m10163 v01761/m10199;v01583/m10163 v01809/m10199;v001\
    44/m10076;v00115/m10078;v00144/m10076;v00115/m10078"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 38) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 28, Row010From000Claim (indexAfter (n := 38) 10 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row010From000Test (indexAfter (n := 38) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 38, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 38) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v00739 v00894;v00918 v01546;v00978 v01604;v00963 v01562;v00913 v01467;v00145;v0082\
    5 v01311;v00143;v00767 v01295;v00841 v01353;v01318 v01715;v01397 v01743;v01314 v01712;v01393 v\
    01740;v00959 v01559;v00906 v01543;v00906 v01464;v00971 v01601;v01566 v01796;v01645 v01824;v015\
    62 v01793;v01488 v01761;v01641 v01821;v00144;v00139;v00144;v00139"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00739/m10136 v00894/m10168;v00918/m10138 v01546/m10171;v00978/m10140 v01604/m\
      10171;v00963/m10139 v01562/m10171;v00913/m10140 v01467/m10171;v00145/m10077;v00825/m1014\
      4 v01311/m10178;v00143/m10079;v00767/m10144 v01295/m10177;v00841/m10144 v01353/m10178;v0\
      1318/m10147 v01715/m10183;v01397/m10147 v01743/m10183;v01314/m10148 v01712/m10186;v01393\
      /m10148 v01740/m10186;v00959/m10153 v01559/m10192;v00906/m10153 v01543/m10191;v00906/m10\
      154 v01464/m10192;v00971/m10153 v01601/m10192;v01566/m10162 v01796/m10197;v01645/m10162 \
      v01824/m10197;v01562/m10163 v01793/m10200;v01488/m10163 v01761/m10200;v01641/m10163 v018\
      21/m10200;v00144/m10077;v00139/m10079;v00144/m10077;v00139/m10079"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 38) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 27, Row011From000Claim (indexAfter (n := 38) 11 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row011From000Test (indexAfter (n := 38) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 38, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 38) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock306.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows008From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01456 v02286;v01513 v02338;v01493 v02318;v01476 v02301;v00286;v01963 v02719;v0034\
    5;v01873 v02643;v01926 v02753;v02563 v03098;v02585 v03156;v02579 v03135;v02618 v03185;v02430 v\
    02929;v02443 v02947;v02443 v02824;v02487 v02984;v02799 v03344;v02875 v03402;v02833 v03381;v028\
    13 v03295;v02917 v03431;v00285;v00344;v00285;v00344"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01456/m10141 v02286/m10172;v01513/m10142 v02338/m10173;v01493/m10141 v02318/m1017\
    2;v01476/m10142 v02301/m10175;v00286/m10080;v01963/m10145 v02719/m10179;v00345/m10080;v01873/m\
    10145 v02643/m10179;v01926/m10145 v02753/m10179;v02563/m10150 v03098/m10187;v02585/m10149 v031\
    56/m10187;v02579/m10150 v03135/m10187;v02618/m10150 v03185/m10187;v02430/m10155 v02929/m10193;\
    v02443/m10156 v02947/m10194;v02443/m10157 v02824/m10193;v02487/m10155 v02984/m10193;v02799/m10\
    164 v03344/m10201;v02875/m10164 v03402/m10201;v02833/m10164 v03381/m10201;v02813/m10165 v03295\
    /m10201;v02917/m10164 v03431/m10201;v00285/m10080;v00344/m10080;v00285/m10080;v00344/m10080"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 38) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 26, Row012From000Claim (indexAfter (n := 38) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row012From000Test (indexAfter (n := 38) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 38, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 38) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v01688 v02414;v01650 v02381;v01613 v02350;v00380;v02000 v02740;v00430;v01890 v026\
    77;v01943 v02753;v02606 v03206;v02661 v03206;v02689 v03251;v02771 v03251;v02471 v03005;v02482 \
    v02981;v02482 v02908;v02507 v03078;v02896 v03452;v03048 v03452;v02993 v03497;v02912 v03328;v03\
    083 v03497;v00379;v00429;v00379;v00429"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01688/m10141 v02414/m10172;v01650/m10141 v02381/m10174;v01613/m10142 v02350\
      /m10176;v00380/m10080;v02000/m10145 v02740/m10179;v00430/m10081;v01890/m10146 v02677/m10\
      179;v01943/m10146 v02753/m10180;v02606/m10149 v03206/m10187;v02661/m10149 v03206/m10188;\
      v02689/m10150 v03251/m10189;v02771/m10149 v03251/m10190;v02471/m10155 v03005/m10193;v024\
      82/m10158 v02981/m10194;v02482/m10159 v02908/m10193;v02507/m10160 v03078/m10194;v02896/m\
      10164 v03452/m10201;v03048/m10164 v03452/m10202;v02993/m10164 v03497/m10203;v02912/m1016\
      5 v03328/m10203;v03083/m10165 v03497/m10204;v00379/m10080;v00429/m10081;v00379/m10080;v0\
      0429/m10081"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 38) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 25, Row013From000Claim (indexAfter (n := 38) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row013From000Test (indexAfter (n := 38) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 38, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 38) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows008From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01630 v02366;v01571 v02313;v00345;v01873 v02643;v00406;v01837 v02622;v01853 v02\
    698;v02579 v03135;v02673 v03185;v02634 v03223;v02710 v03239;v02443 v02947;v02425 v02926;v0245\
    4 v02845;v02466 v03002;v02833 v03381;v02972 v03431;v02938 v03469;v02849 v03312;v03014 v03485;v\
    00344;v00405;v00344;v00405"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01630/m10141 v02366/m10176;v01571/m10142 v02313/m10176;v00345/m10080;v01873/m10\
    145 v02643/m10179;v00406/m10081;v01837/m10146 v02622/m10179;v01853/m10146 v02698/m10179;v02579\
    /m10150 v03135/m10187;v02673/m10150 v03185/m10188;v02634/m10150 v03223/m10189;v02710/m10150 v0\
    3239/m10189;v02443/m10156 v02947/m10194;v02425/m10158 v02926/m10194;v02454/m10158 v02845/m1019\
    3;v02466/m10158 v03002/m10194;v02833/m10164 v03381/m10201;v02972/m10164 v03431/m10202;v02938/m\
    10164 v03469/m10203;v02849/m10165 v03312/m10203;v03014/m10164 v03485/m10203;v00344/m10080;v004\
    05/m10081;v00344/m10080;v00405/m10081"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 38) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 24, Row014From000Claim (indexAfter (n := 38) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row014From000Test (indexAfter (n := 38) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 38, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 38) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v01551 v02297;v00312;v01980 v02588;v00336;v01869 v02567;v01922 v02609;v02600 v0\
    3115;v02695 v03168;v02655 v03131;v02765 v03181;v02451 v02842;v02438 v02821;v02438 v02808;v0247\
    9 v02905;v02854 v03361;v02967 v03414;v02952 v03377;v02828 v03291;v02988 v03427;v00311;v00335;v\
    00311;v00335"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01551/m10141 v02297/m10176;v00312/m10081;v01980/m10146 v02588/m10179;v00336/m1\
    0081;v01869/m10146 v02567/m10179;v01922/m10146 v02609/m10179;v02600/m10150 v03115/m10189;v0269\
    5/m10149 v03168/m10189;v02655/m10150 v03131/m10189;v02765/m10150 v03181/m10189;v02451/m10160 v\
    02842/m10194;v02438/m10160 v02821/m10194;v02438/m10161 v02808/m10194;v02479/m10160 v02905/m101\
    94;v02854/m10164 v03361/m10203;v02967/m10165 v03414/m10203;v02952/m10165 v03377/m10203;v02828/\
    m10165 v03291/m10203;v02988/m10165 v03427/m10203;v00311/m10081;v00335/m10081;v00311/m10081;v00\
    335/m10081"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 38) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 23, Row015From000Claim (indexAfter (n := 38) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row015From000Test (indexAfter (n := 38) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 38, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 38) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows016From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00023;v00227;v00055;v00192;v00258;v00478;v00511;v00494;v00518;v00404;v00340;v\
    00334;v00428;v00583;v00642;v00615;v00548;v00663;v00022;v00053;v00022;v00053"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00023/m10071;v00227/m10083;v00055/m10071;v00192/m10083;v00258/m10083;v00478/m\
    10088;v00511/m10084;v00494/m10089;v00518/m10090;v00404/m10092;v00340/m10091;v00334/m10092;v004\
    28/m10092;v00583/m10093;v00642/m10093;v00615/m10095;v00548/m10093;v00663/m10096;v00022/m10071;\
    v00053/m10072;v00022/m10071;v00053/m10072"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 38) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 22, Row016From000Claim (indexAfter (n := 38) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row016From000Test (indexAfter (n := 38) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 38, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 38) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v00866 v01903;v00192;v00792 v01850;v00848 v01919;v01423 v02777;v01440 v02701;\
    v01344 v02705;v01365 v02612;v01240 v02151;v01143 v02067;v01185 v02067;v01222 v02167;v02244 v03\
    057;v02265 v03005;v02112 v03036;v02223 v02884;v02133 v02908;v00217;v00182;v00217;v00182"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00866/m10206 v01903/m10227;v00192/m10083;v00792/m10206 v01850/m10227;v0\
      0848/m10207 v01919/m10228;v01423/m10208 v02777/m10230;v01440/m10208 v02701/m10230;v01344\
      /m10208 v02705/m10229;v01365/m10209 v02612/m10230;v01240/m10218 v02151/m10235;v01143/m10\
      218 v02067/m10235;v01185/m10218 v02067/m10236;v01222/m10217 v02167/m10235;v02244/m10221 \
      v03057/m10241;v02265/m10221 v03005/m10240;v02112/m10221 v03036/m10241;v02223/m10221 v028\
      84/m10241;v02133/m10222 v02908/m10240;v00217/m10083;v00182/m10083;v00217/m10083;v00182/m\
      10083"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 38) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 21, Row017From000Claim (indexAfter (n := 38) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row017From000Test (indexAfter (n := 38) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 38, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 38) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows016From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00023;v00169;v00205;v00494;v00518;v00476;v00508;v00340;v00281;v00310;v\
      00375;v00615;v00663;v00581;v00546;v00640;v00053;v00019;v00053;v00019"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00023/m10072;v00169/m10083;v00205/m10082;v00494/m10089;v00518/m10089;v00476\
    /m10089;v00508/m10086;v00340/m10091;v00281/m10091;v00310/m10092;v00375/m10091;v00615/m10095;v0\
    0663/m10095;v00581/m10095;v00546/m10095;v00640/m10095;v00053/m10072;v00019/m10072;v00053/m1007\
    2;v00019/m10072"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 38) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 20, Row018From000Claim (indexAfter (n := 38) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row018From000Test (indexAfter (n := 38) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 38, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 38) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v00755 v01834;v00774 v01866;v01344 v02705;v01365 v02667;v01286 v02629;v0130\
    3 v02574;v01143 v02067;v01109 v02030;v01122 v02051;v01125 v02088;v02112 v03036;v02133 v02963;v\
    02033 v03023;v02091 v02863;v02054 v02866;v00182;v00163;v00182;v00163"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00755/m10206 v01834/m10227;v00774/m10207 v01866/m10228;v01344/m10208 v0270\
    5/m10229;v01365/m10208 v02667/m10230;v01286/m10208 v02629/m10229;v01303/m10208 v02574/m10229;v\
    01143/m10218 v02067/m10235;v01109/m10218 v02030/m10235;v01122/m10218 v02051/m10235;v01125/m102\
    17 v02088/m10235;v02112/m10221 v03036/m10241;v02133/m10221 v02963/m10240;v02033/m10221 v03023/\
    m10241;v02091/m10221 v02863/m10241;v02054/m10221 v02866/m10240;v00182/m10083;v00163/m10083;v00\
    182/m10083;v00163/m10083"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 38) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 19, Row019From000Claim (indexAfter (n := 38) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row019From000Test (indexAfter (n := 38) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 38, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 38) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows016From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00829 v01977;v01402 v02760;v01402 v02680;v01323 v02650;v01323 v02595;v012\
    61 v02183;v01146 v02109;v01219 v02130;v01188 v02220;v02186 v03078;v02186 v02984;v02070 v03039;\
    v02170 v02905;v02070 v02887;v00252;v00187;v00252;v00187"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00829/m10206 v01977/m10227;v01402/m10208 v02760/m10229;v01402/m10209 v026\
    80/m10230;v01323/m10208 v02650/m10229;v01323/m10209 v02595/m10229;v01261/m10218 v02183/m10235;\
    v01146/m10217 v02109/m10235;v01219/m10218 v02130/m10236;v01188/m10217 v02220/m10235;v02186/m10\
    221 v03078/m10241;v02186/m10222 v02984/m10240;v02070/m10221 v03039/m10240;v02170/m10221 v02905\
    /m10241;v02070/m10222 v02887/m10240;v00252/m10083;v00187/m10082;v00252/m10083;v00187/m10082"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 38) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 18, Row020From000Claim (indexAfter (n := 38) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row020From000Test (indexAfter (n := 38) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 38, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 38) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v01709 v03233;v01725 v03146;v01736 v03244;v01749 v03190;v02625 v0322\
      0;v02570 v03128;v02646 v03128;v02680 v03248;v03109 v03608;v03125 v03575;v03161 v03618;v0\
      3217 v03566;v03174 v03591;v00477;v00491;v00477;v00491"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01709/m10210 v03233/m10231;v01725/m10211 v03146/m10232;v01736/m1021\
      3 v03244/m10233;v01749/m10215 v03190/m10234;v02625/m10220 v03220/m10237;v02570/m10220 v0\
      3128/m10237;v02646/m10220 v03128/m10238;v02680/m10220 v03248/m10237;v03109/m10223 v03608\
      /m10246;v03125/m10223 v03575/m10242;v03161/m10225 v03618/m10247;v03217/m10223 v03566/m10\
      246;v03174/m10226 v03591/m10244;v00477/m10088;v00491/m10089;v00477/m10088;v00491/m10089"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 38) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 17, Row021From000Claim (indexAfter (n := 38) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row021From000Test (indexAfter (n := 38) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 38, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 38) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows016From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01725 v03125;v01749 v03196;v01749 v03174;v02701 v03236;v02612 v03178;v0\
    2756 v03178;v02760 v03248;v03146 v03626;v03146 v03575;v03190 v03634;v03261 v03587;v03190 v0359\
    1;v00509;v00515;v00509;v00515"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01725/m10212 v03125/m10231;v01749/m10213 v03196/m10231;v01749/m10216 v0\
    3174/m10234;v02701/m10220 v03236/m10237;v02612/m10220 v03178/m10237;v02756/m10220 v03178/m1023\
    8;v02760/m10219 v03248/m10239;v03146/m10223 v03626/m10242;v03146/m10224 v03575/m10243;v03190/m\
    10225 v03634/m10247;v03261/m10223 v03587/m10246;v03190/m10226 v03591/m10245;v00509/m10084;v005\
    15/m10089;v00509/m10084;v00515/m10089"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 38) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 16, Row022From000Claim (indexAfter (n := 38) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row022From000Test (indexAfter (n := 38) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 38, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 38) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v01704 v03228;v01720 v03140;v02570 v03128;v02557 v03091;v02591 v03112;v\
    02595 v03199;v03161 v03618;v03174 v03596;v03103 v03605;v03211 v03563;v03120 v03570;v00491;v004\
    72;v00491;v00472"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01704/m10213 v03228/m10233;v01720/m10214 v03140/m10234;v02570/m10220 v\
    03128/m10237;v02557/m10220 v03091/m10237;v02591/m10220 v03112/m10237;v02595/m10219 v03199/m102\
    37;v03161/m10225 v03618/m10247;v03174/m10225 v03596/m10242;v03103/m10225 v03605/m10247;v03211/\
    m10225 v03563/m10247;v03120/m10225 v03570/m10244;v00491/m10089;v00472/m10089;v00491/m10089;v00\
    472/m10089"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 38) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 15, Row023From000Claim (indexAfter (n := 38) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row023From000Test (indexAfter (n := 38) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 38, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 38) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock306.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows024From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01720 v03120;v02667 v03178;v02574 v03149;v02684 v03165;v02650 v03199;\
    v03196 v03634;v03196 v03596;v03140 v03622;v03256 v03584;v03140 v03570;v00515;v00499;v00515;v00\
    499"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01720/m10216 v03120/m10233;v02667/m10220 v03178/m10239;v02574/m10219 \
    v03149/m10237;v02684/m10219 v03165/m10238;v02650/m10219 v03199/m10239;v03196/m10223 v03634/m10\
    258;v03196/m10224 v03596/m10243;v03140/m10225 v03622/m10244;v03256/m10225 v03584/m10247;v03140\
    /m10226 v03570/m10245;v00515/m10090;v00499/m10086;v00515/m10090;v00499/m10086"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 38) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 14, Row024From000Claim (indexAfter (n := 38) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row024From000Test (indexAfter (n := 38) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 38, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 38) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01622 v02363;v01485 v02310;v01559 v02310;v01638 v02374;v02929 v\
      03466;v03005 v03482;v02824 v03374;v02842 v03309;v02963 v03424;v00400;v00330;v00400;v0033\
      0"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01622/m10248 v02363/m10259;v01485/m10248 v02310/m10259;v01559/m1024\
    9 v02310/m10262;v01638/m10249 v02374/m10260;v02929/m10250 v03466/m10264;v03005/m10250 v03482/m\
    10264;v02824/m10250 v03374/m10264;v02842/m10251 v03309/m10264;v02963/m10250 v03424/m10266;v004\
    00/m10091;v00330/m10091;v00400/m10091;v00330/m10091"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 38) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 13, Row025From000Claim (indexAfter (n := 38) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row025From000Test (indexAfter (n := 38) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 38, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 38) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows024From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01448 v02278;v01464 v02294;v01501 v02326;v02824 v03374;v02908 v0342\
    4;v02790 v03337;v02808 v03288;v02866 v03395;v00330;v00271;v00330;v00271"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01448/m10248 v02278/m10259;v01464/m10249 v02294/m10260;v01501/m1024\
    9 v02326/m10260;v02824/m10250 v03374/m10264;v02908/m10250 v03424/m10264;v02790/m10250 v03337/m\
    10264;v02808/m10251 v03288/m10264;v02866/m10250 v03395/m10264;v00330/m10091;v00271/m10091;v003\
    30/m10091;v00271/m10091"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 38) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 12, Row026From000Claim (indexAfter (n := 38) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row026From000Test (indexAfter (n := 38) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 38, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 38) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01543 v02294;v01601 v02347;v02947 v03374;v02981 v03424;v02845 v033\
    58;v02821 v03288;v02960 v03411;v00330;v00306;v00330;v00306"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01543/m10248 v02294/m10263;v01601/m10248 v02347/m10261;v02947/m102\
    51 v03374/m10265;v02981/m10251 v03424/m10265;v02845/m10250 v03358/m10264;v02821/m10251 v03288/\
    m10265;v02960/m10251 v03411/m10265;v00330/m10092;v00306/m10091;v00330/m10092;v00306/m10091"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 38) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 11, Row027From000Claim (indexAfter (n := 38) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row027From000Test (indexAfter (n := 38) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 38, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 38) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows024From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01680 v02406;v02984 v03494;v03078 v03494;v02887 v03445;v02905 v03\
    325;v03039 v03445;v00424;v00365;v00424;v00365"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01680/m10248 v02406/m10259;v02984/m10250 v03494/m10264;v03078/m10\
    251 v03494/m10266;v02887/m10250 v03445/m10264;v02905/m10251 v03325/m10264;v03039/m10250 v03445\
    /m10266;v00424/m10091;v00365/m10091;v00424/m10091;v00365/m10091"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 38) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 10, Row028From000Claim (indexAfter (n := 38) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row028From000Test (indexAfter (n := 38) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 38, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 38) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03530 v03707;v03575 v03735;v03542 v03720;v03553 v03670;v03596 v0\
    3748;v00582;v00612;v00582;v00612"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03530/m10252 v03707/m10267;v03575/m10253 v03735/m10268;v03542/m1\
    0254 v03720/m10270;v03553/m10256 v03670/m10268;v03596/m10253 v03748/m10272;v00582/m10093;v0061\
    2/m10095;v00582/m10093;v00612/m10095"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 38) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 9, Row029From000Claim (indexAfter (n := 38) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row029From000Test (indexAfter (n := 38) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 38, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 38) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows024From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03626 v03735;v03591 v03748;v03587 v03691;v03634 v03748;v00641;v\
    00660;v00641;v00660"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03626/m10252 v03735/m10269;v03591/m10254 v03748/m10270;v03587/m\
    10256 v03691/m10268;v03634/m10257 v03748/m10273;v00641/m10093;v00660/m10095;v00641/m10093;v006\
    60/m10095"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 38) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 8, Row030From000Claim (indexAfter (n := 38) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row030From000Test (indexAfter (n := 38) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 38, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 38) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03526 v03704;v03550 v03667;v03570 v03732;v00612;v00577;v00612;\
    v00577"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03526/m10254 v03704/m10270;v03550/m10257 v03667/m10271;v03570/\
    m10255 v03732/m10271;v00612/m10095;v00577/m10095;v00612/m10095;v00577/m10095"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 38) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 7, Row031From000Claim (indexAfter (n := 38) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row031From000Test (indexAfter (n := 38) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 38, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 38) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows032From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03538 v03655;v03584 v03688;v00547;v00542;v00547;v00542"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03538/m10257 v03655/m10270;v03584/m10274 v03688/m10270;v00547\
    /m10093;v00542/m10095;v00547/m10093;v00542/m10095"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 38) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 6, Row032From000Claim (indexAfter (n := 38) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row032From000Test (indexAfter (n := 38) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 38, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 38) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03622 v03732;v00660;v00636;v00660;v00636"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03622/m10254 v03732/m10273;v00660/m10096;v00636/m10095;v0066\
    0/m10096;v00636/m10095"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 38) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 5, Row033From000Claim (indexAfter (n := 38) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row033From000Test (indexAfter (n := 38) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 38, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 38) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block306.Rows032From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00021;v00049;v00021;v00049"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00021/m10071;v00049/m10072;v00021/m10071;v00049/m10072"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 38) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 4, Row034From000Claim (indexAfter (n := 38) 34 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row034From000Test (indexAfter (n := 38) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 38, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 38) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00014;v00049;v00014"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00014/m10072;v00049/m10072;v00014/m10072"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 38) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 3, Row035From000Claim (indexAfter (n := 38) 35 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row035From000Test (indexAfter (n := 38) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 38, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 38) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block306 -/
section
/- EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Batch036From000 -/
section
noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block306.Rows032From000

open EN.Certificate.ReplayGluingRows.Block306



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00021;v00049"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00021/m10071;v00049/m10072"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 38) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 2, Row036From000Claim (indexAfter (n := 38) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row036From000Test (indexAfter (n := 38) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 38, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 38) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00014"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00014/m10072"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 38) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 38) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 38) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 1, Row037From000Claim (indexAfter (n := 38) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row037From000Test (indexAfter (n := 38) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 38, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 38) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block306.Rows032From000
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block306 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block306



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block306.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block306.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row037From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block306.Rows032From000.Row037From000OK j hupper


theorem flagPresent (i : Fin block.flags.size) : (decodeFlag root block.flags[i.val]).isSome := by
  obtain ⟨F, G, hF, hG, h⟩ := cellsOK i i le_rfl
  simp [hF]

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  (decodeFlag root block.flags[i.val]).get (flagPresent i)

theorem decode_eq (i : Fin block.flags.size) : decodeFlag root block.flags[i.val] = some (flags
    i) :=
  (Option.some_get (flagPresent i)).symm

theorem keys_eq (i j : Fin block.flags.size) (hupper : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  obtain ⟨F, G, hf, hg, hkeys⟩ := cellsOK i j hupper
  rw [decode_eq i, Option.some.injEq] at hf
  rw [decode_eq j, Option.some.injEq] at hg
  rw [hf, hg]
  exact hkeys



theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block306.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block306.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block306.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block306.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block306
end
end
end
