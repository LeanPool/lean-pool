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
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block105.Flags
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
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block095Matrix

/-! Check gluing witnesses and assemble the verified table for block 105. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock105.B0000 -/
section
/- ENReplay.Batches.GluingBlock105.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows000From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00017;v00048;v00021;v00167;v00200;v00049;v00190;v00031;v00119;v00057;v00141;v00141;v0027\
      9;v00373;v00338;v00308;v00018;v00216;v00052;v00181;v00251;v00474;v00502;v00490;v00514;v0\
      0399;v00329;v00329;v00423;v00579;v00638;v00611;v00544;v00659;v00017;v00048"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00017/m10071;v00048/m10072;v00021/m10071;v00167/m10074;v00200/m10073;v00049/m10072;v00190/m10\
    074;v00031/m10071;v00119/m10075;v00057/m10072;v00141/m10076;v00141/m10077;v00279/m10080;v00373\
    /m10080;v00338/m10080;v00308/m10081;v00018/m10071;v00216/m10083;v00052/m10071;v00181/m10083;v0\
    0251/m10083;v00474/m10088;v00502/m10084;v00490/m10089;v00514/m10090;v00399/m10091;v00329/m1009\
    1;v00329/m10092;v00423/m10091;v00579/m10093;v00638/m10093;v00611/m10095;v00544/m10093;v00659/m\
    10096;v00017/m10071;v00048/m10072"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 36) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 36, Row000From000Claim j := by
  exact RowCheck000325.sound (fun j : Fin 36 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 36, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 36) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00013;v00049;v00190;v00256;v00014;v00225;v00057;v00141;v00028;v00114;v00138;v00338;v00426;v0\
    0402;v00332;v00052;v00181;v00018;v00162;v00184;v00490;v00514;v00471;v00495;v00329;v00270;v0030\
    5;v00364;v00611;v00659;v00576;v00541;v00635;v00048;v00013"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00013/m10072;v00049/m10072;v00190/m10074;v00256/m10074;v00014/m10072;v00225/m10074;v00057/m1\
    0072;v00141/m10076;v00028/m10072;v00114/m10078;v00138/m10079;v00338/m10080;v00426/m10081;v0040\
    2/m10081;v00332/m10081;v00052/m10071;v00181/m10083;v00018/m10072;v00162/m10083;v00184/m10082;v\
    00490/m10089;v00514/m10089;v00471/m10089;v00495/m10086;v00329/m10091;v00270/m10091;v00305/m100\
    91;v00364/m10091;v00611/m10095;v00659/m10095;v00576/m10095;v00541/m10095;v00635/m10095;v00048/\
    m10072;v00013/m10072"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 36) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 35, Row001From000Claim (indexAfter (n := 36) 1 j) := by
  exact RowCheck000325.sound (fun j : Fin 35 => Row001From000Test (indexAfter (n := 36) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 36, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 36) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows000From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00024;v00173;v00210;v00050;v00196;v00034;v00123;v00058;v00144;v00144;v00285;v00379;v00344;v\
    00311;v00022;v00217;v00053;v00182;v00252;v00477;v00509;v00491;v00515;v00400;v00330;v00330;v004\
    24;v00582;v00641;v00612;v00547;v00660;v00021;v00049"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00024/m10071;v00173/m10074;v00210/m10073;v00050/m10072;v00196/m10074;v00034/m10071;v00123/m\
    10075;v00058/m10072;v00144/m10076;v00144/m10077;v00285/m10080;v00379/m10080;v00344/m10080;v003\
    11/m10081;v00022/m10071;v00217/m10083;v00053/m10072;v00182/m10083;v00252/m10083;v00477/m10088;\
    v00509/m10084;v00491/m10089;v00515/m10090;v00400/m10091;v00330/m10091;v00330/m10092;v00424/m10\
    091;v00582/m10093;v00641/m10093;v00612/m10095;v00547/m10093;v00660/m10096;v00021/m10071;v00049\
    /m10072"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 36) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 34, Row002From000Claim (indexAfter (n := 36) 2 j) := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row002From000Test (indexAfter (n := 36) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 36, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 36) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00760 v01839;v00780 v01874;v00196;v00797 v01855;v00177;v00756 v01278;v00206;v00775 v01315;\
    v00775 v01296;v01114 v02038;v01135 v02096;v01151 v02075;v01130 v02055;v00168;v01012 v02516;v00\
    191;v01046 v02527;v01067 v02546;v01287 v02635;v01304 v02580;v01345 v02711;v01366 v02669;v0184\
    3 v02623;v01879 v02644;v01879 v02568;v01896 v02678;v02043 v03025;v02060 v02871;v02122 v03040;v\
    02101 v02867;v02143 v02968;v00167;v00190"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00760/m10097 v01839/m10111;v00780/m10098 v01874/m10112;v00196/m10074;v00797/m10097 v01855/\
    m10111;v00177/m10074;v00756/m10099 v01278/m10113;v00206/m10074;v00775/m10099 v01315/m10113;v00\
    775/m10100 v01296/m10114;v01114/m10102 v02038/m10115;v01135/m10101 v02096/m10115;v01151/m1010\
    2 v02075/m10115;v01130/m10102 v02055/m10116;v00168/m10074;v01012/m10103 v02516/m10121;v00191/m\
    10074;v01046/m10104 v02527/m10123;v01067/m10103 v02546/m10118;v01287/m10105 v02635/m10124;v013\
    04/m10105 v02580/m10124;v01345/m10105 v02711/m10124;v01366/m10105 v02669/m10125;v01843/m10107 \
    v02623/m10127;v01879/m10107 v02644/m10127;v01879/m10108 v02568/m10127;v01896/m10107 v02678/m10\
    127;v02043/m10109 v03025/m10129;v02060/m10109 v02871/m10128;v02122/m10109 v03040/m10129;v02101\
    /m10109 v02867/m10129;v02143/m10109 v02968/m10128;v00167/m10074;v00190/m10074"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 36) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 33, Row003From000Claim (indexAfter (n := 36) 3 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row003From000Test (indexAfter (n := 36) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 36, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 36) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows000From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00834 v01982;v00262;v00854 v01927;v00206;v00793 v01336;v00266;v00849 v01394;v00849 v\
      01354;v01156 v02117;v01198 v02228;v01266 v02191;v01227 v02134;v00203;v01033 v02535;v0025\
      7;v01062 v02542;v01101 v02546;v01324 v02656;v01324 v02601;v01403 v02766;v01403 v02685;v0\
      1859 v02699;v01932 v02754;v01932 v02610;v01949 v02757;v02080 v03044;v02080 v02892;v0219\
      6 v03080;v02176 v02909;v02196 v02989;v00200;v00256"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00834/m10097 v01982/m10111;v00262/m10074;v00854/m10097 v01927/m10111;v00206/m10073;v00793\
    /m10099 v01336/m10113;v00266/m10074;v00849/m10099 v01394/m10113;v00849/m10100 v01354/m10114;v0\
    1156/m10101 v02117/m10115;v01198/m10101 v02228/m10115;v01266/m10102 v02191/m10115;v01227/m1010\
    2 v02134/m10116;v00203/m10073;v01033/m10103 v02535/m10117;v00257/m10074;v01062/m10104 v02542/m\
    10122;v01101/m10104 v02546/m10119;v01324/m10105 v02656/m10124;v01324/m10106 v02601/m10124;v014\
    03/m10105 v02766/m10124;v01403/m10106 v02685/m10125;v01859/m10107 v02699/m10127;v01932/m10107 \
    v02754/m10127;v01932/m10108 v02610/m10127;v01949/m10107 v02757/m10126;v02080/m10109 v03044/m10\
    128;v02080/m10110 v02892/m10128;v02196/m10109 v03080/m10129;v02176/m10109 v02909/m10129;v02196\
    /m10110 v02989/m10128;v00200/m10073;v00256/m10074"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 36) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 32, Row004From000Claim (indexAfter (n := 36) 4 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row004From000Test (indexAfter (n := 36) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 36, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 36) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v00015;v00231;v00058;v00144;v00029;v00115;v00139;v00344;v00429;v00405;v00335;v00053;v0018\
    2;v00019;v00163;v00187;v00491;v00515;v00472;v00499;v00330;v00271;v00306;v00365;v00612;v00660;v\
    00577;v00542;v00636;v00049;v00014"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00015/m10072;v00231/m10074;v00058/m10072;v00144/m10076;v00029/m10072;v00115/m10078;v0013\
    9/m10079;v00344/m10080;v00429/m10081;v00405/m10081;v00335/m10081;v00053/m10072;v00182/m10083;v\
    00019/m10072;v00163/m10083;v00187/m10082;v00491/m10089;v00515/m10089;v00472/m10089;v00499/m100\
    86;v00330/m10091;v00271/m10091;v00306/m10091;v00365/m10091;v00612/m10095;v00660/m10095;v00577/\
    m10095;v00542/m10095;v00636/m10095;v00049/m10072;v00014/m10072"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 36) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 31, Row005From000Claim (indexAfter (n := 36) 5 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row005From000Test (indexAfter (n := 36) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 36, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 36) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows000From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00871 v01908;v00206;v00775 v01315;v00241;v00812 v01375;v00830 v01312;v01151 v02075\
      \x3bv01232 v02171;v01248 v02155;v01193 v02071;v00191;v01046 v02527;v00226;v01007 v02514;\
      v01028 v02530;v01345 v02711;v01366 v02614;v01424 v02779;v01441 v02706;v01879 v02644;v019\
      69 v02720;v01986 v02589;v02006 v02741;v02122 v03040;v02143 v02913;v02254 v03061;v02233 v\
      02888;v02271 v03010;v00190;v00225"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00871/m10097 v01908/m10111;v00206/m10074;v00775/m10099 v01315/m10113;v00241/m10074;v008\
    12/m10099 v01375/m10114;v00830/m10099 v01312/m10114;v01151/m10102 v02075/m10115;v01232/m10101 \
    v02171/m10116;v01248/m10102 v02155/m10116;v01193/m10102 v02071/m10116;v00191/m10074;v01046/m10\
    104 v02527/m10123;v00226/m10074;v01007/m10104 v02514/m10123;v01028/m10104 v02530/m10120;v01345\
    /m10105 v02711/m10124;v01366/m10106 v02614/m10125;v01424/m10105 v02779/m10125;v01441/m10105 v0\
    2706/m10125;v01879/m10107 v02644/m10127;v01969/m10107 v02720/m10127;v01986/m10107 v02589/m1012\
    7;v02006/m10107 v02741/m10127;v02122/m10109 v03040/m10129;v02143/m10110 v02913/m10128;v02254/m\
    10109 v03061/m10129;v02233/m10109 v02888/m10129;v02271/m10109 v03010/m10128;v00190/m10074;v002\
    25/m10074"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 36) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 30, Row006From000Claim (indexAfter (n := 36) 6 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row006From000Test (indexAfter (n := 36) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 36, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 36) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v00040;v00130;v00063;v00153;v00153;v00295;v00389;v00354;v00320;v00032;v00236;v0006\
      0;v00201;v00259;v00486;v00503;v00503;v00519;v00412;v00349;v00349;v00436;v00598;v00647;v0\
      0624;v00563;v00665;v00031;v00057"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00040/m10071;v00130/m10075;v00063/m10072;v00153/m10076;v00153/m10077;v00295/m1008\
      0;v00389/m10080;v00354/m10080;v00320/m10081;v00032/m10071;v00236/m10083;v00060/m10071;v0\
      0201/m10083;v00259/m10082;v00486/m10084;v00503/m10085;v00503/m10089;v00519/m10087;v00412\
      /m10091;v00349/m10091;v00349/m10092;v00436/m10091;v00598/m10093;v00647/m10094;v00624/m10\
      095;v00563/m10093;v00665/m10096;v00031/m10071;v00057/m10072"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 36) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 29, Row007From000Claim (indexAfter (n := 36) 7 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row007From000Test (indexAfter (n := 36) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 36, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 36) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows008From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00730 v00944;v00153;v00741 v00958;v00741 v00907;v00883 v01526;v00932 v01584;v00914 v0\
    1563;v00896 v01468;v00120;v00805 v01373;v00147;v00768 v01310;v00842 v01389;v01278 v01698;v0133\
    6 v01730;v01296 v01713;v01357 v01741;v00944 v01621;v00907 v01558;v00907 v01484;v00972 v01637;v\
    01526 v01779;v01584 v01811;v01544 v01794;v01468 v01763;v01605 v01822;v00119;v00141"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00730/m10131 v00944/m10166;v00153/m10076;v00741/m10132 v00958/m10168;v00741/m10133 v0\
    0907/m10167;v00883/m10137 v01526/m10170;v00932/m10137 v01584/m10170;v00914/m10137 v01563/m1017\
    0;v00896/m10139 v01468/m10170;v00120/m10130;v00805/m10143 v01373/m10177;v00147/m10075;v00768/m\
    10143 v01310/m10177;v00842/m10143 v01389/m10177;v01278/m10147 v01698/m10181;v01336/m10147 v017\
    30/m10181;v01296/m10148 v01713/m10182;v01357/m10147 v01741/m10184;v00944/m10151 v01621/m10191;\
    v00907/m10151 v01558/m10191;v00907/m10152 v01484/m10191;v00972/m10151 v01637/m10191;v01526/m10\
    162 v01779/m10195;v01584/m10162 v01811/m10195;v01544/m10163 v01794/m10196;v01468/m10162 v01763\
    /m10195;v01605/m10162 v01822/m10198;v00119/m10075;v00141/m10076"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 36) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 28, Row008From000Claim (indexAfter (n := 36) 8 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row008From000Test (indexAfter (n := 36) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 36, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 36) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v00038;v00127;v00151;v00354;v00438;v00414;v00351;v00060;v00201;v00032;v00170;v00193;v\
    00503;v00521;v00482;v00496;v00349;v00290;v00318;v00384;v00624;v00667;v00596;v00561;v00645;v000\
    57;v00028"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00038/m10072;v00127/m10078;v00151/m10079;v00354/m10080;v00438/m10081;v00414/m10081;v\
    00351/m10081;v00060/m10071;v00201/m10083;v00032/m10072;v00170/m10082;v00193/m10082;v00503/m100\
    89;v00521/m10086;v00482/m10086;v00496/m10087;v00349/m10091;v00290/m10091;v00318/m10091;v00384/\
    m10091;v00624/m10095;v00667/m10094;v00596/m10095;v00561/m10095;v00645/m10096;v00057/m10072;v00\
    028/m10072"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 36) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 27, Row009From000Claim (indexAfter (n := 36) 9 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row009From000Test (indexAfter (n := 36) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 36, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 36) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows008From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00727 v00942;v00738 v00905;v00914 v01563;v00975 v01642;v00947 v01623;v00910 v01486;\
    v00147;v00768 v01310;v00120;v00750 v01273;v00787 v01331;v01296 v01713;v01354 v01741;v01275 v01\
    695;v01333 v01727;v00907 v01558;v00877 v01521;v00893 v01463;v00926 v01579;v01544 v01794;v0160\
    2 v01822;v01523 v01776;v01465 v01760;v01581 v01808;v00141;v00114"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00727/m10134 v00942/m10168;v00738/m10135 v00905/m10169;v00914/m10137 v01563/m10170;\
    v00975/m10139 v01642/m10170;v00947/m10139 v01623/m10171;v00910/m10139 v01486/m10171;v00147/m10\
    075;v00768/m10143 v01310/m10177;v00120/m10078;v00750/m10144 v01273/m10177;v00787/m10144 v01331\
    /m10177;v01296/m10148 v01713/m10182;v01354/m10148 v01741/m10182;v01275/m10148 v01695/m10185;v0\
    1333/m10148 v01727/m10185;v00907/m10151 v01558/m10191;v00877/m10153 v01521/m10191;v00893/m1015\
    3 v01463/m10191;v00926/m10153 v01579/m10191;v01544/m10163 v01794/m10196;v01602/m10163 v01822/m\
    10196;v01523/m10163 v01776/m10199;v01465/m10163 v01760/m10199;v01581/m10163 v01808/m10199;v001\
    41/m10076;v00114/m10078"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 36) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 26, Row010From000Claim (indexAfter (n := 36) 10 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row010From000Test (indexAfter (n := 36) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 36, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 36) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v00738 v00893;v00914 v01544;v00975 v01602;v00961 v01560;v00910 v01465;v00142;v0082\
    4 v01310;v00142;v00766 v01294;v00840 v01352;v01315 v01713;v01394 v01741;v01312 v01711;v01391 v\
    01739;v00958 v01558;v00905 v01542;v00905 v01463;v00970 v01600;v01563 v01794;v01642 v01822;v015\
    60 v01792;v01486 v01760;v01639 v01820;v00141;v00138"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00738/m10136 v00893/m10168;v00914/m10138 v01544/m10171;v00975/m10140 v01602/m\
      10171;v00961/m10139 v01560/m10171;v00910/m10140 v01465/m10171;v00142/m10077;v00824/m1014\
      4 v01310/m10178;v00142/m10079;v00766/m10144 v01294/m10177;v00840/m10144 v01352/m10178;v0\
      1315/m10147 v01713/m10183;v01394/m10147 v01741/m10183;v01312/m10148 v01711/m10186;v01391\
      /m10148 v01739/m10186;v00958/m10153 v01558/m10192;v00905/m10153 v01542/m10191;v00905/m10\
      154 v01463/m10192;v00970/m10153 v01600/m10192;v01563/m10162 v01794/m10197;v01642/m10162 \
      v01822/m10197;v01560/m10163 v01792/m10200;v01486/m10163 v01760/m10200;v01639/m10163 v018\
      20/m10200;v00141/m10077;v00138/m10079"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 36) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 25, Row011From000Claim (indexAfter (n := 36) 11 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row011From000Test (indexAfter (n := 36) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 36, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 36) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock105.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows008From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01453 v02283;v01509 v02334;v01490 v02315;v01472 v02298;v00280;v01960 v02718;v0033\
    9;v01870 v02642;v01923 v02752;v02559 v03095;v02580 v03153;v02575 v03132;v02614 v03182;v02427 v\
    02927;v02440 v02946;v02440 v02822;v02484 v02982;v02795 v03341;v02871 v03399;v02829 v03378;v028\
    10 v03292;v02913 v03428;v00279;v00338"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01453/m10141 v02283/m10172;v01509/m10142 v02334/m10173;v01490/m10141 v02315/m1017\
    2;v01472/m10142 v02298/m10175;v00280/m10080;v01960/m10145 v02718/m10179;v00339/m10080;v01870/m\
    10145 v02642/m10179;v01923/m10145 v02752/m10179;v02559/m10150 v03095/m10187;v02580/m10149 v031\
    53/m10187;v02575/m10150 v03132/m10187;v02614/m10150 v03182/m10187;v02427/m10155 v02927/m10193;\
    v02440/m10156 v02946/m10194;v02440/m10157 v02822/m10193;v02484/m10155 v02982/m10193;v02795/m10\
    164 v03341/m10201;v02871/m10164 v03399/m10201;v02829/m10164 v03378/m10201;v02810/m10165 v03292\
    /m10201;v02913/m10164 v03428/m10201;v00279/m10080;v00338/m10080"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 36) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 24, Row012From000Claim (indexAfter (n := 36) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row012From000Test (indexAfter (n := 36) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 36, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 36) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v01685 v02411;v01646 v02378;v01609 v02348;v00374;v01997 v02739;v00427;v01888 v026\
    76;v01941 v02752;v02601 v03203;v02656 v03203;v02685 v03249;v02766 v03249;v02468 v03003;v02480 \
    v02980;v02480 v02906;v02506 v03077;v02892 v03449;v03044 v03449;v02989 v03495;v02909 v03326;v03\
    080 v03495;v00373;v00426"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01685/m10141 v02411/m10172;v01646/m10141 v02378/m10174;v01609/m10142 v02348\
      /m10176;v00374/m10080;v01997/m10145 v02739/m10179;v00427/m10081;v01888/m10146 v02676/m10\
      179;v01941/m10146 v02752/m10180;v02601/m10149 v03203/m10187;v02656/m10149 v03203/m10188;\
      v02685/m10150 v03249/m10189;v02766/m10149 v03249/m10190;v02468/m10155 v03003/m10193;v024\
      80/m10158 v02980/m10194;v02480/m10159 v02906/m10193;v02506/m10160 v03077/m10194;v02892/m\
      10164 v03449/m10201;v03044/m10164 v03449/m10202;v02989/m10164 v03495/m10203;v02909/m1016\
      5 v03326/m10203;v03080/m10165 v03495/m10204;v00373/m10080;v00426/m10081"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 36) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 23, Row013From000Claim (indexAfter (n := 36) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row013From000Test (indexAfter (n := 36) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 36, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 36) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows008From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01627 v02364;v01567 v02311;v00339;v01870 v02642;v00403;v01835 v02621;v01851 v02\
    697;v02575 v03132;v02669 v03182;v02630 v03221;v02706 v03237;v02440 v02946;v02423 v02925;v0245\
    2 v02843;v02464 v03001;v02829 v03378;v02968 v03428;v02934 v03467;v02846 v03310;v03010 v03483;v\
    00338;v00402"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01627/m10141 v02364/m10176;v01567/m10142 v02311/m10176;v00339/m10080;v01870/m10\
    145 v02642/m10179;v00403/m10081;v01835/m10146 v02621/m10179;v01851/m10146 v02697/m10179;v02575\
    /m10150 v03132/m10187;v02669/m10150 v03182/m10188;v02630/m10150 v03221/m10189;v02706/m10150 v0\
    3237/m10189;v02440/m10156 v02946/m10194;v02423/m10158 v02925/m10194;v02452/m10158 v02843/m1019\
    3;v02464/m10158 v03001/m10194;v02829/m10164 v03378/m10201;v02968/m10164 v03428/m10202;v02934/m\
    10164 v03467/m10203;v02846/m10165 v03310/m10203;v03010/m10164 v03483/m10203;v00338/m10080;v004\
    02/m10081"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 36) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 22, Row014From000Claim (indexAfter (n := 36) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row014From000Test (indexAfter (n := 36) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 36, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 36) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v01548 v02295;v00309;v01978 v02587;v00333;v01867 v02566;v01920 v02608;v02596 v0\
    3113;v02690 v03166;v02651 v03129;v02761 v03179;v02450 v02841;v02437 v02820;v02437 v02807;v0247\
    8 v02904;v02850 v03359;v02964 v03412;v02949 v03375;v02825 v03289;v02985 v03425;v00308;v00332"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01548/m10141 v02295/m10176;v00309/m10081;v01978/m10146 v02587/m10179;v00333/m1\
    0081;v01867/m10146 v02566/m10179;v01920/m10146 v02608/m10179;v02596/m10150 v03113/m10189;v0269\
    0/m10149 v03166/m10189;v02651/m10150 v03129/m10189;v02761/m10150 v03179/m10189;v02450/m10160 v\
    02841/m10194;v02437/m10160 v02820/m10194;v02437/m10161 v02807/m10194;v02478/m10160 v02904/m101\
    94;v02850/m10164 v03359/m10203;v02964/m10165 v03412/m10203;v02949/m10165 v03375/m10203;v02825/\
    m10165 v03289/m10203;v02985/m10165 v03425/m10203;v00308/m10081;v00332/m10081"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 36) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 21, Row015From000Claim (indexAfter (n := 36) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row015From000Test (indexAfter (n := 36) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 36, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 36) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows016From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00019;v00226;v00053;v00191;v00257;v00475;v00506;v00493;v00517;v00403;v00339;v\
    00333;v00427;v00580;v00639;v00614;v00545;v00662;v00018;v00052"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00019/m10071;v00226/m10083;v00053/m10071;v00191/m10083;v00257/m10083;v00475/m\
    10088;v00506/m10084;v00493/m10088;v00517/m10088;v00403/m10092;v00339/m10091;v00333/m10092;v004\
    27/m10092;v00580/m10093;v00639/m10093;v00614/m10093;v00545/m10093;v00662/m10093;v00018/m10071;\
    v00052/m10071"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 36) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 20, Row016From000Claim (indexAfter (n := 36) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row016From000Test (indexAfter (n := 36) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 36, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 36) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v00864 v01902;v00191;v00790 v01849;v00845 v01918;v01419 v02775;v01437 v02699;\
    v01340 v02702;v01361 v02610;v01239 v02150;v01142 v02066;v01184 v02066;v01220 v02166;v02242 v03\
    056;v02263 v03003;v02110 v03035;v02221 v02883;v02131 v02906;v00216;v00181"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00864/m10206 v01902/m10227;v00191/m10083;v00790/m10206 v01849/m10227;v0\
      0845/m10207 v01918/m10228;v01419/m10208 v02775/m10230;v01437/m10208 v02699/m10230;v01340\
      /m10208 v02702/m10229;v01361/m10209 v02610/m10230;v01239/m10218 v02150/m10235;v01142/m10\
      218 v02066/m10235;v01184/m10218 v02066/m10236;v01220/m10217 v02166/m10235;v02242/m10221 \
      v03056/m10241;v02263/m10221 v03003/m10240;v02110/m10221 v03035/m10241;v02221/m10221 v028\
      83/m10241;v02131/m10222 v02906/m10240;v00216/m10083;v00181/m10083"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 36) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 19, Row017From000Claim (indexAfter (n := 36) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row017From000Test (indexAfter (n := 36) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 36, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 36) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows016From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00022;v00168;v00203;v00493;v00517;v00475;v00506;v00339;v00280;v00309;v\
      00374;v00614;v00662;v00580;v00545;v00639;v00052;v00018"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00022/m10072;v00168/m10083;v00203/m10082;v00493/m10088;v00517/m10205;v00475\
    /m10089;v00506/m10086;v00339/m10091;v00280/m10091;v00309/m10092;v00374/m10091;v00614/m10093;v0\
    0662/m10095;v00580/m10095;v00545/m10095;v00639/m10095;v00052/m10071;v00018/m10072"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 36) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 18, Row018From000Claim (indexAfter (n := 36) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row018From000Test (indexAfter (n := 36) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 36, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 36) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v00753 v01833;v00771 v01865;v01340 v02702;v01361 v02665;v01282 v02626;v0130\
    0 v02571;v01142 v02066;v01108 v02029;v01121 v02050;v01123 v02087;v02110 v03035;v02131 v02961;v\
    02031 v03022;v02089 v02862;v02052 v02864;v00181;v00162"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00753/m10206 v01833/m10227;v00771/m10207 v01865/m10228;v01340/m10208 v0270\
    2/m10229;v01361/m10208 v02665/m10230;v01282/m10208 v02626/m10229;v01300/m10208 v02571/m10229;v\
    01142/m10218 v02066/m10235;v01108/m10218 v02029/m10235;v01121/m10218 v02050/m10235;v01123/m102\
    17 v02087/m10235;v02110/m10221 v03035/m10241;v02131/m10221 v02961/m10240;v02031/m10221 v03022/\
    m10241;v02089/m10221 v02862/m10241;v02052/m10221 v02864/m10240;v00181/m10083;v00162/m10083"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 36) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 17, Row019From000Claim (indexAfter (n := 36) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row019From000Test (indexAfter (n := 36) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 36, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 36) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows016From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00827 v01976;v01398 v02757;v01398 v02678;v01319 v02647;v01319 v02592;v012\
    60 v02182;v01144 v02108;v01218 v02129;v01186 v02219;v02184 v03077;v02184 v02982;v02068 v03037;\
    v02168 v02904;v02068 v02885;v00251;v00184"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00827/m10206 v01976/m10227;v01398/m10208 v02757/m10229;v01398/m10209 v026\
    78/m10230;v01319/m10208 v02647/m10229;v01319/m10209 v02592/m10229;v01260/m10218 v02182/m10235;\
    v01144/m10217 v02108/m10235;v01218/m10218 v02129/m10236;v01186/m10217 v02219/m10235;v02184/m10\
    221 v03077/m10241;v02184/m10222 v02982/m10240;v02068/m10221 v03037/m10240;v02168/m10221 v02904\
    /m10241;v02068/m10222 v02885/m10240;v00251/m10083;v00184/m10082"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 36) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 16, Row020From000Claim (indexAfter (n := 36) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row020From000Test (indexAfter (n := 36) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 36, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 36) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v01705 v03229;v01721 v03141;v01733 v03241;v01745 v03186;v02623 v0321\
      9;v02568 v03127;v02644 v03127;v02678 v03247;v03104 v03606;v03121 v03571;v03157 v03617;v0\
      3212 v03564;v03170 v03588;v00474;v00490"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01705/m10210 v03229/m10231;v01721/m10211 v03141/m10232;v01733/m1021\
      3 v03241/m10233;v01745/m10215 v03186/m10234;v02623/m10220 v03219/m10237;v02568/m10220 v0\
      3127/m10237;v02644/m10220 v03127/m10238;v02678/m10220 v03247/m10237;v03104/m10223 v03606\
      /m10246;v03121/m10223 v03571/m10242;v03157/m10225 v03617/m10247;v03212/m10223 v03564/m10\
      246;v03170/m10226 v03588/m10244;v00474/m10088;v00490/m10089"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 36) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 15, Row021From000Claim (indexAfter (n := 36) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row021From000Test (indexAfter (n := 36) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 36, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 36) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows016From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01721 v03121;v01745 v03191;v01745 v03170;v02699 v03235;v02610 v03177;v0\
    2754 v03177;v02757 v03247;v03141 v03623;v03141 v03571;v03186 v03633;v03257 v03585;v03186 v0358\
    8;v00502;v00514"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01721/m10212 v03121/m10231;v01745/m10213 v03191/m10231;v01745/m10216 v0\
    3170/m10234;v02699/m10220 v03235/m10237;v02610/m10220 v03177/m10237;v02754/m10220 v03177/m1023\
    8;v02757/m10219 v03247/m10239;v03141/m10223 v03623/m10242;v03141/m10224 v03571/m10243;v03186/m\
    10225 v03633/m10247;v03257/m10223 v03585/m10246;v03186/m10226 v03588/m10245;v00502/m10084;v005\
    14/m10089"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 36) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 14, Row022From000Claim (indexAfter (n := 36) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row022From000Test (indexAfter (n := 36) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 36, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 36) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v01701 v03225;v01717 v03136;v02568 v03127;v02555 v03090;v02589 v03111;v\
    02592 v03198;v03157 v03617;v03170 v03592;v03099 v03604;v03207 v03562;v03117 v03567;v00490;v004\
    71"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01701/m10213 v03225/m10233;v01717/m10214 v03136/m10234;v02568/m10220 v\
    03127/m10237;v02555/m10220 v03090/m10237;v02589/m10220 v03111/m10237;v02592/m10219 v03198/m102\
    37;v03157/m10225 v03617/m10247;v03170/m10225 v03592/m10242;v03099/m10225 v03604/m10247;v03207/\
    m10225 v03562/m10247;v03117/m10225 v03567/m10244;v00490/m10089;v00471/m10089"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 36) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 13, Row023From000Claim (indexAfter (n := 36) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row023From000Test (indexAfter (n := 36) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 36, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 36) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock105.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows024From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01717 v03117;v02665 v03177;v02571 v03148;v02681 v03164;v02647 v03198;\
    v03191 v03633;v03191 v03592;v03136 v03620;v03253 v03583;v03136 v03567;v00514;v00495"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01717/m10216 v03117/m10233;v02665/m10220 v03177/m10239;v02571/m10219 \
    v03148/m10237;v02681/m10219 v03164/m10238;v02647/m10219 v03198/m10239;v03191/m10223 v03633/m10\
    258;v03191/m10224 v03592/m10243;v03136/m10225 v03620/m10244;v03253/m10225 v03583/m10247;v03136\
    /m10226 v03567/m10245;v00514/m10090;v00495/m10086"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 36) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 12, Row024From000Claim (indexAfter (n := 36) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row024From000Test (indexAfter (n := 36) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 36, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 36) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01621 v02362;v01484 v02309;v01558 v02309;v01637 v02373;v02927 v\
      03465;v03003 v03481;v02822 v03373;v02841 v03308;v02961 v03423;v00399;v00329"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01621/m10248 v02362/m10259;v01484/m10248 v02309/m10259;v01558/m1024\
    9 v02309/m10262;v01637/m10249 v02373/m10260;v02927/m10250 v03465/m10264;v03003/m10250 v03481/m\
    10264;v02822/m10250 v03373/m10264;v02841/m10251 v03308/m10264;v02961/m10250 v03423/m10266;v003\
    99/m10091;v00329/m10091"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 36) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 11, Row025From000Claim (indexAfter (n := 36) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row025From000Test (indexAfter (n := 36) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 36, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 36) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows024From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01447 v02277;v01463 v02293;v01500 v02325;v02822 v03373;v02906 v0342\
    3;v02788 v03336;v02807 v03287;v02864 v03394;v00329;v00270"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01447/m10248 v02277/m10259;v01463/m10249 v02293/m10260;v01500/m1024\
    9 v02325/m10260;v02822/m10250 v03373/m10264;v02906/m10250 v03423/m10264;v02788/m10250 v03336/m\
    10264;v02807/m10251 v03287/m10264;v02864/m10250 v03394/m10264;v00329/m10091;v00270/m10091"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 36) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 10, Row026From000Claim (indexAfter (n := 36) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row026From000Test (indexAfter (n := 36) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 36, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 36) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01542 v02293;v01600 v02346;v02946 v03373;v02980 v03423;v02843 v033\
    57;v02820 v03287;v02959 v03410;v00329;v00305"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01542/m10248 v02293/m10263;v01600/m10248 v02346/m10261;v02946/m102\
    51 v03373/m10265;v02980/m10251 v03423/m10265;v02843/m10250 v03357/m10264;v02820/m10251 v03287/\
    m10265;v02959/m10251 v03410/m10265;v00329/m10092;v00305/m10091"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 36) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 9, Row027From000Claim (indexAfter (n := 36) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row027From000Test (indexAfter (n := 36) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 36, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 36) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows024From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01679 v02405;v02982 v03493;v03077 v03493;v02885 v03444;v02904 v03\
    324;v03037 v03444;v00423;v00364"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01679/m10248 v02405/m10259;v02982/m10250 v03493/m10264;v03077/m10\
    251 v03493/m10266;v02885/m10250 v03444/m10264;v02904/m10251 v03324/m10264;v03037/m10250 v03444\
    /m10266;v00423/m10091;v00364/m10091"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 36) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 8, Row028From000Claim (indexAfter (n := 36) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row028From000Test (indexAfter (n := 36) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 36, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 36) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03527 v03705;v03571 v03733;v03540 v03719;v03551 v03668;v03592 v0\
    3747;v00579;v00611"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03527/m10252 v03705/m10267;v03571/m10253 v03733/m10268;v03540/m1\
    0254 v03719/m10270;v03551/m10256 v03668/m10268;v03592/m10253 v03747/m10272;v00579/m10093;v0061\
    1/m10095"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 36) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 7, Row029From000Claim (indexAfter (n := 36) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row029From000Test (indexAfter (n := 36) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 36, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 36) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows024From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03623 v03733;v03588 v03747;v03585 v03689;v03633 v03747;v00638;v\
    00659"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03623/m10252 v03733/m10269;v03588/m10254 v03747/m10270;v03585/m\
    10256 v03689/m10268;v03633/m10257 v03747/m10273;v00638/m10093;v00659/m10095"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 36) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 6, Row030From000Claim (indexAfter (n := 36) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row030From000Test (indexAfter (n := 36) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 36, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 36) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03524 v03703;v03549 v03666;v03567 v03731;v00611;v00576"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03524/m10254 v03703/m10270;v03549/m10257 v03666/m10271;v03567/\
    m10255 v03731/m10271;v00611/m10095;v00576/m10095"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 36) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 36) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 5, Row031From000Claim (indexAfter (n := 36) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row031From000Test (indexAfter (n := 36) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 36, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 36) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows032From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03537 v03654;v03583 v03687;v00544;v00541"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03537/40321/14320 v03654/40312/13420;v03583/40312/13420 v0368\
    7/40312/13420;v00544/2031/1302;v00541/3021/1320"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 36) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 36) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 4, Row032From000Claim (indexAfter (n := 36) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row032From000Test (indexAfter (n := 36) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 36, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 36) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03620 v03731;v00659;v00635"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03620/20134/12034 v03731/42310/43120;v00659/3120/3120;v00635\
    /3021/1320"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 36) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 36) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 3, Row033From000Claim (indexAfter (n := 36) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row033From000Test (indexAfter (n := 36) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 36, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 36) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block105.Rows032From000

open EN.Certificate.ReplayGluingRows.Block105



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00017;v00048"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00017/102/102;v00048/201/120"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 36) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 36) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 2, Row034From000Claim (indexAfter (n := 36) 34 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row034From000Test (indexAfter (n := 36) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 36, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 36) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00013"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00013/201/120"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 36) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 36) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 36) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 1, Row035From000Claim (indexAfter (n := 36) 35 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row035From000Test (indexAfter (n := 36) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 36, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 36) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block105.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block105 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block105



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block105.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block105.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block105.Rows032From000.Row035From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block105.Rows032From000.Row035From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block105.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block105.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block105.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block105.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block105
end
end
