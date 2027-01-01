/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P024
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P026
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block310Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock310.B0002
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock310.B0004
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock310.B0006

/-! Check gluing witnesses and row contributions for certificate block 310. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows000From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00167;v00200;v00190;v00173;v00760;v00210;v00780;v00780;v00196;v00797;v00177;v00756;v0020\
      6;v00793;v00206;v00775;v00775;v01114;v01156;v01135;v01151;v01130;v00168;v01012;v00203;v0\
      1033;v00191;v01046;v01067;v01287;v01324;v01304;v01345;v01366;v01843;v01859;v01879;v01879\
      \x3bv01896;v02043;v02080;v02060;v02122;v02101;v02143;v00170;v01003;v00201;v01043;v00193;\
      v01024;v01058;v01839;v01874;v01874;v01855;v01892;v01278;v01336;v01315;v01296;v01357;v020\
      38;v02117;v02096;v02075;v02055;v02138;v02516;v02535;v02527;v02546;v02542;v02635;v02656;v\
      02580;v02711;v02669;v02690;v02623;v02699;v02644;v02568;v02678;v02665;v03025;v03044;v0287\
      1;v03040;v02867;v02968;v02964;v00167;v00200;v00190"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00167/m10074;v00200/m10073;v00190/m10074;v00173/m10074;v00760/m10097;v00210/m10073;v00780/m10\
    097;v00780/m10098;v00196/m10074;v00797/m10097;v00177/m10074;v00756/m10099;v00206/m10073;v00793\
    /m10099;v00206/m10074;v00775/m10099;v00775/m10100;v01114/m10102;v01156/m10101;v01135/m10101;v0\
    1151/m10102;v01130/m10102;v00168/m10074;v01012/m10103;v00203/m10073;v01033/m10103;v00191/m1007\
    4;v01046/m10104;v01067/m10103;v01287/m10105;v01324/m10105;v01304/m10105;v01345/m10105;v01366/m\
    10105;v01843/m10107;v01859/m10107;v01879/m10107;v01879/m10108;v01896/m10107;v02043/m10109;v020\
    80/m10109;v02060/m10109;v02122/m10109;v02101/m10109;v02143/m10109;v00170/m10074;v01003/m10287;\
    v00201/m10073;v01043/m10287;v00193/m10074;v01024/m10287;v01058/m10287;v01839/m10111;v01874/m10\
    111;v01874/m10112;v01855/m10111;v01892/m10111;v01278/m10113;v01336/m10113;v01315/m10113;v01296\
    /m10114;v01357/m10113;v02038/m10115;v02117/m10115;v02096/m10115;v02075/m10115;v02055/m10116;v0\
    2138/m10115;v02516/m10121;v02535/m10117;v02527/m10123;v02546/m10118;v02542/m10121;v02635/m1012\
    4;v02656/m10124;v02580/m10124;v02711/m10124;v02669/m10125;v02690/m10124;v02623/m10127;v02699/m\
    10127;v02644/m10127;v02568/m10127;v02678/m10127;v02665/m10127;v03025/m10129;v03044/m10128;v028\
    71/m10128;v03040/m10129;v02867/m10129;v02968/m10128;v02964/m10129;v00167/m10074;v00200/m10073;\
    v00190/m10074"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 95) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 95, Row000From000Claim j := by
  exact RowCheck000325.sound (fun j : Fin 95 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 95, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 95) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00235;v00256;v00210;v00780;v00245;v00817;v00834;v00262;v00854;v00206;v00793;v00241;v00867;v0\
    0266;v00849;v00849;v01156;v01253;v01198;v01266;v01227;v00203;v01033;v00238;v01088;v00257;v0106\
    2;v01101;v01324;v01383;v01324;v01403;v01403;v01859;v01912;v01932;v01932;v01949;v02080;v02160;v\
    02080;v02196;v02176;v02196;v00201;v01043;v00236;v01003;v00259;v01058;v01024;v01874;v01964;v019\
    82;v01927;v02001;v01336;v01415;v01394;v01354;v01433;v02117;v02249;v02228;v02191;v02134;v02266;\
    v02535;v02516;v02542;v02546;v02527;v02656;v02732;v02601;v02766;v02685;v02745;v02699;v02775;v02\
    754;v02610;v02757;v02702;v03044;v03065;v02892;v03080;v02909;v02989;v03006;v00200;v00235;v00256"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00235/m10073;v00256/m10074;v00210/m10073;v00780/m10097;v00245/m10073;v00817/m10097;v008\
      34/m10097;v00262/m10074;v00854/m10097;v00206/m10073;v00793/m10099;v00241/m10073;v00867/m\
      10099;v00266/m10074;v00849/m10099;v00849/m10100;v01156/m10101;v01253/m10101;v01198/m1010\
      1;v01266/m10102;v01227/m10102;v00203/m10073;v01033/m10103;v00238/m10073;v01088/m10103;v0\
      0257/m10074;v01062/m10104;v01101/m10104;v01324/m10105;v01383/m10105;v01324/m10106;v01403\
      /m10105;v01403/m10106;v01859/m10107;v01912/m10107;v01932/m10107;v01932/m10108;v01949/m10\
      107;v02080/m10109;v02160/m10109;v02080/m10110;v02196/m10109;v02176/m10109;v02196/m10110;\
      v00201/m10073;v01043/m10287;v00236/m10073;v01003/m10288;v00259/m10074;v01058/m10288;v010\
      24/m10288;v01874/m10111;v01964/m10111;v01982/m10111;v01927/m10111;v02001/m10111;v01336/m\
      10113;v01415/m10113;v01394/m10113;v01354/m10114;v01433/m10114;v02117/m10115;v02249/m1011\
      5;v02228/m10115;v02191/m10115;v02134/m10116;v02266/m10116;v02535/m10117;v02516/m10122;v0\
      2542/m10122;v02546/m10119;v02527/m10289;v02656/m10124;v02732/m10124;v02601/m10124;v02766\
      /m10124;v02685/m10125;v02745/m10125;v02699/m10127;v02775/m10127;v02754/m10127;v02610/m10\
      127;v02757/m10126;v02702/m10126;v03044/m10128;v03065/m10128;v02892/m10128;v03080/m10129;\
      v02909/m10129;v02989/m10128;v03006/m10129;v00200/m10073;v00235/m10073;v00256/m10074"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 95) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 94, Row001From000Claim (indexAfter (n := 95) 1 j) := by
  exact RowCheck000325.sound (fun j : Fin 94 => Row001From000Test (indexAfter (n := 95) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 95, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 95) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows000From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00225;v00196;v00797;v00262;v00854;v00854;v00231;v00871;v00206;v00775;v00266;v00849;v00\
      241;v00812;v00830;v01151;v01266;v01232;v01248;v01193;v00191;v01046;v00257;v01062;v00226;\
      v01007;v01028;v01345;v01403;v01366;v01424;v01441;v01879;v01932;v01969;v01986;v02006;v021\
      22;v02196;v02143;v02254;v02233;v02271;v00193;v01024;v00259;v01058;v00228;v01079;v01098;v\
      01855;v01927;v01927;v01908;v01945;v01315;v01394;v01375;v01312;v01391;v02075;v02191;v0217\
      1;v02155;v02071;v02187;v02527;v02542;v02514;v02530;v02540;v02711;v02766;v02614;v02779;v0\
      2706;v02761;v02644;v02754;v02720;v02589;v02741;v02681;v03040;v03080;v02913;v03061;v02888\
      \x3bv03010;v02985;v00190;v00256;v00225"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00225/m10074;v00196/m10074;v00797/m10097;v00262/m10074;v00854/m10097;v00854/m10098;v00231/m\
    10074;v00871/m10097;v00206/m10074;v00775/m10099;v00266/m10074;v00849/m10099;v00241/m10074;v008\
    12/m10099;v00830/m10099;v01151/m10102;v01266/m10102;v01232/m10101;v01248/m10102;v01193/m10102;\
    v00191/m10074;v01046/m10104;v00257/m10074;v01062/m10104;v00226/m10074;v01007/m10104;v01028/m10\
    104;v01345/m10105;v01403/m10105;v01366/m10106;v01424/m10105;v01441/m10105;v01879/m10107;v01932\
    /m10107;v01969/m10107;v01986/m10107;v02006/m10107;v02122/m10109;v02196/m10109;v02143/m10110;v0\
    2254/m10109;v02233/m10109;v02271/m10109;v00193/m10074;v01024/m10287;v00259/m10074;v01058/m1028\
    8;v00228/m10074;v01079/m10287;v01098/m10287;v01855/m10111;v01927/m10111;v01927/m10112;v01908/m\
    10111;v01945/m10111;v01315/m10113;v01394/m10113;v01375/m10114;v01312/m10114;v01391/m10114;v020\
    75/m10115;v02191/m10115;v02171/m10116;v02155/m10116;v02071/m10116;v02187/m10116;v02527/m10123;\
    v02542/m10122;v02514/m10123;v02530/m10120;v02540/m10289;v02711/m10124;v02766/m10124;v02614/m10\
    125;v02779/m10125;v02706/m10125;v02761/m10125;v02644/m10127;v02754/m10127;v02720/m10127;v02589\
    /m10127;v02741/m10127;v02681/m10126;v03040/m10129;v03080/m10129;v02913/m10128;v03061/m10129;v0\
    2888/m10129;v03010/m10128;v02985/m10129;v00190/m10074;v00256/m10074;v00225/m10074"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 95) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 93, Row002From000Claim (indexAfter (n := 95) 2 j) := by
  exact RowCheck000325.sound (fun j : Fin 93 => Row002From000Test (indexAfter (n := 95) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 95, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 95) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00176;v00764;v00214;v00785;v00785;v00199;v00801;v00179;v00759;v00213;v00796;v00209;v0\
      0779;v00779;v01118;v01161;v01140;v01155;v01134;v00174;v01017;v00212;v01038;v00197;v01050\
      \x3bv01072;v01292;v01329;v01308;v01350;v01371;v01847;v01863;v01884;v01884;v01900;v02048;\
      v02085;v02064;v02127;v02106;v02148;v00175;v01006;v00211;v01045;v00198;v01027;v01061;v018\
      42;v01878;v01878;v01858;v01895;v01281;v01339;v01318;v01298;v01360;v02042;v02121;v02100;v\
      02079;v02058;v02142;v02518;v02538;v02528;v02550;v02544;v02640;v02661;v02585;v02716;v0267\
      3;v02695;v02625;v02701;v02646;v02570;v02680;v02667;v03028;v03048;v02875;v03043;v02870;v0\
      2972;v02967;v00173;v00210;v00196"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00176/m10074;v00764/m10097;v00214/m10073;v00785/m10097;v00785/m10098;v00199/m10074;v0\
      0801/m10097;v00179/m10074;v00759/m10099;v00213/m10073;v00796/m10099;v00209/m10074;v00779\
      /m10099;v00779/m10100;v01118/m10102;v01161/m10101;v01140/m10101;v01155/m10102;v01134/m10\
      102;v00174/m10074;v01017/m10103;v00212/m10073;v01038/m10103;v00197/m10074;v01050/m10104;\
      v01072/m10103;v01292/m10105;v01329/m10105;v01308/m10105;v01350/m10105;v01371/m10105;v018\
      47/m10107;v01863/m10107;v01884/m10107;v01884/m10108;v01900/m10107;v02048/m10109;v02085/m\
      10109;v02064/m10109;v02127/m10109;v02106/m10109;v02148/m10109;v00175/m10074;v01006/m1028\
      7;v00211/m10073;v01045/m10287;v00198/m10074;v01027/m10287;v01061/m10287;v01842/m10111;v0\
      1878/m10111;v01878/m10112;v01858/m10111;v01895/m10111;v01281/m10113;v01339/m10113;v01318\
      /m10113;v01298/m10114;v01360/m10113;v02042/m10115;v02121/m10115;v02100/m10115;v02079/m10\
      115;v02058/m10116;v02142/m10115;v02518/m10121;v02538/m10117;v02528/m10123;v02550/m10118;\
      v02544/m10121;v02640/m10124;v02661/m10124;v02585/m10124;v02716/m10124;v02673/m10125;v026\
      95/m10124;v02625/m10127;v02701/m10127;v02646/m10127;v02570/m10127;v02680/m10127;v02667/m\
      10127;v03028/m10129;v03048/m10128;v02875/m10128;v03043/m10129;v02870/m10129;v02972/m1012\
      8;v02967/m10129;v00173/m10074;v00210/m10073;v00196/m10074"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 95) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 92, Row003From000Claim (indexAfter (n := 95) 3 j) := by
  exact RowCheck000325.sound (fun j : Fin 92 => Row003From000Test (indexAfter (n := 95) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 95, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 95) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block310.Rows000From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v03799 v04756;v00785;v03805 v04769;v03805 v04763;v00801;v03810 v04775;v00763;v03875 v\
      04993;v00784;v03881 v05007;v00800;v03880 v05006;v03880 v04999;v03972 v05219;v03985 v0524\
      0;v03978 v05226;v03997 v05254;v03991 v05247;v00762;v03902 v05415;v00783;v03909 v05427;v0\
      0799;v03915 v05448;v03921 v05434;v04073 v05545;v04085 v05559;v04078 v05503;v04091 v05580\
      \x3bv04097 v05566;v04496 v06213;v04502 v06227;v04508 v06255;v04508 v06234;v04513 v06241;\
      v04565 v06465;v04577 v06479;v04570 v06416;v04589 v06507;v04583 v06486;v04595 v06493;v007\
      61;v04700 v07016;v00782;v04705 v07023;v00798;v04719 v07036;v04726 v07030;v04756 v07134;v\
      04763 v07141;v04763 v07108;v04775 v07154;v04781 v07148;v04993 v07412;v05000 v07419;v0500\
      6 v07437;v04999 v07424;v05011 v07431;v05219 v07502;v05233 v07509;v05226 v07484;v05254 v0\
      7527;v05247 v07514;v05261 v07521;v05415 v07569;v05420 v07576;v05448 v07593;v05434 v07580\
      \x3bv05441 v07587;v05545 v07653;v05552 v07660;v05503 v07636;v05580 v07677;v05566 v07664;\
      v05573 v07671;v06213 v07826;v06220 v07833;v06255 v07839;v06234 v07734;v06241 v07766;v062\
      48 v07799;v06465 v08026;v06472 v08033;v06416 v07896;v06507 v08039;v06486 v07934;v06493 v\
      07966;v06500 v07999;v00760;v00780;v00797"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v03799/m10290 v04756/m10329;v00785/m10097;v03805/m10290 v04769/m10329;v03805/m10293 v04763\
    /m10330;v00801/m10097;v03810/m10290 v04775/m10329;v00763/m10097;v03875/m10297 v04993/m10332;v0\
    0784/m10097;v03881/m10295 v05007/m10331;v00800/m10097;v03880/m10297 v05006/m10332;v03880/m1030\
    0 v04999/m10332;v03972/m10301 v05219/m10333;v03985/m10301 v05240/m10333;v03978/m10301 v05226/m\
    10333;v03997/m10301 v05254/m10333;v03991/m10301 v05247/m10333;v00762/m10097;v03902/m10303 v054\
    15/m10334;v00783/m10097;v03909/m10303 v05427/m10334;v00799/m10097;v03915/m10303 v05448/m10334;\
    v03921/m10303 v05434/m10334;v04073/m10305 v05545/m10336;v04085/m10305 v05559/m10336;v04078/m10\
    305 v05503/m10336;v04091/m10305 v05580/m10336;v04097/m10305 v05566/m10336;v04496/m10309 v06213\
    /m10337;v04502/m10309 v06227/m10337;v04508/m10309 v06255/m10337;v04508/m10311 v06234/m10337;v0\
    4513/m10309 v06241/m10337;v04565/m10313 v06465/m10338;v04577/m10313 v06479/m10338;v04570/m1031\
    3 v06416/m10338;v04589/m10313 v06507/m10338;v04583/m10313 v06486/m10338;v04595/m10313 v06493/m\
    10338;v00761/m10098;v04700/m10317 v07016/m10339;v00782/m10097;v04705/m10317 v07023/m10339;v007\
    98/m10098;v04719/m10317 v07036/m10339;v04726/m10317 v07030/m10339;v04756/m10319 v07134/m10341;\
    v04763/m10319 v07141/m10341;v04763/m10320 v07108/m10341;v04775/m10319 v07154/m10341;v04781/m10\
    319 v07148/m10341;v04993/m10322 v07412/m10343;v05000/m10321 v07419/m10343;v05006/m10322 v07437\
    /m10343;v04999/m10322 v07424/m10345;v05011/m10322 v07431/m10343;v05219/m10323 v07502/m10347;v0\
    5233/m10323 v07509/m10347;v05226/m10323 v07484/m10347;v05254/m10323 v07527/m10347;v05247/m1032\
    3 v07514/m10349;v05261/m10323 v07521/m10347;v05415/m10324 v07569/m10351;v05420/m10325 v07576/m\
    10351;v05448/m10324 v07593/m10351;v05434/m10324 v07580/m10353;v05441/m10324 v07587/m10351;v055\
    45/m10326 v07653/m10355;v05552/m10326 v07660/m10355;v05503/m10326 v07636/m10355;v05580/m10326 \
    v07677/m10355;v05566/m10326 v07664/m10357;v05573/m10326 v07671/m10355;v06213/m10327 v07826/m10\
    359;v06220/m10327 v07833/m10359;v06255/m10327 v07839/m10359;v06234/m10327 v07734/m10359;v06241\
    /m10327 v07766/m10359;v06248/m10327 v07799/m10359;v06465/m10328 v08026/m10361;v06472/m10328 v0\
    8033/m10361;v06416/m10328 v07896/m10361;v06507/m10328 v08039/m10361;v06486/m10328 v07934/m1036\
    1;v06493/m10328 v07966/m10361;v06500/m10328 v07999/m10361;v00760/m10097;v00780/m10097;v00797/m\
    10097"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 95) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 91, Row004From000Claim (indexAfter (n := 95) 4 j) := by
  exact RowCheck000325.sound (fun j : Fin 91 => Row004From000Test (indexAfter (n := 95) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 95, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 95) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v00249;v00822;v00838;v00265;v00859;v00213;v00796;v00248;v00870;v00268;v00853;v00853;\
      v01161;v01258;v01203;v01270;v01231;v00212;v01038;v00247;v01093;v00263;v01066;v01105;v013\
      29;v01387;v01329;v01408;v01408;v01863;v01916;v01937;v01937;v01953;v02085;v02164;v02085;v\
      02201;v02180;v02201;v00211;v01045;v00246;v01006;v00264;v01061;v01027;v01878;v01968;v0198\
      5;v01931;v02005;v01339;v01418;v01397;v01356;v01435;v02121;v02253;v02232;v02195;v02137;v0\
      2269;v02538;v02518;v02544;v02550;v02528;v02661;v02737;v02606;v02771;v02689;v02749;v02701\
      \x3bv02777;v02756;v02612;v02760;v02705;v03048;v03069;v02896;v03083;v02912;v02993;v03009;\
      v00210;v00245;v00262"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00249/m10073;v00822/m10097;v00838/m10097;v00265/m10074;v00859/m10097;v00213/m10073;\
      v00796/m10099;v00248/m10073;v00870/m10099;v00268/m10074;v00853/m10099;v00853/m10100;v011\
      61/m10101;v01258/m10101;v01203/m10101;v01270/m10102;v01231/m10102;v00212/m10073;v01038/m\
      10103;v00247/m10073;v01093/m10103;v00263/m10074;v01066/m10104;v01105/m10104;v01329/m1010\
      5;v01387/m10105;v01329/m10106;v01408/m10105;v01408/m10106;v01863/m10107;v01916/m10107;v0\
      1937/m10107;v01937/m10108;v01953/m10107;v02085/m10109;v02164/m10109;v02085/m10110;v02201\
      /m10109;v02180/m10109;v02201/m10110;v00211/m10073;v01045/m10287;v00246/m10073;v01006/m10\
      288;v00264/m10074;v01061/m10288;v01027/m10288;v01878/m10111;v01968/m10111;v01985/m10111;\
      v01931/m10111;v02005/m10111;v01339/m10113;v01418/m10113;v01397/m10113;v01356/m10114;v014\
      35/m10114;v02121/m10115;v02253/m10115;v02232/m10115;v02195/m10115;v02137/m10116;v02269/m\
      10116;v02538/m10117;v02518/m10122;v02544/m10122;v02550/m10119;v02528/m10289;v02661/m1012\
      4;v02737/m10124;v02606/m10124;v02771/m10124;v02689/m10125;v02749/m10125;v02701/m10127;v0\
      2777/m10127;v02756/m10127;v02612/m10127;v02760/m10126;v02705/m10126;v03048/m10128;v03069\
      /m10128;v02896/m10128;v03083/m10129;v02912/m10129;v02993/m10128;v03009/m10129;v00210/m10\
      073;v00245/m10073;v00262/m10074"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 95) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 90, Row005From000Claim (indexAfter (n := 95) 5 j) := by
  exact RowCheck000325.sound (fun j : Fin 90 => Row005From000Test (indexAfter (n := 95) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 95, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 95) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows000From000

end
