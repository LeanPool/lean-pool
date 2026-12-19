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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P002
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P008
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P010
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P004
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007866
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007930
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block024Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock024.B0003

/-! Check gluing witnesses and assemble the verified table for block 024. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock024.B0000 -/
section
/- ENReplay.Batches.GluingBlock024.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows000From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v01351;v01832;v01848;v01864\
      \x3bv01885;v00013;v00219;v01073;v00048;v00184;v01018;v00251;v01052;v01094;v00402;v01238;\
      v00332;v01183;v00338;v01141;v00426;v01217;v01259;v01372"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v01351/m151;v01832/m155;v01848/m155;v01864/m155;v01885/m155;v00013/m0;v00219/m\
      12;v01073/m4253;v00048/m0;v00184/m12;v01018/m4253;v00251/m13;v01052/m4254;v01094/m4253;v\
      00402/m14;v01238/m4255;v00332/m14;v01183/m4255;v00338/m15;v01141/m4255;v00426/m14;v01217\
      /m4256;v01259/m4255;v01372/m267"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 000 from column 000. -/
def Row000From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 58) : Prop := Row000From000Test j = true

theorem Row000From000Tail : ∀ j : Fin 58, Row000From000Claim j := by
  exact RowCheck000325.sound (fun j : Fin 58 => Row000From000Test j) (by checked_rfl)

theorem Row000From000Check : ∀ j : Fin 58, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 58) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v00012;v00056;v00137;v00027;v00113;v00137;v00048;v00180;v00013;v00215;v00250;v00328;v00398;v0\
    0328;v00422;v00048;v00180;v00017;v00161;v00180;v00328;v00269;v00304;v00363;v00489;v00470;v0051\
    3;v00489;v00610;v00575;v00540;v00658;v00634;v01388;v01848;v01901;v01917;v01938;v00048;v00184;v\
    01018;v00017;v00162;v00997;v00181;v01039;v01052;v00332;v01183;v00273;v01162;v00308;v01120;v003\
    67;v01204;v01217;v01309"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m1;v00\
    215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v00017/m1;v0\
    0161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v00470/m20;v00513/m\
    21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v01388/m152;v01848/m155;v\
    01901/m155;v01917/m155;v01938/m155;v00048/m0;v00184/m12;v01018/m4253;v00017/m1;v00162/m13;v009\
    97/m4253;v00181/m13;v01039/m4253;v01052/m4253;v00332/m14;v01183/m4255;v00273/m14;v01162/m4255;\
    v00308/m14;v01120/m4255;v00367/m14;v01204/m4255;v01217/m4255;v01309/m267"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 001 from column 000. -/
def Row001From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 58) : Prop := Row001From000Test j = true

theorem Row001From000Tail : ∀ j : Fin 57, Row001From000Claim (indexAfter (n := 58) 1 j) := by
  exact RowCheck000325.sound (fun j : Fin 57 => Row001From000Test (indexAfter (n := 58) 1 j))
    (by checked_rfl)

theorem Row001From000Check : ∀ j : Fin 58, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 58) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows000From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v01366;v01843;v01859;v01879;v01896;v00028;v00238;v01088;\
    v00057;v00203;v01033;v00257;v01062;v01101;v00414;v01253;v00351;v01198;v00354;v01156;v00438;v01\
    227;v01266;v01383"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/m8;v0\
    0190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;v00200/m12;\
    v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;v00490/m21;v00514\
    /m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v01366/m151;v01843/m155;v01859/m15\
    5;v01879/m155;v01896/m155;v00028/m0;v00238/m12;v01088/m4253;v00057/m0;v00203/m12;v01033/m4253;\
    v00257/m13;v01062/m4254;v01101/m4254;v00414/m14;v01253/m4255;v00351/m14;v01198/m4255;v00354/m1\
    5;v01156/m4255;v00438/m14;v01227/m4256;v01266/m4256;v01383/m267"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 002 from column 000. -/
def Row002From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 58) : Prop := Row002From000Test j = true

theorem Row002From000Tail : ∀ j : Fin 56, Row002From000Claim (indexAfter (n := 58) 2 j) := by
  exact RowCheck000325.sound (fun j : Fin 56 => Row002From000Test (indexAfter (n := 58) 2 j))
    (by checked_rfl)

theorem Row002From000Check : ∀ j : Fin 58, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 58) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v00726 v00941;v00150;v00737 v00957;v00737 v00904;v00119;v00749 v01272;v00141;v00765 v0\
      1309;v00786 v01330;v00876 v01520;v00904 v01557;v00892 v01462;v00925 v01578;v00114;v0080\
      2 v01372;v00141;v00765 v01309;v00839 v01388;v00941 v01620;v00904 v01557;v00904 v01483;v0\
      0969 v01636;v01272 v01694;v01293 v01710;v01330 v01726;v01351 v01738;v01520 v01775;v0154\
      1 v01791;v01462 v01759;v01578 v01807;v01599 v01819;v04092 v04342 v05560 v06722;v04492 v0\
      6207 v06207 v09088;v04497 v06221 v06221 v09099;v04503 v06228 v06249 v09111;v04509 v0623\
      5 v06235 v09105;v00114;v00808 v01379;v03922 v04245 v05449 v06298;v00141;v00771 v01319;v0\
      3903 v04222 v05421 v06263;v00845 v01398;v03935 v04238 v05459 v06319;v03942 v04251 v0545\
      4 v06312;v00947 v01627;v04023 v04308 v05616 v06550;v00910 v01567;v04004 v04285 v05588 v0\
      6515;v00914 v01490;v03979 v04266 v05511 v06424;v00975 v01646;v04036 v04301 v05630 v06571\
      \x3bv04043 v04314 v05623 v06564;v04098 v04349 v05616 v06741"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v00726/m27 v00941/m59;v00150/m2;v00737/m27 v00957/m59;v00737/m29 v00904/m60;v00119/m2;\
      v00749/m43 v01272/m63;v00141/m4;v00765/m43 v01309/m63;v00786/m43 v01330/m63;v00876/m45 v\
      01520/m65;v00904/m45 v01557/m65;v00892/m45 v01462/m65;v00925/m45 v01578/m65;v00114/m3;v0\
      0802/m49 v01372/m67;v00141/m2;v00765/m49 v01309/m67;v00839/m49 v01388/m67;v00941/m51 v01\
      620/m69;v00904/m51 v01557/m69;v00904/m52 v01483/m69;v00969/m51 v01636/m69;v01272/m55 v01\
      694/m71;v01293/m55 v01710/m71;v01330/m55 v01726/m71;v01351/m55 v01738/m71;v01520/m57 v01\
      775/m76;v01541/m57 v01791/m76;v01462/m57 v01759/m76;v01578/m57 v01807/m76;v01599/m57 v01\
      819/m76;v04092/m3779 v04342/m3790 v05560/m3797 v06722/m3803;v04492/m4257 v06207/m4265 v0\
      6207/m4274 v09088/m4279;v04497/m4257 v06221/m4265 v06221/m4274 v09099/m4279;v04503/m425\
      7 v06228/m4265 v06249/m4274 v09111/m4279;v04509/m4257 v06235/m4265 v06235/m4274 v09105/m\
      4279;v00114/m3;v00808/m49 v01379/m67;v03922/m4259 v04245/m4266 v05449/m4276 v06298/m4281\
      \x3bv00141/m2;v00771/m49 v01319/m67;v03903/m4259 v04222/m4266 v05421/m4275 v06263/m4281;\
      v00845/m49 v01398/m67;v03935/m4259 v04238/m4268 v05459/m4276 v06319/m4281;v03942/m4259 v\
      04251/m4266 v05454/m4276 v06312/m4281;v00947/m51 v01627/m69;v04023/m4261 v04308/m4269 v0\
      5616/m4277 v06550/m4282;v00910/m51 v01567/m69;v04004/m4261 v04285/m4269 v05588/m4277 v06\
      515/m4282;v00914/m52 v01490/m69;v03979/m4261 v04266/m4269 v05511/m4277 v06424/m4282;v009\
      75/m51 v01646/m69;v04036/m4261 v04301/m4271 v05630/m4277 v06571/m4282;v04043/m4261 v0431\
      4/m4269 v05623/m4277 v06564/m4282;v04098/m4263 v04349/m4272 v05616/m4278 v06741/m4283"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 003 from column 000. -/
def Row003From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 58) : Prop := Row003From000Test j = true

theorem Row003From000Tail : ∀ j : Fin 55, Row003From000Claim (indexAfter (n := 58) 3 j) := by
  exact RowCheck000325.sound (fun j : Fin 55 => Row003From000Test (indexAfter (n := 58) 3 j))
    (by checked_rfl)

theorem Row003From000Check : ∀ j : Fin 58, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 58) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows000From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v01403;v01859;v01912;v01932;v01949;v00057;v00203;v0\
      1033;v00031;v00168;v01012;v00191;v01046;v01067;v00351;v01198;v00292;v01177;v00320;v01135\
      \x3bv00386;v01211;v01232;v01324"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v01403/m152;v01859/m155;v0191\
      2/m155;v01932/m155;v01949/m155;v00057/m0;v00203/m12;v01033/m4253;v00031/m1;v00168/m13;v0\
      1012/m4253;v00191/m13;v01046/m4254;v01067/m4253;v00351/m14;v01198/m4255;v00292/m14;v0117\
      7/m4255;v00320/m14;v01135/m4255;v00386/m14;v01211/m4256;v01232/m4255;v01324/m267"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 004 from column 000. -/
def Row004From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 58) : Prop := Row004From000Test j = true

theorem Row004From000Tail : ∀ j : Fin 54, Row004From000Claim (indexAfter (n := 58) 4 j) := by
  exact RowCheck000325.sound (fun j : Fin 54 => Row004From000Test (indexAfter (n := 58) 4 j))
    (by checked_rfl)

theorem Row004From000Check : ∀ j : Fin 58, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 58) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v00726 v00941;v00737 v00904;v00141;v00765 v01309;v00114;v00802 v01372;v00839 v01388;v0090\
    4 v01557;v00941 v01620;v00904 v01483;v00969 v01636;v00141;v00765 v01309;v00119;v00749 v01272;v\
    00786 v01330;v00904 v01557;v00876 v01520;v00892 v01462;v00925 v01578;v01293 v01710;v01272 v016\
    94;v01351 v01738;v01330 v01726;v01541 v01791;v01520 v01775;v01462 v01759;v01599 v01819;v01578 \
    v01807;v04109 v04354 v05623 v06747;v04497 v06221 v06221 v09099;v04514 v06298 v06298 v09125;v04\
    525 v06305 v06326 v09135;v04532 v06312 v06312 v09130;v00141;v00771 v01319;v03903 v04222 v0542\
    1 v06263;v00119;v00753 v01282;v03897 v04209 v05409 v06256;v00790 v01340;v03910 v04229 v05442 v\
    06284;v03916 v04238 v05428 v06277;v00910 v01567;v04004 v04285 v05588 v06515;v00880 v01530;v039\
    98 v04272 v05581 v06508;v00896 v01472;v03973 v04259 v05504 v06417;v00929 v01588;v04011 v04292 \
    v05602 v06536;v04017 v04301 v05595 v06529;v04079 v04330 v05553 v06716"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m\
      6;v00802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m6\
      5;v00904/m47 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;\
      v00749/m49 v01272/m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;\
      v00892/m51 v01462/m69;v00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;\
      v01351/m56 v01738/m73;v01330/m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;\
      v01462/m58 v01759/m78;v01599/m58 v01819/m78;v01578/m58 v01807/m78;v04109/m3781 v04354/m3\
      792 v05623/m3797 v06747/m3803;v04497/m4257 v06221/m4265 v06221/m4274 v09099/m4279;v04514\
      /m4257 v06298/m4265 v06298/m4274 v09125/m4279;v04525/m4257 v06305/m4265 v06326/m4274 v09\
      135/m4279;v04532/m4257 v06312/m4265 v06312/m4274 v09130/m4279;v00141/m2;v00771/m49 v0131\
      9/m67;v03903/m4259 v04222/m4266 v05421/m4275 v06263/m4281;v00119/m4;v00753/m49 v01282/m6\
      7;v03897/m4259 v04209/m4266 v05409/m4275 v06256/m4281;v00790/m49 v01340/m67;v03910/m425\
      9 v04229/m4266 v05442/m4275 v06284/m4281;v03916/m4259 v04238/m4266 v05428/m4275 v06277/m\
      4281;v00910/m51 v01567/m69;v04004/m4261 v04285/m4269 v05588/m4277 v06515/m4282;v00880/m5\
      1 v01530/m69;v03998/m4261 v04272/m4269 v05581/m4277 v06508/m4282;v00896/m51 v01472/m69;v\
      03973/m4261 v04259/m4269 v05504/m4277 v06417/m4282;v00929/m51 v01588/m69;v04011/m4261 v0\
      4292/m4269 v05602/m4277 v06536/m4282;v04017/m4261 v04301/m4269 v05595/m4277 v06529/m4282\
      \x3bv04079/m4263 v04330/m4272 v05553/m4278 v06716/m4283"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 005 from column 000. -/
def Row005From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 58) : Prop := Row005From000Test j = true

theorem Row005From000Tail : ∀ j : Fin 53, Row005From000Claim (indexAfter (n := 58) 5 j) := by
  exact RowCheck000325.sound (fun j : Fin 53 => Row005From000Test (indexAfter (n := 58) 5 j))
    (by checked_rfl)

theorem Row005From000Check : ∀ j : Fin 58, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 58) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows000From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541\
      \x3bv00957 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;\
      v00839 v01351;v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v013\
      09 v01710;v01388 v01738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v\
      01819;v01636 v01819;v04109 v04342 v05595 v06689;v04497 v06214 v06214 v09094;v04520 v0626\
      3 v06263 v09099;v04525 v06270 v06291 v09118;v04532 v06277 v06277 v09105;v00138;v00827 v0\
      1319;v03929 v04222 v05421 v06221;v00141;v00771 v01300;v03903 v04216 v05416 v06214;v0084\
      5 v01361;v03935 v04234 v05435 v06242;v03942 v04238 v05428 v06235;v00961 v01567;v04030 v0\
      4285 v05553 v06473;v00910 v01548;v04004 v04279 v05546 v06466;v00914 v01472;v03979 v0425\
      9 v05497 v06410;v00975 v01609;v04036 v04297 v05567 v06494;v04043 v04301 v05560 v06487;v0\
      4104 v04330 v05588 v06675"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m64;v0\
    0839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m66;v00969/m\
    46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67;v00839/m50 v0135\
    1/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/m70;v00969/m53 v01599/m70;\
    v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/m74;v01388/m56 v01738/m75;v01557\
    /m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/m79;v01636/m57 v01819/m79;v01636/m58 v\
    01819/m80;v04109/m3782 v04342/m4264 v05595/m3797 v06689/m3802;v04497/m4258 v06214/m4265 v06214\
    /m4274 v09094/m4279;v04520/m4257 v06263/m4265 v06263/m4274 v09099/m4280;v04525/m4258 v06270/m4\
    265 v06291/m4274 v09118/m4280;v04532/m4258 v06277/m4265 v06277/m4274 v09105/m4280;v00138/m3;v0\
    0827/m49 v01319/m68;v03929/m4259 v04222/m4267 v05421/m4276 v06221/m4281;v00141/m7;v00771/m50 v\
    01300/m67;v03903/m4260 v04216/m4266 v05416/m4276 v06214/m4281;v00845/m50 v01361/m68;v03935/m42\
    60 v04234/m4267 v05435/m4276 v06242/m4281;v03942/m4260 v04238/m4267 v05428/m4276 v06235/m4281;\
    v00961/m51 v01567/m70;v04030/m4261 v04285/m4270 v05553/m4277 v06473/m4282;v00910/m53 v01548/m6\
    9;v04004/m4262 v04279/m4269 v05546/m4277 v06466/m4282;v00914/m54 v01472/m70;v03979/m4262 v0425\
    9/m4270 v05497/m4277 v06410/m4282;v00975/m53 v01609/m70;v04036/m4262 v04297/m4270 v05567/m427\
    7 v06494/m4282;v04043/m4262 v04301/m4270 v05560/m4277 v06487/m4282;v04104/m4263 v04330/m4273 v\
    05588/m4278 v06675/m4283"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 006 from column 000. -/
def Row006From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 58) : Prop := Row006From000Test j = true

theorem Row006From000Tail : ∀ j : Fin 52, Row006From000Claim (indexAfter (n := 58) 6 j) := by
  exact RowCheck000325.sound (fun j : Fin 52 => Row006From000Test (indexAfter (n := 58) 6 j))
    (by checked_rfl)

theorem Row006From000Check : ∀ j : Fin 58, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 58) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v00021;v00167;v00049;v00190;v00200;v00279;v00338;v00308;v00373;v00018;v00216;v0005\
      2;v00181;v00251;v00399;v00329;v00329;v00423;v00474;v00490;v00502;v00514;v00579;v00611;v0\
      0544;v00638;v00659;v01357;v01839;v01855;v01874;v01892;v00018;v00220;v01074;v00052;v00185\
      \x3bv01019;v00254;v01055;v01095;v00403;v01239;v00333;v01184;v00339;v01142;v00427;v01220;\
      v01260;v01373"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v01357/m151;v01839/m155;v01855/m155;v01874/m155;v01892/m155;v00018/m0;v00220/m1\
    2;v01074/m4253;v00052/m0;v00185/m12;v01019/m4253;v00254/m12;v01055/m4254;v01095/m4253;v00403/m\
    14;v01239/m4255;v00333/m14;v01184/m4255;v00339/m15;v01142/m4255;v00427/m14;v01220/m4256;v01260\
    /m4255;v01373/m267"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 007 from column 000. -/
def Row007From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 58) : Prop := Row007From000Test j = true

theorem Row007From000Tail : ∀ j : Fin 51, Row007From000Claim (indexAfter (n := 58) 7 j) := by
  exact RowCheck000325.sound (fun j : Fin 51 => Row007From000Test (indexAfter (n := 58) 7 j))
    (by checked_rfl)

theorem Row007From000Check : ∀ j : Fin 58, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 58) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows008From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v011\
      20 v02049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v\
      02620;v01864 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v0256\
      5;v01351 v02662;v02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v0\
      5008 v06242 v07425 v09118;v04751 v07129 v07129 v11943;v04770 v07149 v07149 v11948;v0475\
      7 v07103 v07135 v11953;v04776 v07142 v07142 v11959;v00162;v01000 v02521;v04936 v05466 v0\
      9492 v09600;v00181;v01040 v02530;v04961 v05471 v09496 v09607;v01055 v02546;v04950 v0542\
      8 v09504 v09560;v04954 v05454 v09501 v09586;v01835 v02630;v05171 v05644 v09534 v09706;v0\
      1867 v02651;v05185 v05651 v09541 v09713;v01870 v02575;v05087 v05518 v09513 v09638;v0188\
      8 v02685;v05122 v05595 v09553 v09692;v05150 v05623 v09548 v09678;v07011 v07564 v09758 v1\
      0307"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v05008/m3815 v06242/m3825 v07425/m3837 v09118/m3848;v04751/m1037 v07\
    129/m4294 v07129/m1041 v11943/m4321;v04770/m1037 v07149/m4294 v07149/m1041 v11948/m4321;v04757\
    /m1037 v07103/m4294 v07135/m4304 v11953/m4322;v04776/m1037 v07142/m4295 v07142/m4304 v11959/m4\
    323;v00162/m8;v01000/m130 v02521/m166;v04936/m4286 v05466/m4297 v09492/m4306 v09600/m4326;v001\
    81/m8;v01040/m131 v02530/m167;v04961/m4286 v05471/m4297 v09496/m4306 v09607/m4327;v01055/m130 \
    v02546/m169;v04950/m4286 v05428/m4298 v09504/m4306 v09560/m4326;v04954/m4286 v05454/m4297 v095\
    01/m4308 v09586/m4326;v01835/m134 v02630/m175;v05171/m4289 v05644/m4300 v09534/m4315 v09706/m4\
    330;v01867/m134 v02651/m175;v05185/m4289 v05651/m4300 v09541/m4315 v09713/m4330;v01870/m135 v0\
    2575/m175;v05087/m4289 v05518/m4300 v09513/m4315 v09638/m4330;v01888/m134 v02685/m175;v05122/m\
    4289 v05595/m4300 v09553/m4315 v09692/m4331;v05150/m4289 v05623/m4300 v09548/m4315 v09678/m433\
    0;v07011/m4292 v07564/m4302 v09758/m4319 v10307/m4338"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 008 from column 000. -/
def Row008From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 58) : Prop := Row008From000Test j = true

theorem Row008From000Tail : ∀ j : Fin 50, Row008From000Claim (indexAfter (n := 58) 8 j) := by
  exact RowCheck000325.sound (fun j : Fin 50 => Row008From000Test (indexAfter (n := 58) 8 j))
    (by checked_rfl)

theorem Row008From000Check : ∀ j : Fin 58, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 58) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v00014;v00225;v00256;v00338;v00402;v00332;v00426;v00052;v00181;v00018;v00162;v00184;v\
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v013\
    91;v01855;v01908;v01927;v01945;v00052;v00185;v01019;v00018;v00165;v00998;v00185;v01040;v01053;\
    v00333;v01184;v00274;v01163;v00309;v01121;v00368;v01205;v01218;v01310"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052/m0;v\
    00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m14;v00490/m\
    17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m24;v00635/m24;v01\
    391/m152;v01855/m155;v01908/m155;v01927/m155;v01945/m155;v00052/m0;v00185/m12;v01019/m4253;v00\
    018/m1;v00165/m12;v00998/m4253;v00185/m13;v01040/m4253;v01053/m4253;v00333/m14;v01184/m4255;v0\
    0274/m14;v01163/m4255;v00309/m14;v01121/m4255;v00368/m14;v01205/m4255;v01218/m4255;v01310/m267"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 009 from column 000. -/
def Row009From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 58) : Prop := Row009From000Test j = true

theorem Row009From000Tail : ∀ j : Fin 49, Row009From000Claim (indexAfter (n := 58) 9 j) := by
  exact RowCheck000325.sound (fun j : Fin 49 => Row009From000Test (indexAfter (n := 58) 9 j))
    (by checked_rfl)

theorem Row009From000Check : ∀ j : Fin 58, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 58) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows008From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v02165;\
    v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717;v01975 v02\
    586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;v02107 v03034;v0223\
    9 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v05055 v06319 v07462 v09135;v04770 v07149 v\
    07149 v11948;v04834 v07209 v07209 v11965;v04802 v07123 v07182 v11970;v04840 v07202 v07202 v119\
    76;v00181;v01040 v02530;v04961 v05471 v09496 v09607;v00216;v00998 v02514;v04986 v05478 v09492 \
    v09600;v01019 v02527;v04961 v05442 v09496 v09567;v04979 v05459 v09504 v09593;v01867 v02651;v05\
    185 v05651 v09541 v09713;v01957 v02727;v05206 v05665 v09574 v09732;v01978 v02596;v05101 v0552\
    5 v09520 v09645;v01994 v02745;v05136 v05602 v09581 v09699;v05164 v05630 v09553 v09685;v07017 v\
    07570 v09765 v10314"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v05055\
    /m3814 v06319/m3825 v07462/m4138 v09135/m4139;v04770/m1037 v07149/m4294 v07149/m1041 v11948/m4\
    321;v04834/m1037 v07209/m4294 v07209/m1041 v11965/m4321;v04802/m1037 v07123/m4294 v07182/m430\
    4 v11970/m4322;v04840/m1037 v07202/m4295 v07202/m4304 v11976/m4323;v00181/m8;v01040/m131 v0253\
    0/m167;v04961/m4286 v05471/m4297 v09496/m4306 v09607/m4327;v00216/m8;v00998/m131 v02514/m170;v\
    04986/m4286 v05478/m4297 v09492/m4307 v09600/m4327;v01019/m131 v02527/m170;v04961/m4285 v05442\
    /m4298 v09496/m4312 v09567/m4326;v04979/m4285 v05459/m4297 v09504/m4308 v09593/m4326;v01867/m1\
    34 v02651/m175;v05185/m4289 v05651/m4300 v09541/m4315 v09713/m4330;v01957/m134 v02727/m175;v05\
    206/m4289 v05665/m4300 v09574/m4315 v09732/m4330;v01978/m134 v02596/m175;v05101/m4289 v05525/m\
    4300 v09520/m4315 v09645/m4330;v01994/m134 v02745/m175;v05136/m4289 v05602/m4300 v09581/m4315 \
    v09699/m4331;v05164/m4289 v05630/m4300 v09553/m4316 v09685/m4330;v07017/m4292 v07570/m4302 v09\
    765/m4319 v10314/m4339"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 010 from column 000. -/
def Row010From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 58) : Prop := Row010From000Test j = true

theorem Row010From000Tail : ∀ j : Fin 48, Row010From000Claim (indexAfter (n := 58) 10 j) := by
  exact RowCheck000325.sound (fun j : Fin 48 => Row010From000Test (indexAfter (n := 58) 10 j))
    (by checked_rfl)

theorem Row010From000Check : ∀ j : Fin 58, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 58) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v00823 v01975;v01141 v02107;v01259 v02181;v01217 v02128;v01183 v02218;v00184;v0101\
    8 v02526;v00251;v01052 v02539;v01094 v02539;v01848 v02696;v01917 v02751;v01917 v02607;v01938 v\
    02751;v01309 v02641;v01388 v02751;v01309 v02586;v01388 v02675;v02065 v03034;v02181 v03076;v021\
    65 v02903;v02065 v02882;v02181 v02979;v05055 v06389 v07457 v09173;v04764 v07135 v07135 v11953;\
    v04822 v07182 v07182 v11970;v04795 v07109 v07162 v11988;v04828 v07175 v07175 v12001;v00184;v01\
    021 v02530;v04943 v05471 v09496 v09567;v00251;v01053 v02540;v04979 v05485 v09504 v09560;v0109\
    5 v02542;v04954 v05435 v09501 v09548;v04975 v05459 v09504 v09553;v01851 v02706;v05178 v05658 v\
    09567 v09720;v01920 v02761;v05199 v05672 v09593 v09725;v01923 v02614;v05094 v05532 v09527 v096\
    52;v01941 v02766;v05129 v05609 v09586 v09678;v05157 v05637 v09560 v09692;v07031 v07588 v09785 \
    v10347"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v05055/m3815 v06389/m3825 v0\
    7457/m3836 v09173/m3847;v04764/m1037 v07135/m4294 v07135/m1041 v11953/m4321;v04822/m1037 v0718\
    2/m4294 v07182/m1041 v11970/m4321;v04795/m1037 v07109/m4294 v07162/m1041 v11988/m4321;v04828/m\
    1037 v07175/m4294 v07175/m1041 v12001/m4321;v00184/m9;v01021/m130 v02530/m171;v04943/m4286 v05\
    471/m4298 v09496/m4311 v09567/m4327;v00251/m8;v01053/m131 v02540/m168;v04979/m4286 v05485/m429\
    7 v09504/m4307 v09560/m4327;v01095/m131 v02542/m172;v04954/m4285 v05435/m4298 v09501/m4309 v09\
    548/m4327;v04975/m4286 v05459/m4298 v09504/m4310 v09553/m4327;v01851/m134 v02706/m175;v05178/m\
    4289 v05658/m4300 v09567/m4315 v09720/m4330;v01920/m134 v02761/m175;v05199/m4289 v05672/m4300 \
    v09593/m4315 v09725/m4331;v01923/m135 v02614/m175;v05094/m4289 v05532/m4300 v09527/m4316 v0965\
    2/m4330;v01941/m134 v02766/m176;v05129/m4289 v05609/m4300 v09586/m4316 v09678/m4331;v05157/m42\
    89 v05637/m4300 v09560/m4316 v09692/m4330;v07031/m4292 v07588/m4302 v09785/m4319 v10347/m4338"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 011 from column 000. -/
def Row011From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 58) : Prop := Row011From000Test j = true

theorem Row011From000Tail : ∀ j : Fin 47, Row011From000Claim (indexAfter (n := 58) 11 j) := by
  exact RowCheck000325.sound (fun j : Fin 47 => Row011From000Test (indexAfter (n := 58) 11 j))
    (by checked_rfl)

theorem Row011From000Check : ∀ j : Fin 58, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 58) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock024.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows008From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v05532 v06696 v08385 v09265;v06069 v08656 v08656 v12019;v06081 v08670 \
    v08670 v12030;v06087 v08677 v08691 v12042;v06100 v08705 v08705 v12056;v00270;v01955 v02723;v06\
    024 v06361 v09574 v09732;v00329;v01865 v02647;v06037 v06368 v09541 v09713;v01918 v02757;v0598\
    0 v06277 v09593 v09725;v06005 v06312 v09586 v09739;v02423 v02934;v06162 v06613 v09666 v10247;v\
    02437 v02949;v06175 v06620 v09673 v10254;v02440 v02829;v06087 v06438 v09624 v10226;v02480 v029\
    89;v06118 v06529 v09685 v10264;v06143 v06564 v09678 v10259;v07215 v07749 v09946 v10579"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v05532/m3816 v06696/m3826 v08385/m3839 v09265/m385\
    0;v06069/m4284 v08656/m4296 v08656/m4305 v12019/m4324;v06081/m4284 v08670/m4296 v08670/m4305 v\
    12030/m4324;v06087/m4284 v08677/m4296 v08691/m4305 v12042/m4324;v06100/m4284 v08705/m4296 v087\
    05/m4305 v12056/m4324;v00270/m10;v01955/m132 v02723/m173;v06024/m4287 v06361/m4299 v09574/m431\
    3 v09732/m4328;v00329/m10;v01865/m132 v02647/m173;v06037/m4287 v06368/m4299 v09541/m4313 v0971\
    3/m4328;v01918/m132 v02757/m173;v05980/m4287 v06277/m4299 v09593/m4313 v09725/m4329;v06005/m42\
    87 v06312/m4299 v09586/m4313 v09739/m4328;v02423/m136 v02934/m177;v06162/m4290 v06613/m4301 v0\
    9666/m4317 v10247/m4332;v02437/m138 v02949/m178;v06175/m4290 v06620/m4301 v09673/m4318 v10254/\
    m4333;v02440/m137 v02829/m177;v06087/m4290 v06438/m4301 v09624/m4317 v10226/m4332;v02480/m136 \
    v02989/m177;v06118/m4290 v06529/m4301 v09685/m4317 v10264/m4332;v06143/m4290 v06564/m4301 v096\
    78/m4317 v10259/m4332;v07215/m4293 v07749/m4303 v09946/m4320 v10579/m4340"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 58) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 46, Row012From000Claim (indexAfter (n := 58) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 46 => Row012From000Test (indexAfter (n := 58) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 58, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 58) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v01620 v02361;v01557 v02308;v01636 v02372;v00329;v01864 v02641;v00399;v0183\
      2 v02620;v01848 v02696;v02436 v02945;v02420 v02924;v02449 v02840;v02461 v03000;v02565 v0\
      3126;v02620 v03218;v02662 v03176;v02696 v03234;v02819 v03372;v02924 v03464;v02840 v03307\
      \x3bv02958 v03422;v03000 v03480;v05637 v06754 v08431 v09291;v06081 v08670 v08670 v12030;\
      v06137 v08761 v08761 v12062;v06143 v08768 v08782 v12072;v06156 v08796 v08796 v12079;v003\
      29;v01865 v02647;v06037 v06368 v09541 v09713;v00399;v01833 v02626;v06051 v06382 v09534 v\
      09706;v01849 v02702;v05987 v06284 v09567 v09720;v06012 v06319 v09560 v09725;v02437 v0294\
      9;v06175 v06620 v09673 v10254;v02421 v02930;v06189 v06634 v09666 v10247;v02450 v02850;v0\
      6094 v06445 v09631 v10233;v02462 v03006;v06125 v06536 v09699 v10271;v06150 v06571 v0969\
      2 v10264;v07226 v07755 v09911 v10537"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v003\
      29/m10;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m17\
      3;v02436/m138 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v0\
      3000/m178;v02565/m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696\
      /m145 v03234/m181;v02819/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m18\
      6;v02958/m149 v03422/m188;v03000/m149 v03480/m186;v05637/m3816 v06754/m3826 v08431/m384\
      0 v09291/m3851;v06081/m4284 v08670/m4296 v08670/m4305 v12030/m4324;v06137/m4284 v08761/m\
      4296 v08761/m4305 v12062/m4324;v06143/m4284 v08768/m4296 v08782/m4305 v12072/m4324;v0615\
      6/m4284 v08796/m4296 v08796/m4305 v12079/m4324;v00329/m10;v01865/m132 v02647/m173;v06037\
      /m4287 v06368/m4299 v09541/m4313 v09713/m4328;v00399/m10;v01833/m132 v02626/m173;v06051/\
      m4287 v06382/m4299 v09534/m4313 v09706/m4328;v01849/m132 v02702/m173;v05987/m4287 v06284\
      /m4299 v09567/m4313 v09720/m4328;v06012/m4287 v06319/m4299 v09560/m4313 v09725/m4328;v02\
      437/m138 v02949/m178;v06175/m4290 v06620/m4301 v09673/m4318 v10254/m4333;v02421/m138 v02\
      930/m178;v06189/m4290 v06634/m4301 v09666/m4318 v10247/m4333;v02450/m138 v02850/m177;v06\
      094/m4290 v06445/m4301 v09631/m4317 v10233/m4332;v02462/m138 v03006/m178;v06125/m4290 v0\
      6536/m4301 v09699/m4318 v10271/m4333;v06150/m4290 v06571/m4301 v09692/m4318 v10264/m4334\
      \x3bv07226/m4293 v07755/m4303 v09911/m4320 v10537/m4340"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 58) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 45, Row013From000Claim (indexAfter (n := 58) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 45 => Row013From000Test (indexAfter (n := 58) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 58, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 58) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows008From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v01917 v02\
    607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v03126;v0267\
    5 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409;v02979 v03422;v\
    05609 v06696 v08411 v09210;v06075 v08663 v08663 v12025;v06112 v08719 v08719 v12030;v06118 v087\
    26 v08740 v12049;v06131 v08754 v08754 v12056;v00305;v01976 v02592;v06031 v06340 v09520 v09645;\
    v00329;v01865 v02571;v06037 v06347 v09513 v09638;v01918 v02610;v05980 v06270 v09527 v09652;v06\
    005 v06305 v09527 v09659;v02452 v02846;v06169 v06592 v09631 v10233;v02437 v02825;v06175 v0659\
    9 v09624 v10226;v02440 v02810;v06087 v06431 v09619 v10221;v02480 v02909;v06118 v06522 v09659 v\
    10240;v06143 v06557 v09652 v10240;v07221 v07717 v09820 v10432"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v02586/m1\
    73;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m178;v02436/m\
    140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v03110/m181;v02641\
    /m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v02840/m149 v03356/m186;v029\
    45/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m187;v02979/m150 v03422/m187;v0\
    5609/m3816 v06696/m3827 v08411/m3840 v09210/m3851;v06075/m4284 v08663/m4296 v08663/m4305 v1202\
    5/m4324;v06112/m4284 v08719/m4296 v08719/m4305 v12030/m4325;v06118/m4284 v08726/m4296 v08740/m\
    4305 v12049/m4325;v06131/m4284 v08754/m4296 v08754/m4305 v12056/m4325;v00305/m10;v01976/m132 v\
    02592/m173;v06031/m4287 v06340/m4299 v09520/m4313 v09645/m4328;v00329/m11;v01865/m133 v02571/m\
    173;v06037/m4288 v06347/m4299 v09513/m4313 v09638/m4328;v01918/m133 v02610/m174;v05980/m4288 v\
    06270/m4299 v09527/m4314 v09652/m4328;v06005/m4288 v06305/m4299 v09527/m4313 v09659/m4328;v024\
    52/m136 v02846/m178;v06169/m4290 v06592/m4301 v09631/m4318 v10233/m4333;v02437/m140 v02825/m17\
    8;v06175/m4291 v06599/m4301 v09624/m4318 v10226/m4333;v02440/m142 v02810/m178;v06087/m4291 v06\
    431/m4301 v09619/m4318 v10221/m4333;v02480/m141 v02909/m178;v06118/m4291 v06522/m4301 v09659/m\
    4318 v10240/m4335;v06143/m4291 v06557/m4301 v09652/m4318 v10240/m4333;v07221/m4293 v07717/m430\
    3 v09820/m4320 v10432/m4340"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 58) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 44, Row014From000Claim (indexAfter (n := 58) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 44 => Row014From000Test (indexAfter (n := 58) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 58, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 58) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v01678 v02404;v00364;v01991 v02738;v00423;v01885 v02675;v01938 v02751;v024\
      61 v03000;v02477 v02979;v02477 v02903;v02505 v03076;v02586 v03197;v02675 v03246;v02641 v\
      03197;v02751 v03246;v02882 v03443;v02979 v03492;v02903 v03323;v03034 v03443;v03076 v0349\
      2;v05672 v06799 v08458 v09338;v06094 v08684 v08684 v12036;v06150 v08775 v08775 v12067;v0\
      6175 v08810 v08845 v12089;v06195 v08859 v08859 v12096;v00364;v01992 v02741;v06044 v0637\
      5 v09581 v09699;v00423;v01886 v02681;v06057 v06389 v09553 v09692;v01939 v02754;v05993 v0\
      6291 v09586 v09678;v06018 v06326 v09593 v09685;v02464 v03010;v06182 v06627 v09699 v10271\
      \x3bv02478 v02985;v06195 v06641 v09685 v10264;v02484 v02913;v06100 v06452 v09659 v10240;\
      v02506 v03080;v06131 v06543 v09739 v10259;v06156 v06578 v09725 v10264;v07240 v07775 v099\
      60 v10600"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v05672/m3816 v06799/m382\
    6 v08458/m3839 v09338/m3850;v06094/m4284 v08684/m4296 v08684/m4305 v12036/m4324;v06150/m4284 v\
    08775/m4296 v08775/m4305 v12067/m4324;v06175/m4284 v08810/m4296 v08845/m4305 v12089/m4324;v061\
    95/m4284 v08859/m4296 v08859/m4305 v12096/m4324;v00364/m10;v01992/m132 v02741/m174;v06044/m428\
    7 v06375/m4299 v09581/m4313 v09699/m4329;v00423/m10;v01886/m132 v02681/m173;v06057/m4287 v0638\
    9/m4299 v09553/m4313 v09692/m4329;v01939/m132 v02754/m174;v05993/m4287 v06291/m4299 v09586/m43\
    14 v09678/m4329;v06018/m4287 v06326/m4299 v09593/m4314 v09685/m4329;v02464/m136 v03010/m177;v0\
    6182/m4290 v06627/m4301 v09699/m4317 v10271/m4332;v02478/m138 v02985/m178;v06195/m4290 v06641/\
    m4301 v09685/m4318 v10264/m4333;v02484/m139 v02913/m177;v06100/m4290 v06452/m4301 v09659/m431\
    7 v10240/m4334;v02506/m138 v03080/m178;v06131/m4290 v06543/m4301 v09739/m4318 v10259/m4336;v06\
    156/m4290 v06578/m4301 v09725/m4317 v10264/m4337;v07240/m4293 v07775/m4303 v09960/m4320 v10600\
    /m4340"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 58) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 43, Row015From000Claim (indexAfter (n := 58) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 43 => Row015From000Test (indexAfter (n := 58) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 58, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 58) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows016From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v01352;v01833;v01849;v01865;v01886;v00014;v002\
    28;v01079;v00049;v00193;v01024;v00259;v01058;v01098;v00408;v01244;v00341;v01189;v00341;v01147;\
    v00432;v01223;v01263;v01375"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m1\
      4;v00332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m2\
      3;v00541/m23;v00635/m23;v00659/m23;v01352/m151;v01833/m155;v01849/m155;v01865/m155;v0188\
      6/m155;v00014/m0;v00228/m12;v01079/m4253;v00049/m0;v00193/m12;v01024/m4253;v00259/m12;v0\
      1058/m4254;v01098/m4253;v00408/m14;v01244/m4255;v00341/m14;v01189/m4255;v00341/m15;v0114\
      7/m4255;v00432/m14;v01223/m4256;v01263/m4255;v01375/m268"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 58) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 42, Row016From000Claim (indexAfter (n := 58) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 42 => Row016From000Test (indexAfter (n := 58) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 58, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 58) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v00860 v01901;v00190;v00786 v01848;v00839 v01917;v01238 v02149;v01141 v0\
      2065;v01183 v02065;v01217 v02165;v01409 v02772;v01330 v02696;v01430 v02696;v01351 v02607\
      \x3bv02239 v03055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v07057 v07612 \
      v09781 v10340;v06051 v09534 v09534 v12796;v05987 v09567 v09567 v12806;v06037 v09513 v095\
      41 v12759;v06057 v09553 v09553 v12812;v00225;v00861 v01904;v04739 v05192 v07091 v08570;v\
      00190;v00787 v01851;v04713 v05178 v07031 v08544;v00842 v01923;v04720 v05094 v07064 v0858\
      2;v04746 v05157 v07084 v08589;v01244 v02155;v04926 v05388 v08274 v08761;v01147 v02071;v0\
      4914 v05374 v08239 v08719;v01189 v02075;v04914 v05248 v08239 v08670;v01223 v02171;v0492\
      1 v05290 v08279 v08775;v04931 v05353 v08284 v08782;v05044 v06298 v07469 v09125"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v\
      01917/m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v0121\
      7/m256 v02165/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m2\
      90;v01351/m260 v02607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v\
      02882/m295;v02260/m263 v03000/m296;v02128/m264 v02903/m296;v07057/m3860 v07612/m3871 v09\
      781/m3891 v10340/m3903;v06051/m1889 v09534/m4359 v09534/m1896 v12796/m4388;v05987/m1889 \
      v09567/m4359 v09567/m1896 v12806/m4388;v06037/m1889 v09513/m4359 v09541/m1896 v12759/m43\
      88;v06057/m1889 v09553/m4359 v09553/m1896 v12812/m4388;v00225/m12;v00861/m253 v01904/m28\
      1;v04739/m4345 v05192/m4363 v07091/m4377 v08570/m4390;v00190/m12;v00787/m253 v01851/m281\
      \x3bv04713/m4345 v05178/m4363 v07031/m4377 v08544/m4390;v00842/m254 v01923/m282;v04720/m\
      4346 v05094/m4363 v07064/m4378 v08582/m4391;v04746/m4345 v05157/m4363 v07084/m4378 v0858\
      9/m4391;v01244/m255 v02155/m283;v04926/m4348 v05388/m4367 v08274/m4381 v08761/m4393;v011\
      47/m255 v02071/m283;v04914/m4348 v05374/m4367 v08239/m4381 v08719/m4393;v01189/m255 v020\
      75/m284;v04914/m4349 v05248/m4367 v08239/m4382 v08670/m4393;v01223/m256 v02171/m283;v049\
      21/m4352 v05290/m4367 v08279/m4381 v08775/m4393;v04931/m4349 v05353/m4367 v08284/m4382 v\
      08782/m4393;v05044/m4354 v06298/m4371 v07469/m4385 v09125/m4396"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 58) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 41, Row017From000Claim (indexAfter (n := 58) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 41 => Row017From000Test (indexAfter (n := 58) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 58, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 58) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows016From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v01389;v01849;v01902;v01918;v01939;v00049;v0019\
      3;v01024;v00021;v00170;v01003;v00201;v01043;v01058;v00341;v01189;v00282;v01168;v00314;v0\
      1126;v00376;v01208;v01223;v01315"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373/m14;\
    v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v00659/m25;v0063\
    8/m24;v01389/m152;v01849/m155;v01902/m155;v01918/m155;v01939/m155;v00049/m0;v00193/m12;v01024/\
    m4253;v00021/m1;v00170/m12;v01003/m4253;v00201/m13;v01043/m4253;v01058/m4253;v00341/m14;v01189\
    /m4255;v00282/m14;v01168/m4255;v00314/m14;v01126/m4255;v00376/m14;v01208/m4255;v01223/m4255;v0\
    1315/m267"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 58) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 40, Row018From000Claim (indexAfter (n := 58) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 40 => Row018From000Test (indexAfter (n := 58) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 58, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 58) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v00749 v01832;v00765 v01864;v01141 v02065;v01107 v02028;v01120 v02049;v0112\
    0 v02086;v01330 v02696;v01272 v02620;v01351 v02662;v01293 v02565;v02107 v03034;v02028 v03021;v\
    02086 v02861;v02128 v02958;v02049 v02861;v07024 v07581 v09770 v10326;v05987 v09567 v09567 v128\
    06;v05968 v09600 v09600 v12818;v05980 v09527 v09593 v12773;v05993 v09586 v09586 v12822;v00190;\
    v00787 v01851;v04713 v05178 v07031 v08544;v00167;v00750 v01835;v04694 v05171 v07011 v08538;v00\
    768 v01870;v04701 v05087 v07017 v08556;v04720 v05150 v07024 v08563;v01147 v02071;v04914 v0537\
    4 v08239 v08719;v01111 v02034;v04904 v05367 v08227 v08712;v01126 v02055;v04909 v05241 v08234 v\
    08663;v01126 v02092;v04909 v05283 v08246 v08733;v04921 v05346 v08260 v08740;v05001 v06221 v074\
    32 v09099"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v07024/m3861 v07581/m3872 v09770/m3891 v10326/m3904;v05987/m18\
      89 v09567/m4359 v09567/m1896 v12806/m4388;v05968/m1889 v09600/m4358 v09600/m1895 v12818/\
      m4387;v05980/m1889 v09527/m4358 v09593/m1896 v12773/m4388;v05993/m1889 v09586/m4358 v095\
      86/m1895 v12822/m4387;v00190/m12;v00787/m253 v01851/m281;v04713/m4345 v05178/m4363 v0703\
      1/m4377 v08544/m4390;v00167/m12;v00750/m253 v01835/m281;v04694/m4345 v05171/m4363 v07011\
      /m4377 v08538/m4390;v00768/m254 v01870/m282;v04701/m4345 v05087/m4363 v07017/m4378 v0855\
      6/m4391;v04720/m4345 v05150/m4363 v07024/m4378 v08563/m4391;v01147/m255 v02071/m283;v049\
      14/m4348 v05374/m4367 v08239/m4381 v08719/m4393;v01111/m255 v02034/m283;v04904/m4348 v05\
      367/m4367 v08227/m4381 v08712/m4393;v01126/m255 v02055/m283;v04909/m4348 v05241/m4367 v0\
      8234/m4381 v08663/m4393;v01126/m256 v02092/m283;v04909/m4350 v05283/m4367 v08246/m4381 v\
      08733/m4393;v04921/m4348 v05346/m4367 v08260/m4381 v08740/m4393;v05001/m4354 v06221/m437\
      1 v07432/m4385 v09099/m4396"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 58) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 39, Row019From000Claim (indexAfter (n := 58) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 39 => Row019From000Test (indexAfter (n := 58) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 58, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 58) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows016From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218\
      \x3bv01388 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;\
      v02165 v02903;v02181 v02979;v02065 v02882;v07084 v07616 v09774 v10392;v06012 v09560 v095\
      60 v12802;v05974 v09607 v09607 v12806;v06005 v09527 v09586 v12766;v06018 v09593 v09593 v\
      12812;v00256;v00840 v01920;v04732 v05199 v07064 v08582;v00200;v00766 v01867;v04706 v0518\
      5 v07017 v08556;v00824 v01978;v04706 v05101 v07044 v08630;v04732 v05164 v07057 v08636;v0\
      1263 v02187;v04931 v05395 v08284 v08789;v01147 v02113;v04914 v05381 v08253 v08747;v0122\
      3 v02138;v04921 v05255 v08260 v08698;v01189 v02224;v04914 v05297 v08301 v08852;v04931 v0\
      5360 v08320 v08873;v05051 v06326 v07462 v09135"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m283;v0\
    1217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v02641/m291;\
    v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v02065/m263 v03034/m29\
    6;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m296;v07084/m3861 v07616/\
    m4357 v09774/m3891 v10392/m3904;v06012/m1889 v09560/m4359 v09560/m1896 v12802/m4387;v05974/m18\
    89 v09607/m4359 v09607/m1896 v12806/m4387;v06005/m1889 v09527/m4359 v09586/m1896 v12766/m4388;\
    v06018/m1889 v09593/m4358 v09593/m1895 v12812/m4387;v00256/m12;v00840/m253 v01920/m281;v04732/\
    m4345 v05199/m4363 v07064/m4377 v08582/m4390;v00200/m13;v00766/m253 v01867/m281;v04706/m4345 v\
    05185/m4363 v07017/m4377 v08556/m4390;v00824/m253 v01978/m281;v04706/m4346 v05101/m4363 v07044\
    /m4377 v08630/m4390;v04732/m4346 v05164/m4363 v07057/m4377 v08636/m4390;v01263/m255 v02187/m28\
    3;v04931/m4348 v05395/m4367 v08284/m4381 v08789/m4393;v01147/m256 v02113/m283;v04914/m4350 v05\
    381/m4367 v08253/m4381 v08747/m4393;v01223/m255 v02138/m284;v04921/m4349 v05255/m4367 v08260/m\
    4382 v08698/m4393;v01189/m256 v02224/m283;v04914/m4351 v05297/m4367 v08301/m4381 v08852/m4393;\
    v04931/m4352 v05360/m4367 v08320/m4381 v08873/m4393;v05051/m4355 v06326/m4371 v07462/m4385 v09\
    135/m4396"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 58) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 38, Row020From000Claim (indexAfter (n := 58) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 38 => Row020From000Test (indexAfter (n := 58) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 58, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 58) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v01620 v02361;v01483 v02308;v01557 v02308;v01636 v02372;v02620 v0321\
      8;v02565 v03126;v02696 v03234;v02662 v03176;v02924 v03464;v02819 v03372;v02840 v03307;v0\
      3000 v03480;v02958 v03422;v07263 v07808 v09932 v10565;v12319 v12545 v12545 v12960;v1229\
      2 v12549 v12549 v12966;v12292 v12521 v12549 v12972;v12322 v12559 v12559 v12979;v00402;v0\
      1241 v02152;v05143 v05864 v08274 v08761;v00338;v01144 v02068;v05080 v05834 v08239 v08719\
      \x3bv01260 v02184;v05150 v05850 v08284 v08789;v05157 v05870 v08291 v08796;v01623 v02364;\
      v05339 v05948 v08418 v09002;v01486 v02311;v05276 v05918 v08398 v08976;v01563 v02315;v052\
      34 v05895 v08357 v08928;v01642 v02378;v05346 v05934 v08424 v09014;v05353 v05954 v08431 v\
      09021;v05616 v06741 v08418 v09272"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v07263/m3862 v07808/\
      m3874 v09932/m3892 v10565/m3905;v12319/m4343 v12545/m4360 v12545/m4374 v12960/m4389;v122\
      92/m4341 v12549/m4360 v12549/m4374 v12966/m4389;v12292/m4343 v12521/m4362 v12549/m4376 v\
      12972/m4389;v12322/m4343 v12559/m4362 v12559/m4376 v12979/m4389;v00402/m15;v01241/m820 v\
      02152/m825;v05143/m4347 v05864/m4364 v08274/m4379 v08761/m4392;v00338/m14;v01144/m820 v0\
      2068/m825;v05080/m4347 v05834/m4364 v08239/m4379 v08719/m4392;v01260/m862 v02184/m825;v0\
      5150/m4347 v05850/m4366 v08284/m4379 v08789/m4392;v05157/m4347 v05870/m4364 v08291/m437\
      9 v08796/m4392;v01623/m257 v02364/m285;v05339/m4353 v05948/m4368 v08418/m4383 v09002/m43\
      94;v01486/m257 v02311/m285;v05276/m4353 v05918/m4368 v08398/m4383 v08976/m4394;v01563/m2\
      58 v02315/m288;v05234/m4353 v05895/m4368 v08357/m4384 v08928/m4395;v01642/m258 v02378/m2\
      86;v05346/m4353 v05934/m4370 v08424/m4384 v09014/m4395;v05353/m4353 v05954/m4368 v08431/\
      m4384 v09021/m4395;v05616/m4356 v06741/m4372 v08418/m4386 v09272/m4397"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 58) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 37, Row021From000Claim (indexAfter (n := 58) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 37 => Row021From000Test (indexAfter (n := 58) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 58, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 58) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows016From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v07233 v07768 v09967 v10607;v12292 v12549 v12549 v12966;v12286 v12566 v12566 v12985;v12309 v\
    12538 v12582 v12991;v12313 v12578 v12578 v12998;v00338;v01144 v02068;v05080 v05834 v08239 v087\
    19;v00279;v01108 v02031;v05066 v05821 v08227 v08712;v01142 v02110;v05087 v05841 v08253 v08747;\
    v05094 v05850 v08267 v08754;v01486 v02311;v05276 v05918 v08398 v08976;v01449 v02279;v05262 v05\
    905 v08392 v08970;v01468 v02298;v05220 v05888 v08350 v08921;v01505 v02330;v05283 v05925 v0840\
    4 v08988;v05290 v05934 v08411 v08995;v05511 v06675 v08357 v09230"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v07233/m3864 v07768/m3875 v09967/m3892 v10607/m3905;v12292/m4341 v\
    12549/m4360 v12549/m4374 v12966/m4389;v12286/m4341 v12566/m4360 v12566/m4374 v12985/m4389;v123\
    09/m4343 v12538/m4361 v12582/m4374 v12991/m4389;v12313/m4341 v12578/m4360 v12578/m4374 v12998/\
    m4389;v00338/m14;v01144/m820 v02068/m825;v05080/m4347 v05834/m4364 v08239/m4379 v08719/m4392;v\
    00279/m14;v01108/m862 v02031/m825;v05066/m4347 v05821/m4364 v08227/m4379 v08712/m4392;v01142/m\
    862 v02110/m825;v05087/m4347 v05841/m4364 v08253/m4379 v08747/m4392;v05094/m4347 v05850/m4364 \
    v08267/m4379 v08754/m4392;v01486/m257 v02311/m285;v05276/m4353 v05918/m4368 v08398/m4383 v0897\
    6/m4394;v01449/m257 v02279/m285;v05262/m4353 v05905/m4368 v08392/m4383 v08970/m4394;v01468/m25\
    8 v02298/m286;v05220/m4353 v05888/m4368 v08350/m4384 v08921/m4395;v01505/m258 v02330/m286;v052\
    83/m4353 v05925/m4368 v08404/m4384 v08988/m4395;v05290/m4353 v05934/m4368 v08411/m4384 v08995/\
    m4395;v05511/m4356 v06675/m4372 v08357/m4386 v09230/m4397"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 58) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 36, Row022From000Claim (indexAfter (n := 58) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 36 => Row022From000Test (indexAfter (n := 58) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 58, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 58) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v02641 v03126;v02586 v03110;v02751 v03176;v\
    02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;v07233 v077\
    36 v09841 v10460;v12292 v12521 v12521 v12849;v12298 v12528 v12528 v12855;v12309 v12535 v12538 \
    v12861;v12313 v12538 v12538 v12868;v00332;v01186 v02068;v05115 v05834 v08239 v08670;v00308;v01\
    123 v02052;v05073 v05828 v08234 v08663;v01220 v02131;v05122 v05846 v08260 v08698;v05129 v0585\
    0 v08267 v08705;v01560 v02311;v05311 v05918 v08357 v08928;v01465 v02295;v05269 v05912 v08350 v\
    08921;v01544 v02298;v05227 v05888 v08344 v08915;v01602 v02348;v05318 v05930 v08378 v08956;v053\
    25 v05934 v08385 v08963;v05588 v06675 v08398 v09191"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v07233/m3865 v07736/m3875 v09841/m3892 v10460/m3905;v12292/m4342 v\
      12521/m4360 v12521/m4374 v12849/m4389;v12298/m4341 v12528/m4360 v12528/m4374 v12855/m438\
      9;v12309/m4344 v12535/m4360 v12538/m4375 v12861/m4389;v12313/m4342 v12538/m4360 v12538/m\
      4374 v12868/m4389;v00332/m15;v01186/m820 v02068/m826;v05115/m4347 v05834/m4365 v08239/m4\
      380 v08670/m4392;v00308/m15;v01123/m820 v02052/m825;v05073/m4347 v05828/m4364 v08234/m43\
      79 v08663/m4392;v01220/m820 v02131/m826;v05122/m4347 v05846/m4365 v08260/m4380 v08698/m4\
      392;v05129/m4347 v05850/m4365 v08267/m4380 v08705/m4392;v01560/m257 v02311/m287;v05311/m\
      4353 v05918/m4369 v08357/m4383 v08928/m4394;v01465/m257 v02295/m285;v05269/m4353 v05912/\
      m4368 v08350/m4383 v08921/m4394;v01544/m257 v02298/m2622;v05227/m4353 v05888/m4369 v0834\
      4/m4383 v08915/m4394;v01602/m257 v02348/m287;v05318/m4353 v05930/m4369 v08378/m4383 v089\
      56/m4394;v05325/m4353 v05934/m4369 v08385/m4383 v08963/m4394;v05588/m4356 v06675/m4373 v\
      08398/m4386 v09191/m4397"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 58) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 35, Row023From000Claim (indexAfter (n := 58) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 35 => Row023From000Test (indexAfter (n := 58) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 58, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 58) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock024.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows024From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v03197;\
    v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v07286 v07854 v10016 v10\
    691;v12322 v12559 v12559 v12935;v12303 v12573 v12573 v12941;v12313 v12538 v12578 v12947;v1233\
    2 v12582 v12582 v12954;v00426;v01218 v02168;v05164 v05874 v08279 v08775;v00373;v01121 v02089;v\
    05101 v05857 v08246 v08733;v01184 v02221;v05185 v05857 v08301 v08852;v05199 v05874 v08308 v088\
    59;v01639 v02375;v05360 v05958 v08424 v09014;v01502 v02327;v05297 v05941 v08404 v08988;v01605 \
    v02352;v05255 v05901 v08378 v08956;v01681 v02407;v05381 v05941 v08452 v09062;v05395 v05958 v08\
    458 v09068;v05630 v06760 v08424 v09284"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v07286/m3864 v0785\
    4/m3875 v10016/m3892 v10691/m3905;v12322/m4341 v12559/m4360 v12559/m4374 v12935/m4389;v12303/m\
    4341 v12573/m4360 v12573/m4375 v12941/m4389;v12313/m4343 v12538/m4362 v12578/m4375 v12947/m438\
    9;v12332/m4343 v12582/m4408 v12582/m4375 v12954/m4389;v00426/m15;v01218/m862 v02168/m825;v0516\
    4/m4347 v05874/m4364 v08279/m4379 v08775/m4392;v00373/m14;v01121/m862 v02089/m825;v05101/m434\
    7 v05857/m4364 v08246/m4379 v08733/m4392;v01184/m862 v02221/m825;v05185/m4347 v05857/m4366 v08\
    301/m4379 v08852/m4392;v05199/m4347 v05874/m4366 v08308/m4379 v08859/m4392;v01639/m257 v02375/\
    m285;v05360/m4353 v05958/m4368 v08424/m4383 v09014/m4394;v01502/m257 v02327/m285;v05297/m4353 \
    v05941/m4368 v08404/m4383 v08988/m4394;v01605/m258 v02352/m288;v05255/m4353 v05901/m4368 v0837\
    8/m4384 v08956/m4395;v01681/m257 v02407/m285;v05381/m4353 v05941/m4370 v08452/m4383 v09062/m43\
    94;v05395/m4353 v05958/m4370 v08458/m4383 v09068/m4394;v05630/m4356 v06760/m4372 v08424/m4386 \
    v09284/m4397"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 58) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 34, Row024From000Claim (indexAfter (n := 58) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row024From000Test (indexAfter (n := 58) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 58, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 58) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01726 v03234;v01710 v03126;v01738 v03176;v03089 v\
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v09754 v10300 v10949 v1122\
      3;v07246 v09904 v09904 v13105;v07257 v09939 v09939 v13115;v07226 v09813 v09911 v13068;v0\
      7269 v09925 v09925 v13121;v00471;v01410 v02773;v07071 v08332 v09792 v10044;v00490;v0133\
      1 v02697;v07050 v08325 v09785 v10037;v01389 v02752;v07024 v08267 v09774 v10002;v07084 v0\
      8291 v09796 v10023;v02621 v03221;v08313 v08465 v10399 v10719;v02566 v03129;v08301 v0844\
      5 v10380 v10712;v02642 v03132;v08253 v08371 v10366 v10649;v02676 v03249;v08260 v08411 v1\
      0392 v10677;v08284 v08431 v10406 v10698;v09758 v10307 v10956 v11230"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v09754/m3912 v10300/m3923 v10949/m3937 v1\
    1223/m3951;v07246/m4398 v09904/m4409 v09904/m4421 v13105/m4434;v07257/m4398 v09939/m4409 v0993\
    9/m4421 v13115/m4434;v07226/m4398 v09813/m4409 v09911/m4421 v13068/m4434;v07269/m4398 v09925/m\
    4409 v09925/m4421 v13121/m4434;v00471/m16;v01410/m863 v02773/m870;v07071/m4401 v08332/m4413 v0\
    9792/m4424 v10044/m4436;v00490/m16;v01331/m863 v02697/m870;v07050/m4401 v08325/m4413 v09785/m4\
    426 v10037/m4436;v01389/m863 v02752/m870;v07024/m4401 v08267/m4413 v09774/m4427 v10002/m4436;v\
    07084/m4401 v08291/m4413 v09796/m4425 v10023/m4436;v02621/m1294 v03221/m1302;v08313/m4404 v084\
    65/m4415 v10399/m4429 v10719/m4439;v02566/m1294 v03129/m1302;v08301/m4404 v08445/m4415 v10380/\
    m4429 v10712/m4439;v02642/m1294 v03132/m1303;v08253/m4404 v08371/m4415 v10366/m4429 v10649/m44\
    39;v02676/m1294 v03249/m1302;v08260/m4405 v08411/m4415 v10392/m4430 v10677/m4439;v08284/m4404 \
    v08431/m4415 v10406/m4429 v10698/m4439;v09758/m3229 v10307/m4418 v10956/m3238 v11230/m4442"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 58) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 33, Row025From000Claim (indexAfter (n := 58) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row025From000Test (indexAfter (n := 58) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 58, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 58) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows024From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v09774 v10333 v10967 v11236;v07257 v09939 v09939 v\
    13115;v07275 v10044 v10044 v13127;v07233 v09848 v09974 v13082;v07286 v10023 v10023 v13131;v004\
    90;v01331 v02697;v07050 v08325 v09785 v10037;v00474;v01273 v02621;v07037 v08313 v09758 v10030;\
    v01310 v02642;v07017 v08253 v09765 v09995;v07064 v08284 v09774 v10016;v02566 v03129;v08301 v08\
    445 v10380 v10712;v02553 v03092;v08296 v08438 v10373 v10705;v02587 v03113;v08246 v08364 v1035\
    9 v10642;v02587 v03200;v08246 v08404 v10387 v10670;v08279 v08424 v10392 v10691;v09747 v10281 v\
    10939 v11209"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v09774/m3912 v10333/m3923 v10967/m3935 v11236/m3952;v07257/m439\
    8 v09939/m4409 v09939/m4421 v13115/m4434;v07275/m4398 v10044/m4409 v10044/m4421 v13127/m4434;v\
    07233/m4398 v09848/m4409 v09974/m4421 v13082/m4434;v07286/m4398 v10023/m4409 v10023/m4421 v131\
    31/m4434;v00490/m16;v01331/m863 v02697/m870;v07050/m4401 v08325/m4413 v09785/m4426 v10037/m443\
    6;v00474/m17;v01273/m863 v02621/m870;v07037/m4401 v08313/m4413 v09758/m4426 v10030/m4436;v0131\
    0/m863 v02642/m870;v07017/m4401 v08253/m4413 v09765/m4427 v09995/m4436;v07064/m4401 v08284/m44\
    13 v09774/m4426 v10016/m4436;v02566/m1294 v03129/m1302;v08301/m4404 v08445/m4415 v10380/m4429 \
    v10712/m4439;v02553/m1295 v03092/m1302;v08296/m4405 v08438/m4415 v10373/m4429 v10705/m4439;v02\
    587/m1294 v03113/m1302;v08246/m4404 v08364/m4415 v10359/m4429 v10642/m4439;v02587/m1295 v03200\
    /m1302;v08246/m4405 v08404/m4415 v10387/m4429 v10670/m4439;v08279/m4405 v08424/m4415 v10392/m4\
    429 v10691/m4439;v09747/m3229 v10281/m4418 v10939/m3238 v11209/m4442"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 58) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 32, Row026From000Claim (indexAfter (n := 58) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row026From000Test (indexAfter (n := 58) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 58, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 58) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v01738 v03163;v03126 v03616;v03176 v03632;v0324\
      6 v03582;v03126 v03561;v03176 v03582;v09774 v10392 v10949 v11163;v07252 v09862 v09862 v1\
      3041;v07263 v09897 v09897 v13047;v07226 v09806 v09869 v13034;v07269 v09883 v09883 v13051\
      \x3bv00495;v01431 v02697;v07078 v08325 v09785 v09939;v00514;v01352 v02663;v07057 v08320 \
      v09781 v09932;v01389 v02676;v07024 v08260 v09770 v09918;v07084 v08284 v09774 v09925;v026\
      97 v03237;v08325 v08472 v10347 v10572;v02608 v03179;v08308 v08458 v10340 v10565;v02752 v\
      03182;v08267 v08385 v10319 v10544;v02752 v03249;v08267 v08411 v10326 v10551;v08291 v0843\
      1 v10333 v10558;v09785 v10347 v10962 v11183"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v0\
      3616/m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176\
      /m368 v03582/m407;v09774/m3915 v10392/m3924 v10949/m3938 v11163/m3951;v07252/m4398 v0986\
      2/m4409 v09862/m4421 v13041/m4434;v07263/m4399 v09897/m4409 v09897/m4421 v13047/m4434;v0\
      7226/m4399 v09806/m4409 v09869/m4421 v13034/m4434;v07269/m4399 v09883/m4409 v09883/m442\
      1 v13051/m4434;v00495/m19;v01431/m863 v02697/m869;v07078/m4401 v08325/m4412 v09785/m442\
      5 v09939/m4436;v00514/m236;v01352/m863 v02663/m870;v07057/m4401 v08320/m4413 v09781/m442\
      5 v09932/m4436;v01389/m864 v02676/m869;v07024/m4402 v08260/m4413 v09770/m4425 v09918/m44\
      36;v07084/m4402 v08284/m4412 v09774/m4425 v09925/m4436;v02697/m1294 v03237/m1302;v08325/\
      m4404 v08472/m4415 v10347/m4430 v10572/m4439;v02608/m1295 v03179/m1302;v08308/m4405 v084\
      58/m4415 v10340/m4430 v10565/m4439;v02752/m1294 v03182/m1303;v08267/m4404 v08385/m4415 v\
      10319/m4430 v10544/m4439;v02752/m1295 v03249/m1304;v08267/m4405 v08411/m4416 v10326/m443\
      0 v10551/m4439;v08291/m4405 v08431/m4416 v10333/m4430 v10558/m4439;v09785/m3229 v10347/m\
      4418 v10962/m3238 v11183/m4442"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 58) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 31, Row027From000Claim (indexAfter (n := 58) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row027From000Test (indexAfter (n := 58) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 58, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 58) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows024From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v03176 v03\
    582;v03126 v03561;v09796 v10406 v10967 v11189;v07263 v09932 v09932 v13111;v07281 v10037 v1003\
    7 v13115;v07233 v09841 v09967 v13075;v07286 v10016 v10016 v13121;v00514;v01352 v02608;v07057 v\
    08308 v09754 v09897;v00502;v01294 v02566;v07044 v08301 v09747 v09890;v01310 v02587;v07017 v082\
    46 v09747 v09876;v07064 v08279 v09754 v09883;v02663 v03179;v08320 v08458 v10300 v10523;v02566 \
    v03150;v08301 v08452 v10293 v10516;v02676 v03166;v08260 v08378 v10288 v10495;v02642 v03200;v08\
    253 v08404 v10293 v10502;v08284 v08424 v10300 v10509;v09781 v10340 v10949 v11149"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v09796/m3912 v10\
    406/m3924 v10967/m4420 v11189/m3952;v07263/m4398 v09932/m4409 v09932/m4421 v13111/m4434;v07281\
    /m4398 v10037/m4409 v10037/m4421 v13115/m4433;v07233/m4399 v09841/m4409 v09967/m4421 v13075/m4\
    434;v07286/m4399 v10016/m4409 v10016/m4421 v13121/m4433;v00514/m16;v01352/m864 v02608/m870;v07\
    057/m4402 v08308/m4413 v09754/m4424 v09897/m4436;v00502/m20;v01294/m863 v02566/m870;v07044/m44\
    01 v08301/m4413 v09747/m4426 v09890/m4436;v01310/m864 v02587/m870;v07017/m4402 v08246/m4413 v0\
    9747/m4427 v09876/m4436;v07064/m4402 v08279/m4413 v09754/m4425 v09883/m4436;v02663/m1295 v0317\
    9/m1304;v08320/m4405 v08458/m4416 v10300/m4429 v10523/m4439;v02566/m1295 v03150/m1302;v08301/m\
    4405 v08452/m4415 v10293/m4429 v10516/m4439;v02676/m1295 v03166/m1304;v08260/m4404 v08378/m441\
    5 v10288/m4429 v10495/m4439;v02642/m1295 v03200/m1304;v08253/m4405 v08404/m4416 v10293/m4430 v\
    10502/m4439;v08284/m4405 v08424/m4416 v10300/m4430 v10509/m4439;v09781/m3229 v10340/m4418 v109\
    49/m3239 v11149/m4442"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 58) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 30, Row028From000Claim (indexAfter (n := 58) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row028From000Test (indexAfter (n := 58) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 58, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 58) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03536 v03718;v03548 v03665;v03561 v03730;v03582 v0\
    3746;v09897 v10523 v11040 v11448;v12372 v12671 v12671 v13319;v12395 v12703 v12703 v13325;v1234\
    1 v12600 v12678 v13331;v12383 v12689 v12689 v13338;v00576;v02240 v03058;v08643 v08901 v10009 v\
    10204;v00611;v02108 v03037;v08623 v08894 v09988 v10185;v02182 v03077;v08563 v08754 v10016 v101\
    97;v08589 v08796 v10023 v10211;v02925 v03467;v08866 v09075 v10684 v10917;v02820 v03375;v08845 \
    v09055 v10663 v10898;v02946 v03378;v08691 v08949 v10635 v10884;v02980 v03495;v08740 v08995 v10\
    691 v10910;v08782 v09021 v10698 v10924;v09946 v10579 v11047 v11455"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 \
      v03665/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v09897/m3916 v10523/m3925 v1\
      1040/m3939 v11448/m3953;v12372/m4400 v12671/m4411 v12671/m4423 v13319/m4435;v12395/m440\
      0 v12703/m4411 v12703/m4423 v13325/m4435;v12341/m4400 v12600/m4411 v12678/m4423 v13331/m\
      4435;v12383/m4400 v12689/m4411 v12689/m4423 v13338/m4435;v00576/m23;v02240/m865 v03058/m\
      871;v08643/m4403 v08901/m4414 v10009/m4428 v10204/m4437;v00611/m23;v02108/m865 v03037/m8\
      71;v08623/m4403 v08894/m4414 v09988/m4428 v10185/m4437;v02182/m865 v03077/m908;v08563/m4\
      403 v08754/m4414 v10016/m4428 v10197/m4438;v08589/m4403 v08796/m4414 v10023/m4428 v10211\
      /m4437;v02925/m1296 v03467/m1305;v08866/m4406 v09075/m4417 v10684/m4431 v10917/m4440;v02\
      820/m1296 v03375/m1305;v08845/m4406 v09055/m4417 v10663/m4431 v10898/m4440;v02946/m1296 \
      v03378/m1306;v08691/m4406 v08949/m4417 v10635/m4431 v10884/m4440;v02980/m1296 v03495/m13\
      05;v08740/m4406 v08995/m4417 v10691/m4431 v10910/m4441;v08782/m4406 v09021/m4417 v10698/\
      m4431 v10924/m4440;v09946/m4407 v10579/m4419 v11047/m4432 v11455/m4443"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 58) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 29, Row029From000Claim (indexAfter (n := 58) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row029From000Test (indexAfter (n := 58) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 58, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 58) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows024From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v09974 v\
    10614 v11058 v11461;v12395 v12703 v12703 v13325;v12434 v12735 v12735 v13344;v12365 v12639 v127\
    28 v13350;v12417 v12742 v12742 v13357;v00611;v02108 v03037;v08623 v08894 v09988 v10185;v00579;\
    v02029 v03022;v08616 v08887 v09981 v10178;v02066 v03035;v08556 v08747 v09995 v10192;v08582 v08\
    789 v10002 v10197;v02820 v03375;v08845 v09055 v10663 v10898;v02786 v03338;v08838 v09048 v1065\
    6 v10891;v02841 v03359;v08684 v08942 v10628 v10877;v02883 v03446;v08733 v08988 v10670 v10905;v\
    08775 v09014 v10677 v10910;v09869 v10488 v11008 v11434"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m372 v037\
    46/m411;v03561/m372 v03730/m411;v09974/m3916 v10614/m3925 v11058/m3940 v11461/m3954;v12395/m44\
    00 v12703/m4411 v12703/m4423 v13325/m4435;v12434/m4400 v12735/m4410 v12735/m4422 v13344/m4435;\
    v12365/m4400 v12639/m4411 v12728/m4423 v13350/m4435;v12417/m4400 v12742/m4410 v12742/m4422 v13\
    357/m4435;v00611/m23;v02108/m865 v03037/m871;v08623/m4403 v08894/m4414 v09988/m4428 v10185/m44\
    37;v00579/m24;v02029/m865 v03022/m908;v08616/m4403 v08887/m4414 v09981/m4428 v10178/m4437;v020\
    66/m865 v03035/m908;v08556/m4403 v08747/m4414 v09995/m4428 v10192/m4437;v08582/m4403 v08789/m4\
    414 v10002/m4428 v10197/m4437;v02820/m1296 v03375/m1305;v08845/m4406 v09055/m4417 v10663/m443\
    1 v10898/m4440;v02786/m1296 v03338/m1305;v08838/m4406 v09048/m4417 v10656/m4431 v10891/m4440;v\
    02841/m1296 v03359/m1305;v08684/m4406 v08942/m4417 v10628/m4431 v10877/m4440;v02883/m1296 v034\
    46/m1305;v08733/m4406 v08988/m4417 v10670/m4431 v10905/m4440;v08775/m4406 v09014/m4417 v10677/\
    m4431 v10910/m4440;v09869/m4407 v10488/m4419 v11008/m4432 v11434/m4443"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 58) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 28, Row030From000Claim (indexAfter (n := 58) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row030From000Test (indexAfter (n := 58) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 58, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 58) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v09848 v10467 v1\
      0989 v11294;v12389 v12614 v12614 v13164;v12428 v12621 v12621 v13170;v12359 v12628 v1263\
      2 v13176;v12412 v12639 v12639 v13183;v00541;v02219 v02885;v08609 v08831 v09834 v10091;v0\
      0544;v02087 v02864;v08602 v08824 v09827 v10084;v02166 v02906;v08550 v08726 v09841 v10098\
      \x3bv08576 v08768 v09848 v10105;v02843 v03310;v08817 v09041 v10453 v10773;v02807 v03289;\
      v08810 v09034 v10446 v10766;v02822 v03292;v08677 v08935 v10439 v10759;v02906 v03326;v087\
      26 v08982 v10460 v10780;v08768 v09008 v10467 v10787;v09820 v10432 v10983 v11288"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m37\
      4 v03686/m410;v09848/m3916 v10467/m3925 v10989/m3940 v11294/m3954;v12389/m4400 v12614/m4\
      410 v12614/m4422 v13164/m4435;v12428/m4400 v12621/m4410 v12621/m4422 v13170/m4435;v12359\
      /m4400 v12628/m4410 v12632/m4422 v13176/m4435;v12412/m4400 v12639/m4410 v12639/m4422 v13\
      183/m4435;v00541/m23;v02219/m865 v02885/m871;v08609/m4403 v08831/m4414 v09834/m4428 v100\
      91/m4437;v00544/m24;v02087/m865 v02864/m871;v08602/m4403 v08824/m4414 v09827/m4428 v1008\
      4/m4437;v02166/m865 v02906/m871;v08550/m4403 v08726/m4414 v09841/m4428 v10098/m4437;v085\
      76/m4403 v08768/m4414 v09848/m4428 v10105/m4437;v02843/m1297 v03310/m1305;v08817/m4406 v\
      09041/m4417 v10453/m4431 v10773/m4440;v02807/m1296 v03289/m1305;v08810/m4406 v09034/m441\
      7 v10446/m4431 v10766/m4440;v02822/m1297 v03292/m1306;v08677/m4406 v08935/m4417 v10439/m\
      4431 v10759/m4440;v02906/m1297 v03326/m1305;v08726/m4406 v08982/m4417 v10460/m4431 v1078\
      0/m4440;v08768/m4406 v09008/m4417 v10467/m4431 v10787/m4440;v09820/m4407 v10432/m4419 v1\
      0983/m4432 v11288/m4443"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 58) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 27, Row031From000Claim (indexAfter (n := 58) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row031From000Test (indexAfter (n := 58) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 58, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 58) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows032From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v10002 v10677 v11040 v11388;v\
      12378 v12650 v12650 v13208;v12401 v12664 v12664 v13214;v12341 v12593 v12657 v13220;v1238\
      3 v12664 v12664 v13227;v00635;v02261 v03001;v08650 v08880 v09960 v10171;v00659;v02129 v0\
      2959;v08636 v08873 v09953 v10164;v02182 v02980;v08563 v08740 v09967 v10150;v08589 v0878\
      2 v09974 v10157;v03001 v03483;v08880 v09082 v10600 v10865;v02904 v03425;v08859 v09068 v1\
      0593 v10858;v02982 v03428;v08705 v08963 v10586 v10837;v03077 v03495;v08754 v08995 v1060\
      7 v10844;v08796 v09021 v10614 v10851;v09960 v10600 v11053 v11408"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v10002/m3916 v\
    10677/m3925 v11040/m3975 v11388/m3953;v12378/m4400 v12650/m4411 v12650/m4423 v13208/m4435;v124\
    01/m4463 v12664/m4410 v12664/m4422 v13214/m4435;v12341/m4463 v12593/m4411 v12657/m4423 v13220/\
    m4435;v12383/m4463 v12664/m4411 v12664/m4423 v13227/m4435;v00635/m23;v02261/m865 v03001/m908;v\
    08650/m4403 v08880/m4414 v09960/m4428 v10171/m4438;v00659/m25;v02129/m865 v02959/m908;v08636/m\
    4403 v08873/m4414 v09953/m4428 v10164/m4438;v02182/m906 v02980/m908;v08563/m4464 v08740/m4414 \
    v09967/m4428 v10150/m4438;v08589/m4464 v08782/m4414 v09974/m4428 v10157/m4438;v03001/m1296 v03\
    483/m1305;v08880/m4406 v09082/m4417 v10600/m4431 v10865/m4441;v02904/m1296 v03425/m1305;v08859\
    /m4406 v09068/m4417 v10593/m4431 v10858/m4441;v02982/m1297 v03428/m1306;v08705/m4406 v08963/m4\
    417 v10586/m4431 v10837/m4441;v03077/m1296 v03495/m1307;v08754/m4406 v08995/m4465 v10607/m443\
    1 v10844/m4441;v08796/m4406 v09021/m4465 v10614/m4431 v10851/m4441;v09960/m4407 v10600/m4419 v\
    11053/m4432 v11408/m4443"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 58) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 26, Row032From000Claim (indexAfter (n := 58) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row032From000Test (indexAfter (n := 58) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 58, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 58) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v10023 v10698 v11058 v11414;v12401 v12696 v1269\
    6 v13294;v12440 v12717 v12717 v13300;v12365 v12632 v12724 v13306;v12417 v12728 v12728 v13313;v\
    00659;v02129 v02904;v08636 v08859 v09883 v10131;v00638;v02050 v02862;v08630 v08852 v09876 v101\
    24;v02066 v02883;v08556 v08733 v09890 v10124;v08582 v08775 v09897 v10131;v02959 v03425;v08873 \
    v09068 v10509 v10818;v02862 v03396;v08852 v09062 v10502 v10811;v02961 v03412;v08698 v08956 v10\
    495 v10806;v03035 v03446;v08747 v08988 v10516 v10811;v08789 v09014 v10523 v10818;v09953 v1059\
    3 v11026 v11374"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v10023/m3916 v10698/m3925 v11058/m447\
    4 v11414/m3954;v12401/m4400 v12696/m4411 v12696/m4423 v13294/m4435;v12440/m4400 v12717/m4410 v\
    12717/m4422 v13300/m4435;v12365/m4463 v12632/m4411 v12724/m4422 v13306/m4435;v12417/m4463 v127\
    28/m4410 v12728/m4422 v13313/m4435;v00659/m23;v02129/m906 v02904/m908;v08636/m4464 v08859/m441\
    4 v09883/m4428 v10131/m4437;v00638/m24;v02050/m865 v02862/m908;v08630/m4403 v08852/m4414 v0987\
    6/m4428 v10124/m4437;v02066/m906 v02883/m908;v08556/m4464 v08733/m4414 v09890/m4428 v10124/m44\
    38;v08582/m4464 v08775/m4414 v09897/m4428 v10131/m4438;v02959/m1296 v03425/m1307;v08873/m4406 \
    v09068/m4465 v10509/m4431 v10818/m4440;v02862/m1296 v03396/m1305;v08852/m4406 v09062/m4417 v10\
    502/m4431 v10811/m4440;v02961/m1297 v03412/m1307;v08698/m4406 v08956/m4417 v10495/m4431 v10806\
    /m4440;v03035/m1296 v03446/m1307;v08747/m4406 v08988/m4465 v10516/m4431 v10811/m4441;v08789/m4\
    406 v09014/m4465 v10523/m4431 v10818/m4441;v09953/m4407 v10593/m4419 v11026/m4475 v11374/m4443"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 58) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 25, Row033From000Claim (indexAfter (n := 58) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row033From000Test (indexAfter (n := 58) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 58, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 58) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block024.Rows032From000

open EN.Certificate.ReplayGluingRows.Block024



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18297 v18735 v19222 v19757 v19222 v19757 v20892 v21040 v256\
    67 v26309 v26149 v27109 v26149 v27109 v30652 v31178;v22083 v22714 v22714 v23246 v24762 v26606 \
    v30490 v30981 v24762 v30490 v26606 v30981 v25315 v35149 v35149 v38015;v22094 v22729 v22729 v23\
    259 v24796 v26623 v30501 v30994 v24796 v30501 v26623 v30994 v25328 v35158 v35158 v38018;v2210\
    2 v22745 v22746 v23274 v24770 v26630 v30508 v31006 v24777 v30517 v26650 v31015 v25323 v35143 v\
    35155 v38026;v22103 v22747 v22747 v23275 v24797 v26645 v30513 v31011 v24797 v30513 v26645 v310\
    11 v25329 v35157 v35157 v38022;v01352;v07060 v07614 v09782 v10345;v18933 v18981 v20112 v20152 \
    v19045 v19135 v21094 v21114 v27453 v27770 v28452 v29104 v27486 v27855 v31387 v31744;v01389;v07\
    027 v07585 v09771 v10330;v18935 v18983 v20106 v20150 v19048 v19138 v21093 v21113 v27455 v2777\
    5 v28445 v29096 v27488 v27859 v31384 v31741;v07087 v07619 v09775 v10396;v18924 v18972 v20113 v\
    20153 v19030 v19120 v21093 v21110 v27451 v27775 v28466 v29125 v27484 v27844 v31396 v31758;v189\
    28 v18976 v20114 v20154 v19036 v19126 v21094 v21111 v27452 v27770 v28465 v29124 v27485 v27837 \
    v31395 v31757;v07266 v07812 v09937 v10570;v18957 v19012 v20152 v20431 v19090 v19190 v21119 v21\
    159 v27486 v27801 v28562 v29236 v27750 v27921 v31433 v31798;v07236 v07772 v09972 v10612;v1895\
    9 v19014 v20145 v20425 v19093 v19193 v21124 v21160 v27492 v27806 v28555 v29228 v27751 v27925 v\
    31441 v31807;v07237 v07740 v09846 v10465;v18943 v18992 v20139 v20419 v19060 v19151 v21104 v211\
    39 v27471 v27786 v28538 v29209 v27733 v27876 v31414 v31777;v07289 v07858 v10021 v10696;v18948 \
    v19003 v20162 v20432 v19075 v19175 v21124 v21149 v27501 v27806 v28576 v29257 v27739 v27910 v31\
    459 v31833;v18952 v19007 v20161 v20433 v19081 v19181 v21119 v21152 v27497 v27801 v28575 v2925\
    6 v27741 v27903 v31454 v31828;v19900 v19946 v20222 v20483 v20216 v20476 v21177 v21287 v27623 v\
    27949 v28683 v29380 v28678 v29374 v31527 v31911"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18297/m4201 v18735/m4206 v19222/m4211 v19757/m4214 v19\
      222/m4247 v19757/m4248 v20892/m4547 v21040/m4562 v25667/m4231 v26309/m4232 v26149/m4234 \
      v27109/m4235 v26149/m4237 v27109/m4238 v30652/m4240 v31178/m4244;v22083/m4482 v22714/m44\
      93 v22714/m4504 v23246/m4518 v24762/m4530 v26606/m4539 v30490/m4548 v30981/m4563 v24762/\
      m4576 v30490/m4588 v26606/m4602 v30981/m4612 v25315/m4624 v35149/m4636 v35149/m4647 v380\
      15/m4662;v22094/m4482 v22729/m4493 v22729/m4504 v23259/m4518 v24796/m4530 v26623/m4539 v\
      30501/m4548 v30994/m4563 v24796/m4576 v30501/m4588 v26623/m4602 v30994/m4612 v25328/m462\
      5 v35158/m4637 v35158/m4649 v38018/m4663;v22102/m4482 v22745/m4493 v22746/m4504 v23274/m\
      4518 v24770/m4530 v26630/m4539 v30508/m4549 v31006/m4564 v24777/m4576 v30517/m4588 v2665\
      0/m4602 v31015/m4612 v25323/m4624 v35143/m4636 v35155/m4648 v38026/m4663;v22103/m4482 v2\
      2747/m4493 v22747/m4504 v23275/m4518 v24797/m4530 v26645/m4539 v30513/m4549 v31011/m456\
      4 v24797/m4576 v30513/m4589 v26645/m4602 v31011/m4613 v25329/m4625 v35157/m4637 v35157/m\
      4649 v38022/m4664;v01352/m151;v07060/m4444 v07614/m4455 v09782/m4466 v10345/m4476;v18933\
      /m4485 v18981/m4496 v20112/m4507 v20152/m4520 v19045/m4533 v19135/m4541 v21094/m4554 v21\
      114/m4569 v27453/m4579 v27770/m4594 v28452/m4604 v29104/m4617 v27486/m4627 v27855/m4641 \
      v31387/m4654 v31744/m4670;v01389/m152;v07027/m4445 v07585/m4454 v09771/m4466 v10330/m447\
      7;v18935/m4486 v18983/m4497 v20106/m4508 v20150/m4520 v19048/m4533 v19138/m4541 v21093/m\
      4554 v21113/m4569 v27455/m4580 v27775/m4594 v28445/m4604 v29096/m4617 v27488/m4627 v2785\
      9/m4641 v31384/m4655 v31741/m4671;v07087/m4445 v07619/m4455 v09775/m4466 v10396/m4477;v1\
      8924/m4486 v18972/m4497 v20113/m4509 v20153/m4520 v19030/m4533 v19120/m4541 v21093/m455\
      5 v21110/m4569 v27451/m4580 v27775/m4595 v28466/m4604 v29125/m4617 v27484/m4627 v27844/m\
      4641 v31396/m4655 v31758/m4671;v18928/m4486 v18976/m4497 v20114/m4509 v20154/m4520 v1903\
      6/m4533 v19126/m4541 v21094/m4555 v21111/m4569 v27452/m4580 v27770/m4595 v28465/m4604 v2\
      9124/m4617 v27485/m4627 v27837/m4641 v31395/m4655 v31757/m4671;v07266/m4446 v07812/m445\
      6 v09937/m4467 v10570/m4478;v18957/m4487 v19012/m4498 v20152/m4510 v20431/m4521 v19090/m\
      4534 v19190/m4542 v21119/m4556 v21159/m4571 v27486/m4581 v27801/m4596 v28562/m4605 v2923\
      6/m4618 v27750/m4628 v27921/m4642 v31433/m4656 v31798/m4672;v07236/m4447 v07772/m4457 v0\
      9972/m4467 v10612/m4478;v18959/m4488 v19014/m4499 v20145/m4511 v20425/m4522 v19093/m453\
      4 v19193/m4542 v21124/m4556 v21160/m4571 v27492/m4581 v27806/m4596 v28555/m4605 v29228/m\
      4618 v27751/m4629 v27925/m4642 v31441/m4656 v31807/m4672;v07237/m4448 v07740/m4457 v0984\
      6/m4467 v10465/m4478;v18943/m4488 v18992/m4499 v20139/m4511 v20419/m4522 v19060/m4534 v1\
      9151/m4542 v21104/m4556 v21139/m4570 v27471/m4581 v27786/m4596 v28538/m4605 v29209/m461\
      8 v27733/m4628 v27876/m4642 v31414/m4656 v31777/m4672;v07289/m4447 v07858/m4457 v10021/m\
      4467 v10696/m4478;v18948/m4488 v19003/m4499 v20162/m4511 v20432/m4523 v19075/m4534 v1917\
      5/m4542 v21124/m4557 v21149/m4571 v27501/m4581 v27806/m4597 v28576/m4605 v29257/m4618 v2\
      7739/m4629 v27910/m4642 v31459/m4656 v31833/m4672;v18952/m4488 v19007/m4499 v20161/m451\
      1 v20433/m4523 v19081/m4534 v19181/m4542 v21119/m4557 v21152/m4570 v27497/m4581 v27801/m\
      4597 v28575/m4605 v29256/m4618 v27741/m4628 v27903/m4642 v31454/m4656 v31828/m4672;v1990\
      0/m4489 v19946/m4500 v20222/m4512 v20483/m4524 v20216/m4535 v20476/m4543 v21177/m4558 v2\
      1287/m4572 v27623/m4582 v27949/m4598 v28683/m4606 v29380/m4619 v28678/m4630 v29374/m464\
      3 v31527/m4657 v31911/m4673"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 58) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 24, Row034From000Claim (indexAfter (n := 58) 34 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row034From000Test (indexAfter (n := 58) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 58, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 58) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24132 v24525 v24525 v25094 v24525 v25094 v34692 v34758 v24\
    525 v34692 v25094 v34758 v25094 v34758 v34758 v43644;v24133 v24529 v24529 v25099 v24529 v2509\
    9 v34694 v34762 v24529 v34694 v25099 v34762 v25099 v34762 v34762 v43645;v24134 v24518 v24526 v\
    25095 v24518 v25087 v34687 v34752 v24526 v34687 v25096 v34759 v25095 v34752 v34759 v43646;v241\
    35 v24528 v24528 v25100 v24528 v25098 v34693 v34761 v24528 v34693 v25098 v34761 v25100 v34761 \
    v34761 v43647;v01833;v06052 v09537 v09537 v12799;v22039 v22166 v27403 v27435 v22166 v22346 v28\
    472 v28527 v27403 v28472 v31306 v38274 v27435 v28527 v38274 v38377;v01849;v05988 v09570 v0957\
    0 v12809;v22040 v22167 v27408 v27439 v22167 v22347 v28473 v28528 v27408 v28473 v31297 v38276 v\
    27439 v28528 v38276 v38378;v06013 v09563 v09563 v12805;v22030 v22155 v27407 v27437 v22155 v223\
    37 v28447 v28502 v27407 v28447 v31295 v38275 v27437 v28502 v38275 v38372;v22035 v22161 v27409 \
    v27438 v22161 v22342 v28454 v28509 v27409 v28454 v31307 v38268 v27438 v28509 v38268 v38366;v12\
    320 v12548 v12548 v12965;v22068 v22211 v28277 v28308 v22211 v22385 v28582 v28648 v28277 v2858\
    2 v38238 v38325 v28308 v28648 v38325 v38428;v12293 v12554 v12554 v12971;v22069 v22212 v28278 v\
    28309 v22212 v22386 v28583 v28649 v28278 v28583 v38239 v38326 v28309 v28649 v38326 v38429;v122\
    96 v12526 v12526 v12854;v22053 v22185 v28262 v28293 v22185 v22361 v28540 v28606 v28262 v28540 \
    v38234 v38291 v28293 v28606 v38291 v38399;v12323 v12564 v12564 v12940;v22059 v22200 v28269 v28\
    300 v22200 v22376 v28557 v28623 v28269 v28557 v38241 v38318 v28300 v28623 v38318 v38423;v2206\
    4 v22206 v28274 v28305 v22206 v22381 v28564 v28630 v28274 v28564 v38240 v38310 v28305 v28630 v\
    38310 v38417;v23482 v23648 v32128 v32587 v23648 v23791 v33305 v33412 v32128 v33305 v32367 v391\
    34 v32587 v33412 v39134 v39901"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24132/m4484 v24525/m4494 v24525/m4505 v25094/m4519 v2\
      4525/m4532 v25094/m4540 v34692/m4550 v34758/m4565 v24525/m4578 v34692/m4591 v25094/m460\
      3 v34758/m4614 v25094/m4626 v34758/m4638 v34758/m4650 v43644/m4665;v24133/m4484 v24529/m\
      4494 v24529/m4505 v25099/m4519 v24529/m4532 v25099/m4540 v34694/m4550 v34762/m4565 v2452\
      9/m4578 v34694/m4591 v25099/m4603 v34762/m4614 v25099/m4626 v34762/m4638 v34762/m4650 v4\
      3645/m4665;v24134/m4484 v24518/m4495 v24526/m4505 v25095/m4519 v24518/m4531 v25087/m454\
      0 v34687/m4552 v34752/m4567 v24526/m4578 v34687/m4592 v25096/m4603 v34759/m4615 v25095/m\
      4626 v34752/m4639 v34759/m4652 v43646/m4668;v24135/m4484 v24528/m4495 v24528/m4506 v2510\
      0/m4519 v24528/m4531 v25098/m4540 v34693/m4553 v34761/m4568 v24528/m4577 v34693/m4593 v2\
      5098/m4603 v34761/m4616 v25100/m4626 v34761/m4640 v34761/m4653 v43647/m4669;v01833/m155;\
      v06052/m4449 v09537/m4459 v09537/m4469 v12799/m4480;v22039/m4490 v22166/m4501 v27403/m45\
      14 v27435/m4526 v22166/m4536 v22346/m4544 v28472/m4559 v28527/m4573 v27403/m4584 v28472/\
      m4599 v31306/m4608 v38274/m4621 v27435/m4632 v28527/m4644 v38274/m4659 v38377/m4674;v018\
      49/m155;v05988/m4449 v09570/m4459 v09570/m4469 v12809/m4480;v22040/m4490 v22167/m4501 v2\
      7408/m4514 v27439/m4526 v22167/m4536 v22347/m4544 v28473/m4559 v28528/m4573 v27408/m458\
      4 v28473/m4599 v31297/m4607 v38276/m4621 v27439/m4632 v28528/m4644 v38276/m4659 v38378/m\
      4674;v06013/m4449 v09563/m4459 v09563/m4469 v12805/m4480;v22030/m4490 v22155/m4501 v2740\
      7/m4514 v27437/m4526 v22155/m4536 v22337/m4544 v28447/m4559 v28502/m4573 v27407/m4584 v2\
      8447/m4599 v31295/m4608 v38275/m4621 v27437/m4632 v28502/m4644 v38275/m4659 v38372/m4674\
      \x3bv22035/m4490 v22161/m4501 v27409/m4514 v27438/m4526 v22161/m4536 v22342/m4544 v28454\
      /m4559 v28509/m4573 v27409/m4584 v28454/m4599 v31307/m4608 v38268/m4620 v27438/m4632 v28\
      509/m4644 v38268/m4658 v38366/m4674;v12320/m4450 v12548/m4462 v12548/m4473 v12965/m4481;\
      v22068/m4491 v22211/m4502 v28277/m4516 v28308/m4528 v22211/m4537 v22385/m4545 v28582/m45\
      60 v28648/m4574 v28277/m4586 v28582/m4600 v38238/m4609 v38325/m4622 v28308/m4634 v28648/\
      m4645 v38325/m4660 v38428/m4675;v12293/m4450 v12554/m4460 v12554/m4470 v12971/m4481;v220\
      69/m4491 v22212/m4502 v28278/m4515 v28309/m4527 v22212/m4537 v22386/m4545 v28583/m4560 v\
      28649/m4574 v28278/m4585 v28583/m4600 v38239/m4609 v38326/m4622 v28309/m4633 v28649/m464\
      5 v38326/m4660 v38429/m4675;v12296/m4451 v12526/m4460 v12526/m4470 v12854/m4481;v22053/m\
      4491 v22185/m4502 v28262/m4515 v28293/m4527 v22185/m4537 v22361/m4545 v28540/m4560 v2860\
      6/m4574 v28262/m4585 v28540/m4600 v38234/m4609 v38291/m4622 v28293/m4633 v28606/m4645 v3\
      8291/m4660 v38399/m4675;v12323/m4450 v12564/m4460 v12564/m4470 v12940/m4481;v22059/m449\
      1 v22200/m4502 v28269/m4515 v28300/m4527 v22200/m4537 v22376/m4545 v28557/m4560 v28623/m\
      4574 v28269/m4585 v28557/m4600 v38241/m4609 v38318/m4622 v28300/m4633 v28623/m4645 v3831\
      8/m4660 v38423/m4675;v22064/m4491 v22206/m4502 v28274/m4515 v28305/m4527 v22206/m4537 v2\
      2381/m4545 v28564/m4560 v28630/m4574 v28274/m4585 v28564/m4600 v38240/m4609 v38310/m462\
      2 v28305/m4633 v28630/m4645 v38310/m4660 v38417/m4675;v23482/m4492 v23648/m4503 v32128/m\
      4517 v32587/m4529 v23648/m4538 v23791/m4546 v33305/m4561 v33412/m4575 v32128/m4587 v3330\
      5/m4601 v32367/m4611 v39134/m4623 v32587/m4635 v33412/m4646 v39134/m4661 v39901/m4676"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 58) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 23, Row035From000Claim (indexAfter (n := 58) 35 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row035From000Test (indexAfter (n := 58) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 58, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 58) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block024.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block024 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block024



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block024.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block024.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block024.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block024.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block024.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block024.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block024.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block024.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block024
end
end
