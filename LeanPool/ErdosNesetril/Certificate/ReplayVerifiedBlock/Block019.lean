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
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P004
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block018Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock019.B0004

/-! Check gluing witnesses and assemble the verified table for block 019. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock019.B0000 -/
section
/- ENReplay.Batches.GluingBlock019.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows000From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v00490;v01330;v00514;v01351\
      \x3bv00018;v00216;v00162;v00997;v00052;v00181;v00181;v01039;v00184;v01018;v00251;v01052;\
      v00399;v01832;v00329;v01864;v00329;v01864;v01848;v00423"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v00490/m21;v01330/m345;v00514/m22;v01351/m345;v00018/m0;v00216/m12;v00162/m8;v\
      00997/m245;v00052/m0;v00181/m12;v00181/m8;v01039/m246;v00184/m9;v01018/m245;v00251/m12;v\
      01052/m245;v00399/m14;v01832/m247;v00329/m14;v01864/m247;v00329/m15;v01864/m248;v01848/m\
      247;v00423/m14"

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
    3;v00489;v00610;v00575;v00540;v00658;v00634;v00514;v01351;v00490;v01330;v00052;v00181;v00181;v\
    01039;v00018;v00162;v00216;v00997;v00251;v01052;v00184;v01018;v00329;v01864;v00270;v01954;v003\
    05;v01975;v01917;v00364"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m\
      1;v00215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v\
      00017/m1;v00161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v0\
      0470/m20;v00513/m21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v0\
      0514/m21;v01351/m346;v00490/m22;v01330/m346;v00052/m0;v00181/m12;v00181/m8;v01039/m246;v\
      00018/m1;v00162/m12;v00216/m8;v00997/m246;v00251/m8;v01052/m246;v00184/m13;v01018/m246;v\
      00329/m14;v01864/m247;v00270/m14;v01954/m247;v00305/m14;v01975/m247;v01917/m247;v00364/m\
      14"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows000From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v00491;v01345;v00515;v01366;v00032;v00236;v00170;v01003;\
    v00060;v00201;v00201;v01043;v00193;v01024;v00259;v01058;v00412;v01839;v00349;v01874;v00349;v01\
    874;v01855;v00436"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/\
      m8;v00190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;\
      v00200/m12;v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;\
      v00490/m21;v00514/m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v00491/m21;\
      v01345/m345;v00515/m22;v01366/m345;v00032/m0;v00236/m12;v00170/m9;v01003/m245;v00060/m0;\
      v00201/m12;v00201/m8;v01043/m246;v00193/m9;v01024/m245;v00259/m13;v01058/m245;v00412/m14\
      \x3bv01839/m247;v00349/m14;v01874/m247;v00349/m15;v01874/m248;v01855/m247;v00436/m14"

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
      1 v01791;v01462 v01759;v01578 v01807;v01599 v01819;v01345 v01733;v04086 v04336 v07257 v0\
      7801;v01366 v01745;v04092 v04342 v07263 v07808;v00120;v00805 v01373;v00750 v01273;v0469\
      4 v07011 v07037 v09758;v00147;v00768 v01310;v00768 v01310;v04701 v07017 v07017 v09765;v0\
      0787 v01331;v04713 v07031 v07050 v09785;v00842 v01389;v04720 v07024 v07064 v09774;v0094\
      4 v01621;v04751 v07129 v07246 v09904;v00907 v01558;v04757 v07135 v07226 v09911;v00907 v0\
      1484;v04757 v07103 v07226 v09813;v04770 v07149 v07257 v09939;v00972 v01637"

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
      819/m76;v01345/m55 v01733/m1647;v04086/m1154 v04336/m1166 v07257/m1179 v07801/m1186;v013\
      66/m55 v01745/m1649;v04092/m1154 v04342/m1166 v07263/m1179 v07808/m1186;v00120/m3;v00805\
      /m49 v01373/m67;v00750/m44 v01273/m63;v04694/m1651 v07011/m1655 v07037/m1659 v09758/m166\
      5;v00147/m2;v00768/m49 v01310/m67;v00768/m43 v01310/m63;v04701/m1652 v07017/m1655 v07017\
      /m1659 v09765/m1665;v00787/m44 v01331/m63;v04713/m1651 v07031/m1655 v07050/m1659 v09785/\
      m1665;v00842/m49 v01389/m67;v04720/m1651 v07024/m1655 v07064/m1659 v09774/m1665;v00944/m\
      51 v01621/m69;v04751/m1653 v07129/m1657 v07246/m1661 v09904/m1669;v00907/m51 v01558/m69;\
      v04757/m1653 v07135/m1657 v07226/m1661 v09911/m1669;v00907/m52 v01484/m69;v04757/m1654 v\
      07103/m1657 v07226/m1662 v09813/m1669;v04770/m1653 v07149/m1657 v07257/m1661 v09939/m166\
      9;v00972/m51 v01637/m69"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows000From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v00515;v01366;v00491;v01345;v00060;v00201;v00201;v0\
      1043;v00032;v00170;v00236;v01003;v00259;v01058;v00193;v01024;v00349;v01874;v00290;v01964\
      \x3bv00318;v01982;v01927;v00384"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v00515/m21;v01366/m346;v00491\
      /m22;v01345/m346;v00060/m0;v00201/m12;v00201/m8;v01043/m246;v00032/m1;v00170/m13;v00236/\
      m8;v01003/m246;v00259/m9;v01058/m246;v00193/m13;v01024/m246;v00349/m14;v01874/m247;v0029\
      0/m14;v01964/m247;v00318/m14;v01982/m247;v01927/m247;v00384/m14"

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
    ";;;;;v00726 v00941;v00737 v00904;v00141;v00765 v01309;v00114;v00802 v01372;v00839 v01388;\
      v00904 v01557;v00941 v01620;v00904 v01483;v00969 v01636;v00141;v00765 v01309;v00119;v007\
      49 v01272;v00786 v01330;v00904 v01557;v00876 v01520;v00892 v01462;v00925 v01578;v01293 v\
      01710;v01272 v01694;v01351 v01738;v01330 v01726;v01541 v01791;v01520 v01775;v01462 v0175\
      9;v01599 v01819;v01578 v01807;v01366 v01745;v04092 v04342 v07263 v07808;v01345 v01733;v0\
      4086 v04336 v07257 v07801;v00147;v00768 v01310;v00768 v01310;v04701 v07017 v07017 v09765\
      \x3bv00120;v00750 v01273;v00805 v01373;v04694 v07037 v07011 v09758;v00842 v01389;v04720 \
      v07064 v07024 v09774;v00787 v01331;v04713 v07050 v07031 v09785;v00907 v01558;v04757 v071\
      35 v07226 v09911;v00877 v01521;v04782 v07155 v07215 v09946;v00893 v01463;v04789 v07109 v\
      07221 v09820;v04802 v07182 v07233 v09974;v00926 v01579"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m\
      6;v00802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m6\
      5;v00904/m47 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;\
      v00749/m49 v01272/m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;\
      v00892/m51 v01462/m69;v00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;\
      v01351/m56 v01738/m73;v01330/m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;\
      v01462/m58 v01759/m78;v01599/m58 v01819/m78;v01578/m58 v01807/m78;v01366/m56 v01745/m164\
      7;v04092/m1156 v04342/m1168 v07263/m1181 v07808/m1187;v01345/m56 v01733/m1649;v04086/m11\
      56 v04336/m1168 v07257/m1181 v07801/m1187;v00147/m2;v00768/m49 v01310/m67;v00768/m43 v01\
      310/m63;v04701/m1652 v07017/m1655 v07017/m1659 v09765/m1665;v00120/m6;v00750/m50 v01273/\
      m67;v00805/m43 v01373/m63;v04694/m1652 v07037/m1655 v07011/m1659 v09758/m1666;v00842/m4\
      3 v01389/m63;v04720/m1652 v07064/m1655 v07024/m1659 v09774/m1666;v00787/m50 v01331/m67;v\
      04713/m1652 v07050/m1655 v07031/m1659 v09785/m1666;v00907/m51 v01558/m69;v04757/m1653 v0\
      7135/m1657 v07226/m1661 v09911/m1669;v00877/m53 v01521/m69;v04782/m1653 v07155/m1657 v07\
      215/m1661 v09946/m1669;v00893/m53 v01463/m69;v04789/m1653 v07109/m1657 v07221/m1661 v098\
      20/m1669;v04802/m1653 v07182/m1657 v07233/m1661 v09974/m1669;v00926/m53 v01579/m69"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows000From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541;v009\
    57 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;v00839 v01351;\
    v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v01309 v01710;v01388 v01\
    738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v01819;v01636 v01819;v0140\
    3 v01745;v04109 v04342 v07233 v07736;v01403 v01745;v04109 v04342 v07233 v07736;v00142;v00824 v\
    01310;v00766 v01294;v04706 v07017 v07044 v09747;v00142;v00766 v01294;v00824 v01310;v04706 v070\
    44 v07017 v09747;v00840 v01352;v04732 v07064 v07057 v09754;v00840 v01352;v04732 v07057 v07064 \
    v09754;v00958 v01558;v04764 v07135 v07252 v09862;v00905 v01542;v04795 v07162 v07226 v09869;v00\
    905 v01463;v04795 v07109 v07226 v09806;v04822 v07182 v07263 v09897;v00970 v01600"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m64;v0\
    0839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m66;v00969/m\
    46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67;v00839/m50 v0135\
    1/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/m70;v00969/m53 v01599/m70;\
    v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/m74;v01388/m56 v01738/m75;v01557\
    /m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/m79;v01636/m57 v01819/m79;v01636/m58 v\
    01819/m80;v01403/m55 v01745/m1648;v04109/m1154 v04342/m1169 v07233/m1179 v07736/m1186;v01403/m\
    56 v01745/m1650;v04109/m1156 v04342/m1170 v07233/m1181 v07736/m1187;v00142/m5;v00824/m50 v0131\
    0/m68;v00766/m44 v01294/m63;v04706/m1651 v07017/m1656 v07044/m1659 v09747/m1665;v00142/m7;v007\
    66/m50 v01294/m67;v00824/m44 v01310/m64;v04706/m1652 v07044/m1655 v07017/m1660 v09747/m1666;v0\
    0840/m44 v01352/m64;v04732/m1651 v07064/m1656 v07057/m1660 v09754/m1667;v00840/m50 v01352/m68;\
    v04732/m1652 v07057/m1656 v07064/m1660 v09754/m1668;v00958/m53 v01558/m70;v04764/m1653 v07135/\
    m1658 v07252/m1661 v09862/m1669;v00905/m53 v01542/m69;v04795/m1653 v07162/m1657 v07226/m1663 v\
    09869/m1669;v00905/m54 v01463/m70;v04795/m1654 v07109/m1658 v07226/m1664 v09806/m1669;v04822/m\
    1653 v07182/m1658 v07263/m1663 v09897/m1669;v00970/m53 v01600/m70"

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
      0544;v00638;v00659;v00503;v01336;v00519;v01357;v00022;v00217;v00168;v01012;v00053;v00182\
      \x3bv00191;v01046;v00203;v01033;v00252;v01067;v00400;v01843;v00330;v01879;v00330;v01879;\
      v01859;v00424"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v00503/m21;v01336/m345;v00519/m22;v01357/m345;v00022/m0;v00217/m12;v00168/m8;v0\
    1012/m245;v00053/m1;v00182/m12;v00191/m8;v01046/m246;v00203/m9;v01033/m245;v00252/m12;v01067/m\
    245;v00400/m14;v01843/m247;v00330/m14;v01879/m247;v00330/m15;v01879/m248;v01859/m247;v00424/m1\
    4"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows008From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v011\
      20 v02049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v\
      02620;v01864 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v0256\
      5;v01351 v02662;v02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v0\
      1296 v02568;v04994 v06228 v09747 v10293;v01357 v02665;v05008 v06242 v09754 v10300;v00168\
      \x3bv01012 v02516;v00753 v01833;v03897 v05409 v06051 v09534;v00191;v01046 v02527;v00790 \
      v01849;v03910 v05442 v05987 v09567;v00771 v01865;v03903 v05421 v06037 v09541;v01067 v025\
      46;v03916 v05428 v06012 v09560;v01843 v02623;v04492 v06207 v12319 v12545;v01879 v02644;v\
      04503 v06249 v12292 v12549;v01879 v02568;v04503 v06228 v12292 v12521;v04497 v06221 v1229\
      2 v12549;v01896 v02678"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v01296/m144 v02568/m180;v04994/m1202 v06228/m1210 v09747/m1686 v1029\
    3/m1238;v01357/m143 v02665/m180;v05008/m1202 v06242/m1210 v09754/m1224 v10300/m1238;v00168/m8;\
    v01012/m130 v02516/m166;v00753/m122 v01833/m155;v03897/m1672 v05409/m1680 v06051/m1687 v09534/\
    m1701;v00191/m8;v01046/m131 v02527/m167;v00790/m122 v01849/m155;v03910/m1672 v05442/m1680 v059\
    87/m1687 v09567/m1701;v00771/m123 v01865/m156;v03903/m1673 v05421/m1680 v06037/m1688 v09541/m1\
    701;v01067/m130 v02546/m1671;v03916/m1672 v05428/m1680 v06012/m1687 v09560/m1701;v01843/m134 v\
    02623/m175;v04492/m1675 v06207/m1684 v12319/m1693 v12545/m1703;v01879/m134 v02644/m175;v04503/\
    m1675 v06249/m1684 v12292/m1691 v12549/m1703;v01879/m135 v02568/m175;v04503/m1677 v06228/m168\
    4 v12292/m1692 v12521/m1703;v04497/m1676 v06221/m1684 v12292/m1694 v12549/m1705;v01896/m134 v0\
    2678/m175"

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
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v005\
    21;v01354;v00496;v01333;v00053;v00182;v00191;v01046;v00019;v00163;v00226;v01007;v00257;v01062;\
    v00187;v01028;v00330;v01879;v00271;v01969;v00306;v01986;v01932;v00365"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052/m0;v\
    00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m14;v00490/m\
    17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m24;v00635/m24;v00\
    521/m20;v01354/m346;v00496/m22;v01333/m346;v00053/m1;v00182/m12;v00191/m8;v01046/m246;v00019/m\
    1;v00163/m12;v00226/m8;v01007/m246;v00257/m8;v01062/m246;v00187/m13;v01028/m246;v00330/m14;v01\
    879/m247;v00271/m14;v01969/m247;v00306/m14;v01986/m247;v01932/m247;v00365/m14"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows008From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v0\
      2165;v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717\
      \x3bv01975 v02586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;\
      v02107 v03034;v02239 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v01354 v02610;v050\
      26 v06270 v09781 v10340;v01433 v02702;v05037 v06284 v09785 v10347;v00191;v01046 v02527;v\
      00790 v01849;v03910 v05442 v05987 v09567;v00226;v01007 v02514;v00864 v01902;v03949 v0547\
      8 v05968 v09600;v00845 v01918;v03935 v05459 v05980 v09593;v01028 v02530;v03955 v05471 v0\
      5974 v09607;v01879 v02644;v04503 v06249 v12292 v12549;v01969 v02720;v04538 v06396 v1228\
      6 v12566;v01986 v02589;v04544 v06354 v12298 v12528;v04525 v06326 v12309 v12582;v02006 v0\
      2741"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v01354\
    /m144 v02610/m180;v05026/m1202 v06270/m1210 v09781/m1223 v10340/m1237;v01433/m144 v02702/m179;\
    v05037/m1201 v06284/m1210 v09785/m1223 v10347/m1237;v00191/m8;v01046/m131 v02527/m167;v00790/m\
    122 v01849/m155;v03910/m1672 v05442/m1680 v05987/m1687 v09567/m1701;v00226/m8;v01007/m131 v025\
    14/m167;v00864/m122 v01902/m155;v03949/m1672 v05478/m1681 v05968/m1687 v09600/m1700;v00845/m12\
    3 v01918/m156;v03935/m1673 v05459/m1681 v05980/m1688 v09593/m1701;v01028/m131 v02530/m170;v039\
    55/m1672 v05471/m1681 v05974/m1687 v09607/m1700;v01879/m134 v02644/m175;v04503/m1675 v06249/m1\
    684 v12292/m1691 v12549/m1703;v01969/m134 v02720/m175;v04538/m1675 v06396/m1684 v12286/m1691 v\
    12566/m1703;v01986/m134 v02589/m175;v04544/m1675 v06354/m1684 v12298/m1691 v12528/m1703;v04525\
    /m1676 v06326/m1684 v12309/m1694 v12582/m1703;v02006/m134 v02741/m175"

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
    65 v02903;v02065 v02882;v02181 v02979;v01312 v02589;v05019 v06354 v09765 v10387;v01391 v02681;\
    v05055 v06389 v09774 v10392;v00203;v01033 v02535;v00771 v01865;v03903 v05416 v06037 v09513;v00\
    257;v01062 v02542;v00845 v01918;v03935 v05435 v05980 v09527;v00827 v01976;v03929 v05421 v0603\
    1 v09520;v01101 v02546;v03942 v05428 v06005 v09527;v01859 v02699;v04497 v06214 v12292 v12521;v\
    01932 v02754;v04525 v06291 v12309 v12538;v01932 v02610;v04525 v06270 v12309 v12535;v04520 v062\
    63 v12298 v12528;v01949 v02757"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v01312/m144 v02589/m180;v050\
    19/m1202 v06354/m1210 v09765/m1225 v10387/m1238;v01391/m144 v02681/m179;v05055/m1202 v06389/m1\
    210 v09774/m1225 v10392/m1237;v00203/m9;v01033/m130 v02535/m171;v00771/m122 v01865/m155;v03903\
    /m1672 v05416/m1681 v06037/m1687 v09513/m1701;v00257/m8;v01062/m131 v02542/m168;v00845/m122 v0\
    1918/m155;v03935/m1672 v05435/m1681 v05980/m1687 v09527/m1700;v00827/m122 v01976/m155;v03929/m\
    1672 v05421/m1681 v06031/m1687 v09520/m1701;v01101/m131 v02546/m172;v03942/m1672 v05428/m1681 \
    v06005/m1687 v09527/m1701;v01859/m134 v02699/m175;v04497/m1675 v06214/m1684 v12292/m1693 v1252\
    1/m1705;v01932/m134 v02754/m175;v04525/m1675 v06291/m1684 v12309/m1693 v12538/m1704;v01932/m13\
    5 v02610/m175;v04525/m1677 v06270/m1684 v12309/m1695 v12535/m1703;v04520/m1675 v06263/m1684 v1\
    2298/m1693 v12528/m1705;v01949/m134 v02757/m176"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock019.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows008From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v02575 v03157;v05518 v06682 v09890 v10516;v02614 v03191;v05532 v06696 \
    v09897 v10523;v00280;v01960 v02718;v01108 v02029;v05066 v08227 v08616 v09981;v00339;v01870 v02\
    642;v01142 v02066;v05087 v08253 v08556 v09995;v01144 v02108;v05080 v08239 v08623 v09988;v0192\
    3 v02752;v05094 v08267 v08582 v10002;v02427 v02927;v06069 v08656 v12372 v12671;v02440 v02946;v\
    06087 v08691 v12341 v12678;v02440 v02822;v06087 v08677 v12341 v12600;v06081 v08670 v12395 v127\
    03;v02484 v02982"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v02575/m146 v03157/m183;v05518/m1203 v06682/m1211 \
    v09890/m1226 v10516/m1239;v02614/m146 v03191/m181;v05532/m1203 v06696/m1211 v09897/m1226 v1052\
    3/m1239;v00280/m10;v01960/m132 v02718/m173;v01108/m124 v02029/m157;v05066/m1674 v08227/m1682 v\
    08616/m1689 v09981/m1702;v00339/m10;v01870/m132 v02642/m173;v01142/m124 v02066/m157;v05087/m16\
    74 v08253/m1682 v08556/m1689 v09995/m1702;v01144/m125 v02108/m157;v05080/m1674 v08239/m1682 v0\
    8623/m1689 v09988/m1702;v01923/m132 v02752/m173;v05094/m1674 v08267/m1682 v08582/m1689 v10002/\
    m1702;v02427/m136 v02927/m177;v06069/m1678 v08656/m1685 v12372/m1696 v12671/m1706;v02440/m138 \
    v02946/m178;v06087/m1678 v08691/m1685 v12341/m1696 v12678/m1706;v02440/m139 v02822/m177;v06087\
    /m1679 v08677/m1685 v12341/m1697 v12600/m1706;v06081/m1678 v08670/m1685 v12395/m1696 v12703/m1\
    706;v02484/m136 v02982/m177"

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
      \x3bv02958 v03422;v03000 v03480;v02669 v03186;v05560 v06722 v09932 v10565;v02711 v03241;\
      v05574 v06729 v09939 v10572;v00339;v01870 v02642;v01142 v02066;v05087 v08253 v08556 v099\
      95;v00403;v01835 v02621;v01239 v02150;v05171 v08313 v08538 v10030;v01260 v02182;v05150 v\
      08284 v08563 v10016;v01851 v02697;v05178 v08325 v08544 v10037;v02440 v02946;v06087 v0869\
      1 v12341 v12678;v02423 v02925;v06162 v08866 v12335 v12710;v02452 v02843;v06169 v08817 v1\
      2348 v12607;v06143 v08782 v12365 v12728;v02464 v03001"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v003\
      29/m10;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m17\
      3;v02436/m138 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v0\
      3000/m178;v02565/m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696\
      /m145 v03234/m181;v02819/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m18\
      6;v02958/m149 v03422/m188;v03000/m149 v03480/m186;v02669/m146 v03186/m183;v05560/m1203 v\
      06722/m1211 v09932/m1226 v10565/m1239;v02711/m145 v03241/m183;v05574/m1203 v06729/m1211 \
      v09939/m1226 v10572/m1239;v00339/m10;v01870/m132 v02642/m173;v01142/m124 v02066/m157;v05\
      087/m1674 v08253/m1682 v08556/m1689 v09995/m1702;v00403/m11;v01835/m133 v02621/m173;v012\
      39/m124 v02150/m157;v05171/m1674 v08313/m1682 v08538/m1689 v10030/m1702;v01260/m124 v021\
      82/m157;v05150/m1674 v08284/m1682 v08563/m1689 v10016/m1702;v01851/m133 v02697/m173;v051\
      78/m1674 v08325/m1682 v08544/m1689 v10037/m1702;v02440/m138 v02946/m178;v06087/m1678 v08\
      691/m1685 v12341/m1696 v12678/m1706;v02423/m140 v02925/m178;v06162/m1678 v08866/m1685 v1\
      2335/m1696 v12710/m1706;v02452/m140 v02843/m177;v06169/m1678 v08817/m1685 v12348/m1696 v\
      12607/m1706;v06143/m1678 v08782/m1685 v12365/m1696 v12728/m1706;v02464/m140 v03001/m178"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows008From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v0191\
      7 v02607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v0\
      3126;v02675 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409\
      \x3bv02979 v03422;v02685 v03170;v05595 v06689 v09841 v10460;v02766 v03191;v05609 v06696 \
      v09848 v10467;v00309;v01978 v02587;v01121 v02050;v05101 v08246 v08630 v09876;v00333;v018\
      67 v02566;v01184 v02066;v05185 v08301 v08556 v09890;v01218 v02129;v05164 v08279 v08636 v\
      09883;v01920 v02608;v05199 v08308 v08582 v09897;v02450 v02841;v06094 v08684 v12378 v1265\
      0;v02437 v02820;v06175 v08845 v12341 v12657;v02437 v02807;v06175 v08810 v12341 v12593;v0\
      6150 v08775 v12401 v12664;v02478 v02904"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v02586/m1\
    73;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m178;v02436/m\
    140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v03110/m181;v02641\
    /m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v02840/m149 v03356/m186;v029\
    45/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m187;v02979/m150 v03422/m187;v0\
    2685/m146 v03170/m183;v05595/m1203 v06689/m1212 v09841/m1226 v10460/m1239;v02766/m145 v03191/m\
    182;v05609/m1203 v06696/m1212 v09848/m1226 v10467/m1239;v00309/m11;v01978/m133 v02587/m173;v01\
    121/m124 v02050/m157;v05101/m1674 v08246/m1682 v08630/m1689 v09876/m1702;v00333/m11;v01867/m13\
    3 v02566/m173;v01184/m124 v02066/m158;v05185/m1674 v08301/m1682 v08556/m1690 v09890/m1702;v012\
    18/m124 v02129/m158;v05164/m1674 v08279/m1682 v08636/m1690 v09883/m1702;v01920/m133 v02608/m17\
    3;v05199/m1674 v08308/m1682 v08582/m1690 v09897/m1702;v02450/m141 v02841/m178;v06094/m1678 v08\
    684/m1685 v12378/m1696 v12650/m1706;v02437/m141 v02820/m178;v06175/m1678 v08845/m1685 v12341/m\
    1698 v12657/m1706;v02437/m142 v02807/m178;v06175/m1679 v08810/m1685 v12341/m1699 v12593/m1706;\
    v06150/m1678 v08775/m1685 v12401/m1698 v12664/m1707;v02478/m141 v02904/m178"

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
      2;v02651 v03207;v05651 v06786 v09995 v10670;v02761 v03253;v05672 v06799 v10002 v10677;v0\
      0374;v01997 v02739;v01123 v02087;v05073 v08234 v08602 v09827;v00427;v01888 v02676;v0122\
      0 v02166;v05122 v08260 v08550 v09841;v01186 v02219;v05115 v08239 v08609 v09834;v01941 v0\
      2752;v05129 v08267 v08576 v09848;v02468 v03003;v06075 v08663 v12389 v12614;v02480 v02980\
      \x3bv06118 v08740 v12359 v12632;v02480 v02906;v06118 v08726 v12359 v12628;v06112 v08719 \
      v12428 v12621;v02506 v03077"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v02651/m146 v03207/m183;v\
    05651/m1203 v06786/m1211 v09995/m1226 v10670/m1239;v02761/m146 v03253/m183;v05672/m1203 v06799\
    /m1211 v10002/m1226 v10677/m1239;v00374/m10;v01997/m132 v02739/m173;v01123/m125 v02087/m157;v0\
    5073/m1674 v08234/m1682 v08602/m1689 v09827/m1702;v00427/m11;v01888/m133 v02676/m173;v01220/m1\
    25 v02166/m157;v05122/m1674 v08260/m1683 v08550/m1689 v09841/m1702;v01186/m125 v02219/m157;v05\
    115/m1674 v08239/m1683 v08609/m1689 v09834/m1702;v01941/m133 v02752/m174;v05129/m1674 v08267/m\
    1683 v08576/m1689 v09848/m1702;v02468/m136 v03003/m177;v06075/m1678 v08663/m1685 v12389/m1696 \
    v12614/m1707;v02480/m140 v02980/m178;v06118/m1678 v08740/m1685 v12359/m1696 v12632/m1707;v0248\
    0/m1670 v02906/m177;v06118/m1679 v08726/m1685 v12359/m1697 v12628/m1706;v06112/m1678 v08719/m1\
    685 v12428/m1696 v12621/m1707;v02506/m141 v03077/m178"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows016From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v00496;v01333;v00521;v01354;v00019;v00226;v001\
    63;v01007;v00053;v00191;v00182;v01046;v00187;v01028;v00257;v01062;v00403;v01835;v00339;v01870;\
    v00333;v01867;v01851;v00427"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m1\
      4;v00332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m2\
      3;v00541/m23;v00635/m23;v00659/m23;v00496/m21;v01333/m345;v00521/m19;v01354/m345;v00019/\
      m0;v00226/m12;v00163/m8;v01007/m245;v00053/m0;v00191/m12;v00182/m8;v01046/m245;v00187/m9\
      \x3bv01028/m245;v00257/m12;v01062/m245;v00403/m15;v01835/m248;v00339/m14;v01870/m247;v00\
      333/m15;v01867/m248;v01851/m248;v00427/m15"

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
    ";;;;;;;;;;;;;;;;;v00860 v01901;v00190;v00786 v01848;v00839 v01917;v01238 v02149;v01141 v02065;\
    v01183 v02065;v01217 v02165;v01409 v02772;v01330 v02696;v01430 v02696;v01351 v02607;v02239 v03\
    055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v01433 v02702;v05037 v06284 v0978\
    5 v10347;v01354 v02610;v05026 v06270 v09781 v10340;v00226;v00864 v01902;v01007 v02514;v03949 v\
    05968 v05478 v09600;v00191;v00790 v01849;v01046 v02527;v03910 v05987 v05442 v09567;v01028 v025\
    30;v03955 v05974 v05471 v09607;v00845 v01918;v03935 v05980 v05459 v09593;v01239 v02150;v05171 \
    v08538 v09534 v12796;v01142 v02066;v05087 v08556 v09513 v12759;v01184 v02066;v05185 v08556 v09\
    541 v12759;v05178 v08544 v09567 v12806;v01220 v02166"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v01433/m260 v02702/m290;v05037/m1252 v06284/m1272 v09785/m\
    1281 v10347/m1291;v01354/m260 v02610/m291;v05026/m1253 v06270/m1272 v09781/m1281 v10340/m1291;\
    v00226/m12;v00864/m253 v01902/m281;v01007/m245 v02514/m271;v03949/m1708 v05968/m1714 v05478/m1\
    727 v09600/m1732;v00191/m12;v00790/m253 v01849/m281;v01046/m245 v02527/m271;v03910/m1708 v0598\
    7/m1714 v05442/m1726 v09567/m1733;v01028/m245 v02530/m272;v03955/m1708 v05974/m1714 v05471/m17\
    27 v09607/m1733;v00845/m254 v01918/m282;v03935/m1709 v05980/m1715 v05459/m1727 v09593/m1733;v0\
    1239/m255 v02150/m283;v05171/m1711 v08538/m1718 v09534/m1729 v12796/m1735;v01142/m255 v02066/m\
    283;v05087/m1711 v08556/m1718 v09513/m1729 v12759/m1735;v01184/m255 v02066/m284;v05185/m1711 v\
    08556/m1719 v09541/m1729 v12759/m1736;v05178/m1711 v08544/m1718 v09567/m1729 v12806/m1735;v012\
    20/m256 v02166/m283"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows016From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v00519;v01357;v00503;v01336;v00053;v00191;v0018\
      2;v01046;v00022;v00168;v00217;v01012;v00252;v01067;v00203;v01033;v00339;v01870;v00280;v0\
      1960;v00309;v01978;v01923;v00374"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373\
      /m14;v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v0065\
      9/m25;v00638/m24;v00519/m21;v01357/m346;v00503/m22;v01336/m346;v00053/m0;v00191/m12;v001\
      82/m8;v01046/m245;v00022/m1;v00168/m12;v00217/m8;v01012/m246;v00252/m8;v01067/m246;v0020\
      3/m13;v01033/m246;v00339/m14;v01870/m247;v00280/m14;v01960/m247;v00309/m15;v01978/m248;v\
      01923/m247;v00374/m14"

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
    ";;;;;;;;;;;;;;;;;;;v00749 v01832;v00765 v01864;v01141 v02065;v01107 v02028;v01120 v02049;\
      v01120 v02086;v01330 v02696;v01272 v02620;v01351 v02662;v01293 v02565;v02107 v03034;v020\
      28 v03021;v02086 v02861;v02128 v02958;v02049 v02861;v01357 v02665;v05008 v06242 v09754 v\
      10300;v01296 v02568;v04994 v06228 v09747 v10293;v00191;v00790 v01849;v01046 v02527;v0391\
      0 v05987 v05442 v09567;v00168;v00753 v01833;v01012 v02516;v03897 v06051 v05409 v09534;v0\
      1067 v02546;v03916 v06012 v05428 v09560;v00771 v01865;v03903 v06037 v05421 v09541;v0114\
      2 v02066;v05087 v08556 v09513 v12759;v01108 v02029;v05066 v08616 v09508 v12746;v01121 v0\
      2050;v05101 v08630 v09520 v12753;v05094 v08582 v09527 v12773;v01123 v02087"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v01357/m259 v02665/m291;v05008/m1253 v06242/m1272 v09754/m128\
      2 v10300/m1292;v01296/m260 v02568/m291;v04994/m1253 v06228/m1272 v09747/m1725 v10293/m12\
      92;v00191/m12;v00790/m253 v01849/m281;v01046/m245 v02527/m271;v03910/m1708 v05987/m1714 \
      v05442/m1726 v09567/m1733;v00168/m12;v00753/m253 v01833/m281;v01012/m246 v02516/m821;v03\
      897/m1708 v06051/m1714 v05409/m1726 v09534/m1733;v01067/m246 v02546/m823;v03916/m1708 v0\
      6012/m1714 v05428/m1726 v09560/m1733;v00771/m254 v01865/m282;v03903/m1709 v06037/m1715 v\
      05421/m1726 v09541/m1733;v01142/m255 v02066/m283;v05087/m1711 v08556/m1718 v09513/m1729 \
      v12759/m1735;v01108/m255 v02029/m283;v05066/m1711 v08616/m1718 v09508/m1729 v12746/m1735\
      \x3bv01121/m255 v02050/m283;v05101/m1711 v08630/m1718 v09520/m1729 v12753/m1735;v05094/m\
      1711 v08582/m1718 v09527/m1730 v12773/m1735;v01123/m256 v02087/m283"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows016From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218;v013\
    88 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;v02165 v02903;\
    v02181 v02979;v02065 v02882;v01391 v02681;v05055 v06389 v09774 v10392;v01312 v02589;v05019 v06\
    354 v09765 v10387;v00257;v00845 v01918;v01062 v02542;v03935 v05980 v05435 v09527;v00203;v0077\
    1 v01865;v01033 v02535;v03903 v06037 v05416 v09513;v01101 v02546;v03942 v06005 v05428 v09527;v\
    00827 v01976;v03929 v06031 v05421 v09520;v01260 v02182;v05150 v08563 v09548 v12766;v01144 v021\
    08;v05080 v08623 v09513 v12780;v01218 v02129;v05164 v08636 v09553 v12785;v05157 v08589 v09560 \
    v12773;v01186 v02219"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m283;v0\
    1217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v02641/m291;\
    v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v02065/m263 v03034/m29\
    6;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m296;v01391/m260 v02681/m\
    290;v05055/m1253 v06389/m1272 v09774/m1283 v10392/m1291;v01312/m260 v02589/m291;v05019/m1253 v\
    06354/m1272 v09765/m1283 v10387/m1292;v00257/m12;v00845/m253 v01918/m281;v01062/m245 v02542/m8\
    22;v03935/m1708 v05980/m1714 v05435/m1727 v09527/m1732;v00203/m13;v00771/m253 v01865/m281;v010\
    33/m246 v02535/m275;v03903/m1708 v06037/m1714 v05416/m1727 v09513/m1733;v01101/m245 v02546/m27\
    4;v03942/m1708 v06005/m1714 v05428/m1727 v09527/m1733;v00827/m253 v01976/m281;v03929/m1708 v06\
    031/m1714 v05421/m1727 v09520/m1733;v01260/m255 v02182/m283;v05150/m1711 v08563/m1718 v09548/m\
    1729 v12766/m1737;v01144/m256 v02108/m283;v05080/m1711 v08623/m1718 v09513/m1730 v12780/m1737;\
    v01218/m255 v02129/m284;v05164/m1711 v08636/m1719 v09553/m1730 v12785/m1737;v05157/m1711 v0858\
    9/m1718 v09560/m1730 v12773/m1737;v01186/m256 v02219/m283"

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
      3000 v03480;v02958 v03422;v02711 v03241;v05574 v06729 v09939 v10572;v02669 v03186;v0556\
      0 v06722 v09932 v10565;v00403;v01239 v02150;v01835 v02621;v05171 v08538 v08313 v10030;v0\
      0339;v01142 v02066;v01870 v02642;v05087 v08556 v08253 v09995;v01851 v02697;v05178 v0854\
      4 v08325 v10037;v01260 v02182;v05150 v08563 v08284 v10016;v01621 v02362;v07129 v11943 v0\
      9904 v13105;v01484 v02309;v07103 v11953 v09813 v13068;v01558 v02309;v07135 v11953 v0991\
      1 v13068;v07149 v11948 v09939 v13115;v01637 v02373"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v02711/m261 v03241/m\
      294;v05574/m1254 v06729/m1273 v09939/m1284 v10572/m1293;v02669/m262 v03186/m294;v05560/m\
      1254 v06722/m1273 v09932/m1284 v10565/m1293;v00403/m15;v01239/m820 v02150/m825;v01835/m2\
      48 v02621/m276;v05171/m1710 v08538/m1716 v08313/m1728 v10030/m1734;v00339/m14;v01142/m82\
      0 v02066/m825;v01870/m247 v02642/m276;v05087/m1710 v08556/m1716 v08253/m1728 v09995/m173\
      4;v01851/m248 v02697/m276;v05178/m1710 v08544/m1716 v08325/m1728 v10037/m1734;v01260/m82\
      0 v02182/m825;v05150/m1710 v08563/m1716 v08284/m1728 v10016/m1734;v01621/m257 v02362/m28\
      5;v07129/m1712 v11943/m1720 v09904/m1731 v13105/m1738;v01484/m257 v02309/m285;v07103/m17\
      12 v11953/m1720 v09813/m1731 v13068/m1738;v01558/m258 v02309/m288;v07135/m1713 v11953/m1\
      723 v09911/m1731 v13068/m1739;v07149/m1712 v11948/m1720 v09939/m1731 v13115/m1738;v01637\
      /m258 v02373/m286"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows016From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v02614 v03191;v05532 v06696 v09897 v10523;v02575 v03157;v05518 v06682 v09890 v10516;v00339;v\
    01142 v02066;v01870 v02642;v05087 v08556 v08253 v09995;v00280;v01108 v02029;v01960 v02718;v050\
    66 v08616 v08227 v09981;v01923 v02752;v05094 v08582 v08267 v10002;v01144 v02108;v05080 v08623 \
    v08239 v09988;v01484 v02309;v07103 v11953 v09813 v13068;v01447 v02277;v07097 v11982 v09799 v13\
    055;v01463 v02293;v07109 v11988 v09820 v13062;v07123 v11970 v09848 v13082;v01500 v02325"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v02614/m262 v03191/m292;v05532/m1254 v06696/m1273 v09897/m1284 v10\
    523/m1293;v02575/m262 v03157/m294;v05518/m1254 v06682/m1273 v09890/m1284 v10516/m1293;v00339/m\
    14;v01142/m820 v02066/m825;v01870/m247 v02642/m276;v05087/m1710 v08556/m1716 v08253/m1728 v099\
    95/m1734;v00280/m14;v01108/m820 v02029/m825;v01960/m247 v02718/m276;v05066/m1710 v08616/m1716 \
    v08227/m1728 v09981/m1734;v01923/m247 v02752/m276;v05094/m1710 v08582/m1716 v08267/m1728 v1000\
    2/m1734;v01144/m862 v02108/m825;v05080/m1710 v08623/m1716 v08239/m1728 v09988/m1734;v01484/m25\
    7 v02309/m285;v07103/m1712 v11953/m1720 v09813/m1731 v13068/m1738;v01447/m257 v02277/m285;v070\
    97/m1712 v11982/m1720 v09799/m1731 v13055/m1738;v01463/m258 v02293/m286;v07109/m1713 v11988/m1\
    721 v09820/m1731 v13062/m1738;v07123/m1712 v11970/m1720 v09848/m1731 v13082/m1738;v01500/m258 \
    v02325/m286"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v02641 v03126;v02586 v03110;v02751 v03\
      176;v02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;\
      v02766 v03191;v05609 v06696 v09848 v10467;v02685 v03170;v05595 v06689 v09841 v10460;v003\
      33;v01184 v02066;v01867 v02566;v05185 v08556 v08301 v09890;v00309;v01121 v02050;v01978 v\
      02587;v05101 v08630 v08246 v09876;v01920 v02608;v05199 v08582 v08308 v09897;v01218 v0212\
      9;v05164 v08636 v08279 v09883;v01558 v02309;v07135 v11953 v09862 v13041;v01463 v02293;v0\
      7109 v11988 v09806 v13034;v01542 v02293;v07162 v11988 v09869 v13034;v07182 v11970 v0989\
      7 v13047;v01600 v02346"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v02766/m261 v03191/m293;v05609/m1254 v06696/m1274 v09848/m1284 v10\
      467/m1293;v02685/m262 v03170/m294;v05595/m1254 v06689/m1274 v09841/m1284 v10460/m1293;v0\
      0333/m15;v01184/m820 v02066/m826;v01867/m248 v02566/m276;v05185/m1710 v08556/m1717 v0830\
      1/m1728 v09890/m1734;v00309/m15;v01121/m820 v02050/m825;v01978/m248 v02587/m276;v05101/m\
      1710 v08630/m1716 v08246/m1728 v09876/m1734;v01920/m248 v02608/m276;v05199/m1710 v08582/\
      m1717 v08308/m1728 v09897/m1734;v01218/m820 v02129/m826;v05164/m1710 v08636/m1717 v08279\
      /m1728 v09883/m1734;v01558/m257 v02309/m287;v07135/m1712 v11953/m1722 v09862/m1731 v1304\
      1/m1738;v01463/m257 v02293/m285;v07109/m1712 v11988/m1720 v09806/m1731 v13034/m1738;v015\
      42/m257 v02293/m289;v07162/m1712 v11988/m1724 v09869/m1731 v13034/m1739;v07182/m1712 v11\
      970/m1722 v09897/m1731 v13047/m1740;v01600/m257 v02346/m287"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock019.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows024From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v0\
      3197;v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v02761 v03253\
      \x3bv05672 v06799 v10002 v10677;v02651 v03207;v05651 v06786 v09995 v10670;v00427;v01220 \
      v02166;v01888 v02676;v05122 v08550 v08260 v09841;v00374;v01123 v02087;v01997 v02739;v050\
      73 v08602 v08234 v09827;v01941 v02752;v05129 v08576 v08267 v09848;v01186 v02219;v05115 v\
      08609 v08239 v09834;v01637 v02373;v07142 v11959 v09918 v13075;v01500 v02325;v07116 v1199\
      4 v09827 v13089;v01600 v02346;v07175 v12001 v09953 v13094;v07202 v11976 v10002 v13082;v0\
      1679 v02405"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v02761/m262 v03253\
    /m294;v05672/m1254 v06799/m1273 v10002/m1284 v10677/m1293;v02651/m262 v03207/m294;v05651/m125\
    4 v06786/m1273 v09995/m1284 v10670/m1293;v00427/m15;v01220/m862 v02166/m825;v01888/m248 v02676\
    /m276;v05122/m1710 v08550/m1716 v08260/m1765 v09841/m1734;v00374/m14;v01123/m862 v02087/m825;v\
    01997/m247 v02739/m276;v05073/m1710 v08602/m1716 v08234/m1728 v09827/m1734;v01941/m248 v02752/\
    m277;v05129/m1710 v08576/m1716 v08267/m1765 v09848/m1734;v01186/m862 v02219/m825;v05115/m1710 \
    v08609/m1716 v08239/m1765 v09834/m1734;v01637/m257 v02373/m285;v07142/m1712 v11959/m1720 v0991\
    8/m1731 v13075/m1740;v01500/m257 v02325/m285;v07116/m1712 v11994/m1720 v09827/m1731 v13089/m17\
    40;v01600/m258 v02346/m288;v07175/m1713 v12001/m1723 v09953/m1731 v13094/m1740;v07202/m1712 v1\
    1976/m1720 v10002/m1731 v13082/m1740;v01679/m257 v02405/m285"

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
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v01713 v03127;v07413 v0911\
      1 v10939 v11216;v01741 v03177;v07425 v09118 v10949 v11223;v00475;v01419 v02775;v01282 v0\
      2626;v04209 v06256 v06382 v09706;v00493;v01340 v02702;v01340 v02702;v04229 v06284 v0628\
      4 v09720;v01319 v02647;v04222 v06263 v06368 v09713;v01398 v02757;v04238 v06277 v06319 v0\
      9725;v02623 v03219;v06207 v09088 v12545 v12960;v02568 v03127;v06228 v09111 v12521 v12972\
      \x3bv02644 v03127;v06249 v09111 v12549 v12972;v06221 v09099 v12549 v12966;v02678 v03247"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v01713/m361 v03127/m399;v07413/m1744 v091\
    11/m1754 v10939/m1346 v11216/m1363;v01741/m1741 v03177/m401;v07425/m1744 v09118/m1754 v10949/m\
    1346 v11223/m1363;v00475/m16;v01419/m863 v02775/m869;v01282/m349 v02626/m392;v04209/m1746 v062\
    56/m1756 v06382/m1766 v09706/m1774;v00493/m16;v01340/m863 v02702/m870;v01340/m349 v02702/m392;\
    v04229/m1747 v06284/m1756 v06284/m1766 v09720/m1775;v01319/m349 v02647/m392;v04222/m1746 v0626\
    3/m1756 v06368/m1766 v09713/m1774;v01398/m863 v02757/m870;v04238/m1746 v06277/m1756 v06319/m17\
    66 v09725/m1774;v02623/m1294 v03219/m1302;v06207/m1752 v09088/m1758 v12545/m1768 v12960/m1778;\
    v02568/m1294 v03127/m1302;v06228/m1752 v09111/m1758 v12521/m1768 v12972/m1778;v02644/m1294 v03\
    127/m1303;v06249/m1752 v09111/m1759 v12549/m1768 v12972/m1779;v06221/m1752 v09099/m1758 v12549\
    /m1771 v12966/m1778;v02678/m1294 v03247/m1302"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows024From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v01741 v03177;v07425 v09118 v10949 v11223;v01713 v\
    03127;v07413 v09111 v10939 v11216;v00493;v01340 v02702;v01340 v02702;v04229 v06284 v06284 v097\
    20;v00475;v01282 v02626;v01419 v02775;v04209 v06382 v06256 v09706;v01398 v02757;v04238 v06319 \
    v06277 v09725;v01319 v02647;v04222 v06368 v06263 v09713;v02568 v03127;v06228 v09111 v12521 v12\
    972;v02555 v03090;v06333 v09154 v12516 v13004;v02589 v03111;v06354 v09167 v12528 v13011;v0630\
    5 v09135 v12538 v12991;v02592 v03198"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v01741/m361 v03177/m399;v07425/m1745 v09118/m1755 v10949/m1347 v\
    11223/m1364;v01713/m1741 v03127/m401;v07413/m1745 v09111/m1755 v10939/m1347 v11216/m1364;v0049\
    3/m16;v01340/m863 v02702/m870;v01340/m349 v02702/m392;v04229/m1747 v06284/m1756 v06284/m1766 v\
    09720/m1775;v00475/m17;v01282/m863 v02626/m870;v01419/m349 v02775/m391;v04209/m1747 v06382/m17\
    56 v06256/m1766 v09706/m1775;v01398/m349 v02757/m392;v04238/m1747 v06319/m1756 v06277/m1766 v0\
    9725/m1775;v01319/m863 v02647/m870;v04222/m1747 v06368/m1756 v06263/m1766 v09713/m1775;v02568/\
    m1294 v03127/m1302;v06228/m1752 v09111/m1758 v12521/m1768 v12972/m1778;v02555/m1294 v03090/m13\
    02;v06333/m1752 v09154/m1758 v12516/m1769 v13004/m1778;v02589/m1294 v03111/m1302;v06354/m1752 \
    v09167/m1758 v12528/m1768 v13011/m1778;v06305/m1752 v09135/m1758 v12538/m1769 v12991/m1778;v02\
    592/m1295 v03198/m1302"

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
      6 v03582;v03126 v03561;v03176 v03582;v01711 v03111;v07445 v09167 v10939 v11156;v01739 v0\
      3164;v07457 v09173 v10949 v11163;v00506;v01437 v02699;v01300 v02571;v04216 v06214 v0634\
      7 v09638;v00517;v01361 v02665;v01361 v02610;v04234 v06242 v06270 v09652;v01319 v02592;v0\
      4222 v06221 v06340 v09645;v01398 v02678;v04238 v06235 v06305 v09659;v02699 v03235;v0621\
      4 v09094 v12521 v12849;v02610 v03177;v06270 v09118 v12535 v12861;v02754 v03177;v06291 v0\
      9118 v12538 v12861;v06263 v09099 v12528 v12855;v02757 v03247"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v0\
      3616/m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176\
      /m368 v03582/m407;v01711/m363 v03111/m398;v07445/m1318 v09167/m1328 v10939/m1348 v11156/\
      m1363;v01739/m362 v03164/m398;v07457/m1318 v09173/m1328 v10949/m1348 v11163/m1363;v00506\
      /m19;v01437/m863 v02699/m869;v01300/m349 v02571/m392;v04216/m1746 v06214/m1756 v06347/m1\
      766 v09638/m1774;v00517/m236;v01361/m863 v02665/m869;v01361/m350 v02610/m391;v04234/m174\
      7 v06242/m1756 v06270/m1766 v09652/m1774;v01319/m350 v02592/m392;v04222/m1748 v06221/m17\
      56 v06340/m1766 v09645/m1774;v01398/m864 v02678/m869;v04238/m1748 v06235/m1756 v06305/m1\
      766 v09659/m1774;v02699/m1294 v03235/m1302;v06214/m1752 v09094/m1758 v12521/m1771 v12849\
      /m1778;v02610/m1294 v03177/m1302;v06270/m1752 v09118/m1760 v12535/m1769 v12861/m1778;v02\
      754/m1294 v03177/m1303;v06291/m1752 v09118/m1761 v12538/m1770 v12861/m1779;v06263/m1752 \
      v09099/m1760 v12528/m1771 v12855/m1778;v02757/m1295 v03247/m1304"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows024From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v03176 v03\
    582;v03126 v03561;v01739 v03164;v07457 v09173 v10949 v11163;v01711 v03111;v07445 v09167 v1093\
    9 v11156;v00517;v01361 v02610;v01361 v02665;v04234 v06270 v06242 v09652;v00506;v01300 v02571;v\
    01437 v02699;v04216 v06347 v06214 v09638;v01398 v02678;v04238 v06305 v06235 v09659;v01319 v025\
    92;v04222 v06340 v06221 v09645;v02665 v03177;v06242 v09118 v12556 v12894;v02571 v03148;v06347 \
    v09161 v12521 v12908;v02681 v03164;v06389 v09173 v12559 v12915;v06319 v09135 v12559 v12901;v02\
    647 v03198"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v01739/m363 v031\
    64/m399;v07457/m1744 v09173/m1329 v10949/m1764 v11163/m1364;v01711/m364 v03111/m400;v07445/m13\
    19 v09167/m1329 v10939/m1764 v11156/m1364;v00517/m16;v01361/m864 v02610/m869;v01361/m349 v0266\
    5/m391;v04234/m1749 v06270/m1756 v06242/m1766 v09652/m1775;v00506/m20;v01300/m863 v02571/m870;\
    v01437/m349 v02699/m391;v04216/m1747 v06347/m1756 v06214/m1766 v09638/m1775;v01398/m350 v02678\
    /m391;v04238/m1749 v06305/m1756 v06235/m1766 v09659/m1775;v01319/m864 v02592/m870;v04222/m174\
    9 v06340/m1756 v06221/m1766 v09645/m1775;v02665/m1294 v03177/m1304;v06242/m1752 v09118/m1758 v\
    12556/m1769 v12894/m1778;v02571/m1295 v03148/m1302;v06347/m1752 v09161/m1758 v12521/m1769 v129\
    08/m1778;v02681/m1295 v03164/m1303;v06389/m1752 v09173/m1760 v12559/m1769 v12915/m1778;v06319/\
    m1752 v09135/m1760 v12559/m1770 v12901/m1778;v02647/m1295 v03198/m1304"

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
    3746;v03132 v03617;v08371 v09258 v11033 v11441;v03182 v03633;v08385 v09265 v11040 v11448;v0058\
    0;v02242 v03056;v02031 v03022;v05821 v08712 v08887 v10178;v00614;v02110 v03035;v02110 v03035;v\
    05841 v08747 v08747 v10192;v02068 v03037;v05834 v08719 v08894 v10185;v02184 v03077;v05850 v087\
    54 v08789 v10197;v02927 v03465;v08656 v12019 v12671 v13319;v02822 v03373;v08677 v12042 v12600 \
    v13331;v02946 v03373;v08691 v12042 v12678 v13331;v08670 v12030 v12703 v13325;v02982 v03493"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 v0366\
    5/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v03132/m1300 v03617/m1742;v08371/m1320 \
    v09258/m1330 v11033/m1349 v11441/m1365;v03182/m1300 v03633/m1743;v08385/m1320 v09265/m1330 v11\
    040/m1349 v11448/m1365;v00580/m23;v02242/m865 v03056/m871;v02031/m351 v03022/m393;v05821/m175\
    0 v08712/m1757 v08887/m1767 v10178/m1776;v00614/m23;v02110/m865 v03035/m871;v02110/m351 v03035\
    /m393;v05841/m1751 v08747/m1757 v08747/m1767 v10192/m1777;v02068/m351 v03037/m394;v05834/m175\
    0 v08719/m1757 v08894/m1767 v10185/m1776;v02184/m865 v03077/m871;v05850/m1750 v08754/m1757 v08\
    789/m1767 v10197/m1776;v02927/m1296 v03465/m1305;v08656/m1753 v12019/m1762 v12671/m1772 v13319\
    /m1780;v02822/m1296 v03373/m1305;v08677/m1753 v12042/m1762 v12600/m1772 v13331/m1780;v02946/m1\
    297 v03373/m1306;v08691/m1753 v12042/m1763 v12678/m1772 v13331/m1781;v08670/m1753 v12030/m176\
    2 v12703/m1772 v13325/m1780;v02982/m1296 v03493/m1305"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows024From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v03182 v\
    03633;v08385 v09265 v11040 v11448;v03132 v03617;v08371 v09258 v11033 v11441;v00614;v02110 v030\
    35;v02110 v03035;v05841 v08747 v08747 v10192;v00580;v02031 v03022;v02242 v03056;v05821 v08887 \
    v08712 v10178;v02184 v03077;v05850 v08789 v08754 v10197;v02068 v03037;v05834 v08894 v08719 v10\
    185;v02822 v03373;v08677 v12042 v12600 v13331;v02788 v03336;v08803 v12101 v12586 v13363;v0284\
    3 v03357;v08817 v12108 v12607 v13370;v08768 v12072 v12639 v13350;v02885 v03444"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m372 v037\
    46/m411;v03561/m372 v03730/m411;v03182/m1301 v03633/m1742;v08385/m1321 v09265/m1331 v11040/m13\
    50 v11448/m1366;v03132/m1301 v03617/m1743;v08371/m1321 v09258/m1331 v11033/m1350 v11441/m1366;\
    v00614/m23;v02110/m865 v03035/m871;v02110/m351 v03035/m393;v05841/m1751 v08747/m1757 v08747/m1\
    767 v10192/m1777;v00580/m24;v02031/m865 v03022/m871;v02242/m351 v03056/m393;v05821/m1751 v0888\
    7/m1757 v08712/m1767 v10178/m1777;v02184/m351 v03077/m393;v05850/m1751 v08789/m1757 v08754/m17\
    67 v10197/m1777;v02068/m865 v03037/m908;v05834/m1751 v08894/m1757 v08719/m1767 v10185/m1777;v0\
    2822/m1296 v03373/m1305;v08677/m1753 v12042/m1762 v12600/m1772 v13331/m1780;v02788/m1296 v0333\
    6/m1305;v08803/m1753 v12101/m1762 v12586/m1772 v13363/m1780;v02843/m1296 v03357/m1305;v08817/m\
    1753 v12108/m1762 v12607/m1772 v13370/m1780;v08768/m1753 v12072/m1762 v12639/m1772 v13350/m178\
    0;v02885/m1296 v03444/m1305"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v03249 v03592;v0\
      8411 v09210 v10989 v11294;v03249 v03592;v08411 v09210 v10989 v11294;v00545;v02221 v02883\
      \x3bv02089 v02862;v05857 v08733 v08852 v10124;v00545;v02089 v02862;v02221 v02883;v05857 \
      v08852 v08733 v10124;v02168 v02904;v05874 v08775 v08859 v10131;v02168 v02904;v05874 v088\
      59 v08775 v10131;v02841 v03308;v08684 v12036 v12650 v13208;v02807 v03287;v08810 v12089 v\
      12593 v13220;v02820 v03287;v08845 v12089 v12657 v13220;v08775 v12067 v12664 v13214;v0290\
      4 v03324"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m37\
      4 v03686/m410;v03249/m1367 v03592/m1308;v08411/m1320 v09210/m1330 v10989/m1349 v11294/m1\
      365;v03249/m1368 v03592/m1309;v08411/m1321 v09210/m1331 v10989/m1350 v11294/m1366;v00545\
      /m23;v02221/m865 v02883/m871;v02089/m351 v02862/m393;v05857/m1750 v08733/m1757 v08852/m1\
      767 v10124/m1776;v00545/m24;v02089/m865 v02862/m871;v02221/m351 v02883/m393;v05857/m175\
      1 v08852/m1757 v08733/m1767 v10124/m1777;v02168/m351 v02904/m393;v05874/m1750 v08775/m17\
      57 v08859/m1767 v10131/m1776;v02168/m865 v02904/m871;v05874/m1751 v08859/m1757 v08775/m1\
      767 v10131/m1777;v02841/m1297 v03308/m1305;v08684/m1753 v12036/m1762 v12650/m1772 v13208\
      /m1780;v02807/m1297 v03287/m1305;v08810/m1753 v12089/m1762 v12593/m1772 v13220/m1780;v02\
      820/m1297 v03287/m1306;v08845/m1753 v12089/m1763 v12657/m1772 v13220/m1781;v08775/m1753 \
      v12067/m1762 v12664/m1773 v13214/m1780;v02904/m1297 v03324/m1305"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows032From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v03129 v03562;v08445 v09331 v1103\
    3 v11381;v03179 v03583;v08458 v09338 v11040 v11388;v00639;v02263 v03003;v02052 v02864;v05828 v\
    08663 v08824 v10084;v00662;v02131 v02961;v02131 v02906;v05846 v08698 v08726 v10098;v02068 v028\
    85;v05834 v08670 v08831 v10091;v02184 v02982;v05850 v08705 v08768 v10105;v03003 v03481;v08663 \
    v12025 v12614 v13164;v02906 v03423;v08726 v12049 v12628 v13176;v02980 v03423;v08740 v12049 v12\
    632 v13176;v08719 v12030 v12621 v13170;v03077 v03493"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v03129/m1367 v\
    03562/m1742;v08445/m1320 v09331/m1330 v11033/m1382 v11381/m1365;v03179/m1367 v03583/m1742;v084\
    58/m1320 v09338/m1330 v11040/m1382 v11388/m1365;v00639/m23;v02263/m865 v03003/m908;v02052/m35\
    1 v02864/m394;v05828/m1750 v08663/m1757 v08824/m1767 v10084/m1776;v00662/m24;v02131/m865 v0296\
    1/m908;v02131/m352 v02906/m394;v05846/m1751 v08698/m1757 v08726/m1767 v10098/m1776;v02068/m35\
    2 v02885/m394;v05834/m1784 v08670/m1757 v08831/m1767 v10091/m1776;v02184/m906 v02982/m908;v058\
    50/m1784 v08705/m1757 v08768/m1767 v10105/m1776;v03003/m1296 v03481/m1305;v08663/m1753 v12025/\
    m1762 v12614/m1773 v13164/m1780;v02906/m1296 v03423/m1305;v08726/m1753 v12049/m1789 v12628/m17\
    72 v13176/m1780;v02980/m1297 v03423/m1306;v08740/m1753 v12049/m1790 v12632/m1773 v13176/m1781;\
    v08719/m1753 v12030/m1789 v12621/m1773 v13170/m1780;v03077/m1297 v03493/m1307"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03179 v03583;v08458 v09338 v11040 v11388;v0312\
    9 v03562;v08445 v09331 v11033 v11381;v00662;v02131 v02906;v02131 v02961;v05846 v08726 v08698 v\
    10098;v00639;v02052 v02864;v02263 v03003;v05828 v08824 v08663 v10084;v02184 v02982;v05850 v087\
    68 v08705 v10105;v02068 v02885;v05834 v08831 v08670 v10091;v02961 v03423;v08698 v12049 v12685 \
    v13253;v02864 v03394;v08824 v12114 v12614 v13267;v02959 v03410;v08873 v12120 v12696 v13274;v08\
    789 v12072 v12689 v13260;v03037 v03444"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v03179/m1368 v03583/m1743;v08458/m132\
    1 v09338/m1331 v11040/m1383 v11388/m1366;v03129/m1368 v03562/m1743;v08445/m1321 v09331/m1331 v\
    11033/m1383 v11381/m1366;v00662/m23;v02131/m906 v02906/m908;v02131/m351 v02961/m394;v05846/m17\
    85 v08726/m1757 v08698/m1767 v10098/m1777;v00639/m24;v02052/m865 v02864/m908;v02263/m351 v0300\
    3/m394;v05828/m1751 v08824/m1757 v08663/m1767 v10084/m1777;v02184/m352 v02982/m394;v05850/m178\
    5 v08768/m1757 v08705/m1767 v10105/m1777;v02068/m906 v02885/m908;v05834/m1785 v08831/m1757 v08\
    670/m1767 v10091/m1777;v02961/m1296 v03423/m1307;v08698/m1753 v12049/m1762 v12685/m1772 v13253\
    /m1780;v02864/m1296 v03394/m1305;v08824/m1753 v12114/m1762 v12614/m1772 v13267/m1780;v02959/m1\
    297 v03410/m1306;v08873/m1753 v12120/m1763 v12696/m1773 v13274/m1780;v08789/m1753 v12072/m178\
    9 v12689/m1773 v13260/m1780;v03037/m1296 v03444/m1307"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows032From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01712 v03112;v07448 v09172 v10941 v11161;v01740 v03165;v074\
    60 v09177 v10951 v11168;v00507;v01439 v02704;v01302 v02573;v04219 v06216 v06349 v09641;v00522;\
    v01364 v02668;v01363 v02613;v04236 v06244 v06272 v09655;v01321 v02594;v04225 v06223 v06342 v09\
    648;v01400 v02683;v04241 v06237 v06307 v09662;v02713 v03242;v06218 v09096 v12524 v12852;v0261\
    7 v03192;v06274 v09120 v12537 v12865;v02768 v03192;v06295 v09120 v12542 v12865;v06267 v09101 v\
    12531 v12858;v02764 v03254"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01712/m363 v03112/m398;v07448/m1318 v09172/m1328 v1094\
      1/m1348 v11161/m1363;v01740/m362 v03165/m398;v07460/m1318 v09177/m1328 v10951/m1348 v111\
      68/m1363;v00507/m21;v01439/m864 v02704/m869;v01302/m350 v02573/m392;v04219/m1748 v06216/\
      m1756 v06349/m1766 v09641/m1774;v00522/m236;v01364/m863 v02668/m870;v01363/m350 v02613/m\
      392;v04236/m1748 v06244/m1756 v06272/m1766 v09655/m1774;v01321/m350 v02594/m392;v04225/m\
      1748 v06223/m1756 v06342/m1766 v09648/m1774;v01400/m864 v02683/m869;v04241/m1748 v06237/\
      m1756 v06307/m1766 v09662/m1774;v02713/m1294 v03242/m1304;v06218/m1752 v09096/m1760 v125\
      24/m1771 v12852/m1778;v02617/m1295 v03192/m1302;v06274/m1752 v09120/m1760 v12537/m1771 v\
      12865/m1778;v02768/m1294 v03192/m1303;v06295/m1752 v09120/m1761 v12542/m1770 v12865/m177\
      9;v06267/m1752 v09101/m1760 v12531/m1771 v12858/m1778;v02764/m1295 v03254/m1304"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17676 v17865 v19219 v19754 v19219 v19754 v21182 v21295 v23\
    618 v34795 v33096 v35285 v33096 v35285 v36161 v36278;v07460 v09177 v10951 v11168;v17678 v1786\
    6 v19220 v19755 v19220 v19755 v21183 v21296 v23620 v34796 v33098 v35286 v33098 v35286 v36162 v\
    36279;v01338;v05040 v06286 v09787 v10349;v04998 v06230 v09751 v10294;v16860 v21802 v21810 v242\
    15 v19018 v26062 v32133 v32593 v19040 v32129 v26101 v32604 v21091 v33306 v33331 v41129;v01359;\
    v05010 v06244 v09755 v10301;v05028 v06272 v09783 v10342;v16863 v21808 v21804 v24216 v19027 v26\
    075 v32140 v32602 v19022 v32135 v26068 v32595 v21094 v33313 v33320 v41130;v05023 v06356 v0976\
    8 v10388;v16867 v21807 v21819 v24229 v19026 v26071 v32152 v32635 v19044 v32130 v26089 v32625 v\
    21096 v33307 v33330 v41139;v05059 v06391 v09779 v10394;v16869 v21811 v21815 v24230 v19028 v260\
    72 v32145 v32623 v19035 v32134 v26083 v32640 v21098 v33311 v33326 v41140;v05577 v06731 v09941 \
    v10574;v18023 v21930 v22195 v24328 v22710 v26598 v32170 v32659 v27481 v32346 v28551 v32869 v31\
    377 v39124 v40974 v41213;v05535 v06698 v09899 v10525;v18030 v21937 v22187 v24336 v22720 v2661\
    3 v32178 v32668 v27473 v32339 v28542 v32861 v31387 v39142 v40968 v41222;v05612 v06698 v09850 v\
    10469;v18036 v21937 v22202 v24336 v22723 v26609 v32161 v32649 v27494 v32339 v28559 v32861 v313\
    90 v39140 v40959 v41192;v18046 v21948 v22222 v24351 v22719 v26608 v32203 v32701 v27506 v32357 \
    v28577 v32887 v31383 v39135 v40987 v41248;v05675 v06801 v10004 v10679"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17676/m1596 v17865/m1605 v19219/m1608 v19754/m1610 v1\
      9219/m1613 v19754/m1618 v21182/m1621 v21295/m1624 v23618/m1625 v34795/m1632 v33096/m163\
      4 v35285/m1635 v33096/m1638 v35285/m1641 v36161/m1644 v36278/m1646;v07460/m1583 v09177/m\
      1587 v10951/m1804 v11168/m1810;v17678/m1596 v17866/m1605 v19220/m1608 v19755/m1610 v1922\
      0/m1829 v19755/m1832 v21183/m1835 v21296/m1839 v23620/m1625 v34796/m1632 v33098/m1634 v3\
      5286/m1635 v33098/m1857 v35286/m1864 v36162/m1868 v36279/m1873;v01338/m345;v05040/m1786 \
      v06286/m1792 v09787/m1799 v10349/m1807;v04998/m1783 v06230/m1791 v09751/m1798 v10294/m18\
      06;v16860/m1812 v21802/m1817 v21810/m1821 v24215/m1825 v19018/m1830 v26062/m1833 v32133/\
      m1836 v32593/m1840 v19040/m1843 v32129/m1847 v26101/m1851 v32604/m1854 v21091/m1859 v333\
      06/m1865 v33331/m1870 v41129/m1874;v01359/m346;v05010/m1786 v06244/m1792 v09755/m1800 v1\
      0301/m1808;v05028/m1782 v06272/m1791 v09783/m1795 v10342/m1805;v16863/m1813 v21808/m181\
      6 v21804/m1821 v24216/m1826 v19027/m1830 v26075/m1833 v32140/m1837 v32602/m1840 v19022/m\
      1843 v32135/m1847 v26068/m1851 v32595/m1854 v21094/m1860 v33313/m1865 v33320/m1869 v4113\
      0/m1875;v05023/m1783 v06356/m1791 v09768/m1798 v10388/m1806;v16867/m1812 v21807/m1817 v2\
      1819/m1822 v24229/m1825 v19026/m1830 v26071/m1833 v32152/m1837 v32635/m1840 v19044/m184\
      3 v32130/m1847 v26089/m1851 v32625/m1854 v21096/m1858 v33307/m1865 v33330/m1869 v41139/m\
      1876;v05059/m1787 v06391/m1792 v09779/m1801 v10394/m1807;v16869/m1812 v21811/m1817 v2181\
      5/m1822 v24230/m1825 v19028/m1830 v26072/m1833 v32145/m1837 v32623/m1840 v19035/m1843 v3\
      2134/m1847 v26083/m1851 v32640/m1854 v21098/m1860 v33311/m1865 v33326/m1869 v41140/m1876\
      \x3bv05577/m1788 v06731/m1793 v09941/m1803 v10574/m1809;v18023/m1814 v21930/m1818 v22195\
      /m1823 v24328/m1827 v22710/m1831 v26598/m1834 v32170/m1838 v32659/m1841 v27481/m1844 v32\
      346/m1848 v28551/m1852 v32869/m1855 v31377/m1863 v39124/m1867 v40974/m1872 v41213/m1878;\
      v05535/m1788 v06698/m1793 v09899/m1803 v10525/m1809;v18030/m1814 v21937/m1818 v22187/m18\
      23 v24336/m1827 v22720/m1831 v26613/m1834 v32178/m1838 v32668/m1841 v27473/m1844 v32339/\
      m1848 v28542/m1852 v32861/m1855 v31387/m1863 v39142/m1867 v40968/m1871 v41222/m1878;v056\
      12/m1788 v06698/m1794 v09850/m1803 v10469/m1809;v18036/m1814 v21937/m1819 v22202/m1823 v\
      24336/m1828 v22723/m1831 v26609/m1834 v32161/m1838 v32649/m1841 v27494/m1844 v32339/m184\
      9 v28559/m1852 v32861/m1856 v31390/m1863 v39140/m1867 v40959/m1872 v41192/m1878;v18046/m\
      1814 v21948/m1818 v22222/m1823 v24351/m1827 v22719/m1831 v26608/m1834 v32203/m1838 v3270\
      1/m1841 v27506/m1844 v32357/m1848 v28577/m1852 v32887/m1855 v31383/m1862 v39135/m1867 v4\
      0987/m1872 v41248/m1878;v05675/m1788 v06801/m1793 v10004/m1803 v10679/m1809"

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

end EN.Certificate.ReplayGluingRows.Block019.Rows032From000
end
end
end

/- ENReplay.Batches.GluingBlock019.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows032From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01712 v03112;v07448 v09172 v10941 v11161;v00522;v01363 v0\
    2613;v01364 v02668;v04236 v06272 v06244 v09655;v00507;v01302 v02573;v01439 v02704;v04219 v0634\
    9 v06216 v09641;v01400 v02683;v04241 v06307 v06237 v09662;v01321 v02594;v04225 v06342 v06223 v\
    09648;v02672 v03187;v06246 v09121 v12558 v12898;v02578 v03158;v06351 v09163 v12526 v12912;v026\
    88 v03171;v06393 v09175 v12564 v12919;v06323 v09137 v12563 v12905;v02654 v03208"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01712/m364 v03112/m400;v07448/m1319 v09172/m1329 v10941/m\
    1764 v11161/m1364;v00522/m18;v01363/m864 v02613/m870;v01364/m349 v02668/m392;v04236/m1749 v062\
    72/m1756 v06244/m1766 v09655/m1775;v00507/m22;v01302/m864 v02573/m870;v01439/m350 v02704/m391;\
    v04219/m1749 v06349/m1756 v06216/m1766 v09641/m1775;v01400/m350 v02683/m391;v04241/m1749 v0630\
    7/m1756 v06237/m1766 v09662/m1775;v01321/m864 v02594/m870;v04225/m1749 v06342/m1756 v06223/m17\
    66 v09648/m1775;v02672/m1295 v03187/m1304;v06246/m1752 v09121/m1758 v12558/m1771 v12898/m1778;\
    v02578/m1295 v03158/m1304;v06351/m1752 v09163/m1760 v12526/m1769 v12912/m1778;v02688/m1295 v03\
    171/m1304;v06393/m1752 v09175/m1760 v12564/m1769 v12919/m1778;v06323/m1752 v09137/m1760 v12563\
    /m1770 v12905/m1778;v02654/m1295 v03208/m1304"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 58) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 22, Row036From000Claim (indexAfter (n := 58) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row036From000Test (indexAfter (n := 58) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 58, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 58) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17676 v17865 v19219 v19754 v19219 v19754 v21182 v21295 v\
    23618 v34795 v33096 v35285 v33096 v35285 v36161 v36278;v01359;v05028 v06272 v09783 v10342;v050\
    10 v06244 v09755 v10301;v16863 v21804 v21808 v24216 v19022 v26068 v32135 v32595 v19027 v32140 \
    v26075 v32602 v21094 v33320 v33313 v41130;v01338;v04998 v06230 v09751 v10294;v05040 v06286 v09\
    787 v10349;v16860 v21810 v21802 v24215 v19040 v26101 v32129 v32604 v19018 v32133 v26062 v3259\
    3 v21091 v33331 v33306 v41129;v05059 v06391 v09779 v10394;v16869 v21815 v21811 v24230 v19035 v\
    26083 v32134 v32640 v19028 v32145 v26072 v32623 v21098 v33326 v33311 v41140;v05023 v06356 v097\
    68 v10388;v16867 v21819 v21807 v24229 v19044 v26089 v32130 v32625 v19026 v32152 v26071 v32635 \
    v21096 v33330 v33307 v41139;v05563 v06724 v09934 v10567;v18025 v21932 v22193 v24329 v22714 v26\
    606 v32172 v32661 v27477 v32345 v28549 v32868 v31380 v39133 v40973 v41214;v05521 v06684 v0989\
    2 v10518;v18032 v21939 v22185 v24337 v22735 v26648 v32180 v32670 v27469 v32337 v28540 v32859 v\
    31393 v39187 v40967 v41223;v05598 v06691 v09843 v10462;v18038 v21940 v22200 v24338 v22745 v266\
    30 v32163 v32651 v27490 v32338 v28557 v32860 v31405 v39182 v40958 v41193;v18050 v21952 v22215 \
    v24356 v22729 v26623 v32208 v32706 v27497 v32356 v28575 v32886 v31386 v39152 v40983 v41253;v05\
    654 v06788 v09997 v10672"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17676/m1811 v17865/m1815 v19219/m1820 v19754/m1824 v1921\
    9/m1829 v19754/m1832 v21182/m1835 v21295/m1839 v23618/m1842 v34795/m1845 v33096/m1850 v35285/m\
    1853 v33096/m1857 v35285/m1864 v36161/m1868 v36278/m1873;v01359/m345;v05028/m1786 v06272/m179\
    2 v09783/m1799 v10342/m1807;v05010/m1782 v06244/m1791 v09755/m1796 v10301/m1806;v16863/m1812 v\
    21804/m1816 v21808/m1821 v24216/m1825 v19022/m1830 v26068/m1833 v32135/m1837 v32595/m1840 v190\
    27/m1843 v32140/m1847 v26075/m1851 v32602/m1854 v21094/m1858 v33320/m1865 v33313/m1869 v41130/\
    m1874;v01338/m346;v04998/m1787 v06230/m1792 v09751/m1802 v10294/m1808;v05040/m1782 v06286/m179\
    1 v09787/m1795 v10349/m1805;v16860/m1813 v21810/m1816 v21802/m1822 v24215/m1826 v19040/m1830 v\
    26101/m1833 v32129/m1837 v32604/m1840 v19018/m1843 v32133/m1846 v26062/m1851 v32593/m1854 v210\
    91/m1861 v33331/m1866 v33306/m1869 v41129/m1875;v05059/m1783 v06391/m1791 v09779/m1797 v10394/\
    m1805;v16869/m1813 v21815/m1817 v21811/m1822 v24230/m1826 v19035/m1830 v26083/m1833 v32134/m18\
    37 v32640/m1840 v19028/m1843 v32145/m1847 v26072/m1851 v32623/m1854 v21098/m1858 v33326/m1865 \
    v33311/m1869 v41140/m1877;v05023/m1787 v06356/m1792 v09768/m1802 v10388/m1808;v16867/m1813 v21\
    819/m1817 v21807/m1822 v24229/m1826 v19044/m1830 v26089/m1833 v32130/m1837 v32625/m1840 v19026\
    /m1843 v32152/m1847 v26071/m1851 v32635/m1854 v21096/m1861 v33330/m1866 v33307/m1869 v41139/m1\
    877;v05563/m1788 v06724/m1793 v09934/m1803 v10567/m1809;v18025/m1814 v21932/m1818 v22193/m182\
    3 v24329/m1827 v22714/m1831 v26606/m1834 v32172/m1838 v32661/m1841 v27477/m1844 v32345/m1848 v\
    28549/m1852 v32868/m1855 v31380/m1862 v39133/m1867 v40973/m1872 v41214/m1878;v05521/m1788 v066\
    84/m1793 v09892/m1803 v10518/m1809;v18032/m1814 v21939/m1818 v22185/m1823 v24337/m1827 v22735/\
    m1831 v26648/m1834 v32180/m1838 v32670/m1841 v27469/m1844 v32337/m1848 v28540/m1852 v32859/m18\
    55 v31393/m1862 v39187/m1867 v40967/m1871 v41223/m1878;v05598/m1788 v06691/m1794 v09843/m1803 \
    v10462/m1809;v18038/m1814 v21940/m1819 v22200/m1823 v24338/m1828 v22745/m1831 v26630/m1834 v32\
    163/m1838 v32651/m1841 v27490/m1844 v32338/m1849 v28557/m1852 v32860/m1856 v31405/m1862 v39182\
    /m1867 v40958/m1872 v41193/m1878;v18050/m1814 v21952/m1818 v22215/m1823 v24356/m1827 v22729/m1\
    831 v26623/m1834 v32208/m1838 v32706/m1841 v27497/m1844 v32356/m1848 v28575/m1852 v32886/m185\
    5 v31386/m1862 v39152/m1867 v40983/m1872 v41253/m1878;v05654/m1788 v06788/m1793 v09997/m1803 v\
    10672/m1809"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 58) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 21, Row037From000Claim (indexAfter (n := 58) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row037From000Test (indexAfter (n := 58) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 58, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 58) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block019.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows032From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00023;v00227;v00169;v01016;v00055;v00192;v00192;v01051;\
    v00205;v01037;v00258;v01071;v00404;v01845;v00340;v01882;v00334;v01881;v01861;v00428"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00023/m0;v00227/m12;v00169/m8;v01016/m245;v00055/m0;v00\
    192/m12;v00192/m8;v01051/m246;v00205/m9;v01037/m245;v00258/m12;v01071/m245;v00404/m15;v01845/m\
    248;v00340/m14;v01882/m247;v00334/m15;v01881/m248;v01861/m248;v00428/m15"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 038 from column 000. -/
def Row038From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 58) : Prop := Row038From000Test j = true

theorem Row038From000Tail : ∀ j : Fin 20, Row038From000Claim (indexAfter (n := 58) 38 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row038From000Test (indexAfter (n := 58) 38 j))
    (by checked_rfl)

theorem Row038From000Check : ∀ j : Fin 58, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 58) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00866 v01903;v01016 v02517;v03953 v05973 v05483 v\
      09604;v00192;v00792 v01850;v01051 v02529;v03914 v05992 v05446 v09571;v01037 v02537;v0395\
      9 v05979 v05476 v09610;v00848 v01919;v03940 v05986 v05464 v09597;v01240 v02151;v05176 v0\
      8543 v09536 v12797;v01143 v02067;v05092 v08562 v09515 v12760;v01185 v02067;v05190 v0856\
      2 v09543 v12760;v05183 v08549 v09569 v12807;v01222 v02167"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00866/m253 v01903/m281;v01016/m245 v02517/m271;v03953/\
    m1708 v05973/m1714 v05483/m1727 v09604/m1732;v00192/m12;v00792/m253 v01850/m281;v01051/m246 v0\
    2529/m271;v03914/m1708 v05992/m1714 v05446/m1726 v09571/m1733;v01037/m245 v02537/m272;v03959/m\
    1708 v05979/m1714 v05476/m1727 v09610/m1733;v00848/m254 v01919/m282;v03940/m1709 v05986/m1715 \
    v05464/m1727 v09597/m1733;v01240/m255 v02151/m283;v05176/m1711 v08543/m1718 v09536/m1729 v1279\
    7/m1735;v01143/m255 v02067/m283;v05092/m1711 v08562/m1718 v09515/m1729 v12760/m1735;v01185/m25\
    5 v02067/m284;v05190/m1711 v08562/m1719 v09543/m1729 v12760/m1736;v05183/m1711 v08549/m1718 v0\
    9569/m1729 v12807/m1735;v01222/m256 v02167/m283"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 039 from column 000. -/
def Row039From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 58) : Prop := Row039From000Test j = true

theorem Row039From000Tail : ∀ j : Fin 19, Row039From000Claim (indexAfter (n := 58) 39 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row039From000Test (indexAfter (n := 58) 39 j))
    (by checked_rfl)

theorem Row039From000Check : ∀ j : Fin 58, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 58) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block019.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows040From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00755 v01834;v03901 v05413 v06056 v09538;v00192;v0105\
    1 v02529;v00792 v01850;v03914 v05446 v05992 v09571;v00774 v01866;v03908 v05425 v06043 v09545;v\
    01071 v02548;v03920 v05432 v06017 v09564;v01845 v02624;v04494 v06210 v12320 v12546;v01882 v026\
    45;v04506 v06252 v12296 v12550;v01881 v02569;v04505 v06231 v12293 v12522;v04500 v06224 v12294 \
    v12551;v01898 v02679"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00755/m122 v01834/m155;v03901/m1672 v05413/m168\
      0 v06056/m1687 v09538/m1701;v00192/m8;v01051/m130 v02529/m167;v00792/m122 v01850/m155;v0\
      3914/m1672 v05446/m1680 v05992/m1687 v09571/m1701;v00774/m123 v01866/m156;v03908/m1673 v\
      05425/m1680 v06043/m1688 v09545/m1701;v01071/m130 v02548/m1671;v03920/m1672 v05432/m168\
      0 v06017/m1687 v09564/m1701;v01845/m135 v02624/m175;v04494/m1677 v06210/m1684 v12320/m16\
      92 v12546/m1703;v01882/m134 v02645/m175;v04506/m1675 v06252/m1684 v12296/m1691 v12550/m1\
      703;v01881/m135 v02569/m175;v04505/m1677 v06231/m1684 v12293/m1692 v12522/m1703;v04500/m\
      1880 v06224/m1684 v12294/m1884 v12551/m1705;v01898/m135 v02679/m175"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 040 from column 000. -/
def Row040From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 58) : Prop := Row040From000Test j = true

theorem Row040From000Tail : ∀ j : Fin 18, Row040From000Claim (indexAfter (n := 58) 40 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row040From000Test (indexAfter (n := 58) 40 j))
    (by checked_rfl)

theorem Row040From000Check : ∀ j : Fin 58, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 58) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16015 v16510 v16903 v18612 v16903 v18612 v24864 v272\
    90 v16524 v25132 v18631 v28272 v18631 v28272 v27300 v37215;v01051;v03914 v05992 v05446 v09571;\
    v03914 v05446 v05992 v09571;v16017 v16513 v16905 v18619 v16905 v18619 v24865 v27295 v16513 v25\
    133 v18619 v28273 v18619 v28273 v27295 v37216;v03908 v05419 v06043 v09517;v16016 v16511 v1689\
    7 v18613 v16904 v18614 v24858 v27291 v16522 v25127 v18626 v28258 v18628 v28266 v27298 v37207;v\
    03940 v05986 v05440 v09531;v16018 v16512 v16906 v18618 v16900 v18615 v24861 v27293 v16518 v251\
    29 v18623 v28268 v18617 v28261 v27294 v37210;v05176 v08543 v08315 v10034;v16415 v17767 v22145 \
    v22885 v18431 v19505 v28433 v29082 v22068 v32054 v28277 v38238 v25856 v32207 v37223 v40980;v05\
    092 v08562 v08255 v09999;v16417 v17770 v22150 v22891 v18435 v19512 v28441 v29091 v22053 v3204\
    3 v28262 v38244 v25844 v32193 v37213 v40985;v05190 v08562 v08303 v09894;v16420 v17770 v22152 v\
    22891 v18437 v19509 v28437 v29087 v22069 v32043 v28278 v38244 v25860 v32180 v37221 v40967;v164\
    16 v17768 v22146 v22886 v18433 v19507 v28434 v29083 v22070 v32052 v28262 v38234 v25857 v32205 \
    v37213 v40977;v05127 v08555 v08264 v09845"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16015/m1900 v16510/m1908 v16903/m1914 v18612/m1917 v\
    16903/m1921 v18612/m1924 v24864/m1927 v27290/m1932 v16524/m1938 v25132/m1943 v18631/m1952 v282\
    72/m1955 v18631/m1961 v28272/m1964 v27300/m1969 v37215/m1975;v01051/m246;v03914/m1881 v05992/m\
    1885 v05446/m1891 v09571/m1898;v03914/m831 v05446/m847 v05992/m1889 v09571/m1896;v16017/m1903 \
    v16513/m1908 v16905/m1915 v18619/m1917 v16905/m1922 v18619/m1924 v24865/m1929 v27295/m1932 v16\
    513/m1938 v25133/m1943 v18619/m1951 v28273/m1955 v18619/m1960 v28273/m1965 v27295/m1967 v37216\
    /m1977;v03908/m1879 v05419/m847 v06043/m1890 v09517/m1896;v16016/m1902 v16511/m1909 v16897/m19\
    14 v18613/m1918 v16904/m1921 v18614/m1924 v24858/m1928 v27291/m1934 v16522/m1939 v25127/m1944 \
    v18626/m1952 v28258/m1955 v18628/m1961 v28266/m1964 v27298/m1970 v37207/m1976;v03940/m1882 v05\
    986/m1886 v05440/m1892 v09531/m1897;v16018/m1901 v16512/m1910 v16906/m1914 v18618/m1917 v16900\
    /m1922 v18615/m1924 v24861/m1930 v27293/m1933 v16518/m1940 v25129/m1947 v18623/m1952 v28268/m1\
    956 v18617/m1961 v28261/m1965 v27294/m1970 v37210/m1978;v05176/m1883 v08543/m1887 v08315/m189\
    3 v10034/m1899;v16415/m1906 v17767/m1911 v22145/m1916 v22885/m1919 v18431/m1923 v19505/m1926 v\
    28433/m1931 v29082/m1937 v22068/m1941 v32054/m1948 v28277/m1953 v38238/m1958 v25856/m1963 v322\
    07/m1966 v37223/m1974 v40980/m1980;v05092/m1883 v08562/m1887 v08255/m1893 v09999/m1899;v16417/\
    m1906 v17770/m1911 v22150/m1916 v22891/m1919 v18435/m1923 v19512/m1926 v28441/m1931 v29091/m19\
    37 v22053/m1941 v32043/m1948 v28262/m1953 v38244/m1958 v25844/m1962 v32193/m1966 v37213/m1972 \
    v40985/m1980;v05190/m1883 v08562/m1888 v08303/m1893 v09894/m1899;v16420/m1906 v17770/m1913 v22\
    152/m1916 v22891/m1920 v18437/m1923 v19509/m1926 v28437/m1931 v29087/m1937 v22069/m1941 v32043\
    /m1950 v28278/m1953 v38244/m1959 v25860/m1963 v32180/m1966 v37221/m1971 v40967/m1979;v16416/m1\
    907 v17768/m1912 v22146/m1916 v22886/m1919 v18433/m1923 v19507/m1926 v28434/m1931 v29083/m193\
    7 v22070/m1942 v32052/m1949 v28262/m1954 v38234/m1958 v25857/m1963 v32205/m1966 v37213/m1973 v\
    40977/m1980;v05127/m1883 v08555/m1887 v08264/m1894 v09845/m1899"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 041 from column 000. -/
def Row041From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 58) : Prop := Row041From000Test j = true

theorem Row041From000Tail : ∀ j : Fin 17, Row041From000Claim (indexAfter (n := 58) 41 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row041From000Test (indexAfter (n := 58) 41 j))
    (by checked_rfl)

theorem Row041From000Check : ∀ j : Fin 58, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 58) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block019.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows040From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00023;v00169;v00227;v01016;v00258;v01071;v00205;v01\
    037;v00340;v01882;v00281;v01972;v00310;v01988;v01935;v00375"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00023/m1;v00169/m12;v00227/m8;v01016/m246;v002\
      58/m8;v01071/m246;v00205/m13;v01037/m246;v00340/m14;v01882/m247;v00281/m14;v01972/m247;v\
      00310/m15;v01988/m248;v01935/m247;v00375/m14"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 042 from column 000. -/
def Row042From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 58) : Prop := Row042From000Test j = true

theorem Row042From000Tail : ∀ j : Fin 16, Row042From000Claim (indexAfter (n := 58) 42 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row042From000Test (indexAfter (n := 58) 42 j))
    (by checked_rfl)

theorem Row042From000Check : ∀ j : Fin 58, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 58) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00755 v01834;v01016 v02517;v03901 v06056 v05413 v0\
    9538;v01071 v02548;v03920 v06017 v05432 v09564;v00774 v01866;v03908 v06043 v05425 v09545;v0114\
    3 v02067;v05092 v08562 v09515 v12760;v01109 v02030;v05071 v08622 v09510 v12747;v01122 v02051;v\
    05106 v08635 v09522 v12754;v05099 v08588 v09530 v12774;v01125 v02088"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00755/m253 v01834/m281;v01016/m246 v02517/m82\
      1;v03901/m1708 v06056/m1714 v05413/m1726 v09538/m1733;v01071/m246 v02548/m823;v03920/m17\
      08 v06017/m1714 v05432/m1726 v09564/m1733;v00774/m254 v01866/m282;v03908/m1709 v06043/m1\
      715 v05425/m1726 v09545/m1733;v01143/m255 v02067/m283;v05092/m1711 v08562/m1718 v09515/m\
      1729 v12760/m1735;v01109/m255 v02030/m283;v05071/m1711 v08622/m1718 v09510/m1729 v12747/\
      m1735;v01122/m255 v02051/m283;v05106/m1711 v08635/m1718 v09522/m1729 v12754/m1735;v05099\
      /m1711 v08588/m1718 v09530/m1730 v12774/m1735;v01125/m256 v02088/m283"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 043 from column 000. -/
def Row043From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 58) : Prop := Row043From000Test j = true

theorem Row043From000Tail : ∀ j : Fin 15, Row043From000Claim (indexAfter (n := 58) 43 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row043From000Test (indexAfter (n := 58) 43 j))
    (by checked_rfl)

theorem Row043From000Check : ∀ j : Fin 58, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 58) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block019.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows040From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00866 v01903;v03953 v05483 v05973 v09604;v00848 v\
    01919;v03940 v05464 v05986 v09597;v01037 v02537;v03959 v05476 v05979 v09610;v01882 v02645;v045\
    06 v06252 v12296 v12550;v01972 v02721;v04541 v06399 v12290 v12567;v01988 v02590;v04546 v06357 \
    v12299 v12529;v04529 v06329 v12311 v12583;v02009 v02742"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00866/m122 v01903/m155;v03953/m1672 v05483/m1681 \
    v05973/m1687 v09604/m1700;v00848/m123 v01919/m156;v03940/m1673 v05464/m1681 v05986/m1688 v0959\
    7/m1701;v01037/m131 v02537/m170;v03959/m1672 v05476/m1681 v05979/m1687 v09610/m1700;v01882/m13\
    4 v02645/m175;v04506/m1675 v06252/m1684 v12296/m1691 v12550/m1703;v01972/m134 v02721/m175;v045\
    41/m1675 v06399/m1684 v12290/m1691 v12567/m1703;v01988/m135 v02590/m175;v04546/m1677 v06357/m1\
    684 v12299/m1692 v12529/m1703;v04529/m1676 v06329/m1684 v12311/m1694 v12583/m1703;v02009/m134 \
    v02742/m175"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 044 from column 000. -/
def Row044From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 58) : Prop := Row044From000Test j = true

theorem Row044From000Tail : ∀ j : Fin 14, Row044From000Claim (indexAfter (n := 58) 44 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row044From000Test (indexAfter (n := 58) 44 j))
    (by checked_rfl)

theorem Row044From000Check : ∀ j : Fin 58, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 58) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16015 v16524 v16903 v18631 v16903 v18631 v24864 \
    v27300 v16510 v25132 v18612 v28272 v18612 v28272 v27290 v37215;v03940 v05440 v05986 v09531;v16\
    018 v16518 v16900 v18617 v16906 v18623 v24861 v27294 v16512 v25129 v18615 v28261 v18618 v2826\
    8 v27293 v37210;v03908 v06043 v05419 v09517;v16016 v16522 v16904 v18628 v16897 v18626 v24858 v\
    27298 v16511 v25127 v18614 v28266 v18613 v28258 v27291 v37207;v05092 v08562 v08255 v09999;v164\
    17 v17770 v22150 v22891 v18435 v19512 v28441 v29091 v22053 v32043 v28262 v38244 v25844 v32193 \
    v37213 v40985;v05071 v08622 v08229 v09985;v16427 v17780 v22175 v22914 v18457 v19547 v28477 v29\
    136 v22050 v32038 v28256 v38252 v25838 v32189 v37205 v40990;v05106 v08635 v08248 v09880;v1643\
    0 v17782 v22177 v22915 v18459 v19538 v28467 v29126 v22054 v32040 v28263 v38254 v25846 v32176 v\
    37214 v40969;v16423 v17775 v22157 v22897 v18448 v19527 v28449 v29100 v22055 v32042 v28259 v382\
    37 v25845 v32192 v37209 v40979;v05078 v08608 v08236 v09831"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16015/m1903 v16524/m1908 v16903/m1915 v18631/m19\
    18 v16903/m1922 v18631/m1925 v24864/m1929 v27300/m1936 v16510/m1938 v25132/m1946 v18612/m1951 \
    v28272/m1956 v18612/m1960 v28272/m1965 v27290/m1967 v37215/m1977;v03940/m1879 v05440/m848 v059\
    86/m1890 v09531/m1895;v16018/m1904 v16518/m1909 v16900/m1914 v18617/m1918 v16906/m1922 v18623/\
    m1925 v24861/m1928 v27294/m1936 v16512/m1939 v25129/m1944 v18615/m1951 v28261/m1955 v18618/m19\
    60 v28268/m1964 v27293/m1967 v37210/m1976;v03908/m1882 v06043/m1886 v05419/m1891 v09517/m1898;\
    v16016/m1905 v16522/m1910 v16904/m1915 v18628/m1918 v16897/m1922 v18626/m1925 v24858/m1930 v27\
    298/m1936 v16511/m1940 v25127/m1947 v18614/m1951 v28266/m1956 v18613/m1961 v28258/m1965 v27291\
    /m1968 v37207/m1978;v05092/m1883 v08562/m1887 v08255/m1893 v09999/m1899;v16417/m1906 v17770/m1\
    911 v22150/m1916 v22891/m1919 v18435/m1923 v19512/m1926 v28441/m1931 v29091/m1937 v22053/m194\
    1 v32043/m1948 v28262/m1953 v38244/m1958 v25844/m1962 v32193/m1966 v37213/m1972 v40985/m1980;v\
    05071/m1883 v08622/m1887 v08229/m1893 v09985/m1899;v16427/m1906 v17780/m1911 v22175/m1916 v229\
    14/m1919 v18457/m1923 v19547/m1926 v28477/m1931 v29136/m1937 v22050/m1941 v32038/m1948 v28256/\
    m1953 v38252/m1957 v25838/m1962 v32189/m1966 v37205/m1972 v40990/m1979;v05106/m1883 v08635/m18\
    87 v08248/m1893 v09880/m1899;v16430/m1906 v17782/m1911 v22177/m1916 v22915/m1919 v18459/m1923 \
    v19538/m1926 v28467/m1931 v29126/m1937 v22054/m1941 v32040/m1948 v28263/m1953 v38254/m1957 v25\
    846/m1962 v32176/m1966 v37214/m1972 v40969/m1979;v16423/m1907 v17775/m1912 v22157/m1916 v22897\
    /m1919 v18448/m1923 v19527/m1926 v28449/m1931 v29100/m1937 v22055/m1942 v32042/m1949 v28259/m1\
    953 v38237/m1957 v25845/m1962 v32192/m1966 v37209/m1972 v40979/m1979;v05078/m1883 v08608/m188\
    7 v08236/m1893 v09831/m1899"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 045 from column 000. -/
def Row045From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 58) : Prop := Row045From000Test j = true

theorem Row045From000Tail : ∀ j : Fin 13, Row045From000Claim (indexAfter (n := 58) 45 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row045From000Test (indexAfter (n := 58) 45 j))
    (by checked_rfl)

theorem Row045From000Check : ∀ j : Fin 58, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 58) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block019.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block019.Rows040From000

open EN.Certificate.ReplayGluingRows.Block019



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00829 v01977;v03933 v05426 v06036 v09524;v0110\
    6 v02551;v03947 v05433 v06011 v09531;v01861 v02700;v04500 v06217 v12294 v12523;v01935 v02755;v\
    04529 v06294 v12311 v12540;v01934 v02611;v04528 v06273 v12310 v12536;v04522 v06266 v12300 v125\
    30;v01951 v02758"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00829/m122 v01977/m155;v03933/m1672 v05426/m168\
    1 v06036/m1687 v09524/m1701;v01106/m130 v02551/m172;v03947/m1672 v05433/m1681 v06011/m1687 v09\
    531/m1701;v01861/m135 v02700/m175;v04500/m1677 v06217/m1684 v12294/m1695 v12523/m1705;v01935/m\
    134 v02755/m175;v04529/m1675 v06294/m1684 v12311/m1693 v12540/m1704;v01934/m135 v02611/m175;v0\
    4528/m1677 v06273/m1684 v12310/m1692 v12536/m1703;v04522/m1677 v06266/m1684 v12300/m1695 v1253\
    0/m1705;v01951/m135 v02758/m176"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 046 from column 000. -/
def Row046From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 58) : Prop := Row046From000Test j = true

theorem Row046From000Tail : ∀ j : Fin 12, Row046From000Claim (indexAfter (n := 58) 46 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row046From000Test (indexAfter (n := 58) 46 j))
    (by checked_rfl)

theorem Row046From000Check : ∀ j : Fin 58, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 58) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16020 v16516 v16898 v18614 v16898 v18614 v2485\
    7 v27291 v16521 v25126 v18625 v28257 v18625 v28257 v27297 v37206;v03947 v06011 v05433 v09531;v\
    16021 v16517 v16909 v18622 v16899 v18615 v24860 v27293 v16517 v25128 v18622 v28267 v18615 v282\
    59 v27293 v37209;v05183 v08549 v08327 v10041;v16416 v17768 v22147 v22887 v18432 v19506 v28435 \
    v29084 v22070 v32052 v28278 v38239 v25853 v32202 v37221 v40981;v05099 v08588 v08269 v10006;v16\
    423 v17775 v22163 v22902 v18442 v19520 v28456 v29108 v22055 v32042 v28264 v38249 v25841 v3219\
    1 v37211 v40989;v05204 v08588 v08310 v09901;v16426 v17775 v22165 v22902 v18444 v19517 v28452 v\
    29104 v22073 v32042 v28280 v38249 v25855 v32178 v37222 v40968;v16422 v17773 v22154 v22893 v184\
    40 v19515 v28443 v29093 v22076 v32051 v28263 v38235 v25854 v32201 v37214 v40978;v05134 v08581 \
    v08271 v09852"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16020/m1900 v16516/m1908 v16898/m1914 v18\
      614/m1918 v16898/m1921 v18614/m1925 v24857/m1927 v27291/m1936 v16521/m1938 v25126/m1943 \
      v18625/m1952 v28257/m1955 v18625/m1961 v28257/m1964 v27297/m1969 v37206/m1975;v03947/m18\
      82 v06011/m1886 v05433/m1892 v09531/m1898;v16021/m1905 v16517/m1910 v16909/m1915 v18622/\
      m1918 v16899/m1922 v18615/m1925 v24860/m1930 v27293/m1935 v16517/m1940 v25128/m1945 v186\
      22/m1952 v28267/m1955 v18615/m1961 v28259/m1965 v27293/m1970 v37209/m1978;v05183/m1883 v\
      08549/m1887 v08327/m1893 v10041/m1899;v16416/m1906 v17768/m1911 v22147/m1916 v22887/m191\
      9 v18432/m1923 v19506/m1926 v28435/m1931 v29084/m1937 v22070/m1941 v32052/m1948 v28278/m\
      1954 v38239/m1958 v25853/m1963 v32202/m1966 v37221/m1974 v40981/m1980;v05099/m1883 v0858\
      8/m1887 v08269/m1893 v10006/m1899;v16423/m1906 v17775/m1911 v22163/m1916 v22902/m1919 v1\
      8442/m1923 v19520/m1926 v28456/m1931 v29108/m1937 v22055/m1941 v32042/m1948 v28264/m195\
      3 v38249/m1958 v25841/m1962 v32191/m1966 v37211/m1972 v40989/m1980;v05204/m1883 v08588/m\
      1888 v08310/m1893 v09901/m1899;v16426/m1906 v17775/m1913 v22165/m1916 v22902/m1920 v1844\
      4/m1923 v19517/m1926 v28452/m1931 v29104/m1937 v22073/m1941 v32042/m1950 v28280/m1953 v3\
      8249/m1959 v25855/m1962 v32178/m1966 v37222/m1972 v40968/m1979;v16422/m1906 v17773/m191\
      1 v22154/m1916 v22893/m1919 v18440/m1923 v19515/m1926 v28443/m1931 v29093/m1937 v22076/m\
      1941 v32051/m1948 v28263/m1954 v38235/m1958 v25854/m1963 v32201/m1966 v37214/m1973 v4097\
      8/m1980;v05134/m1883 v08581/m1887 v08271/m1894 v09852/m1899"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 047 from column 000. -/
def Row047From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 58) : Prop := Row047From000Test j = true

theorem Row047From000Tail : ∀ j : Fin 11, Row047From000Claim (indexAfter (n := 58) 47 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row047From000Test (indexAfter (n := 58) 47 j))
    (by checked_rfl)

theorem Row047From000Check : ∀ j : Fin 58, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 58) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block019.Rows040From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block019 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block019



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block019.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block019.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block019.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block019.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block019.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block019.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block019.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block019.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block019
end
end
