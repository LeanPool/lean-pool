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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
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
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P006
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P004
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block022Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock022.B0003

/-! Check gluing witnesses and assemble the verified table for block 022. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock022.B0000 -/
section
/- ENReplay.Batches.GluingBlock022.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows000From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v00514;v01351;v01388;v02620\
      \x3bv02565;v02641;v02696;v02662;v02675;v01694;v01726;v01710;v01738;v00027;v00114;v00802;\
      v00056;v00138;v00823;v00141;v00765;v00839;v00941;v00957"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v00514/m16;v01351/m864;v01388/m863;v02620/m1294;v02565/m1294;v02641/m1294;v026\
      96/m1294;v02662/m1295;v02675/m1294;v01694/m357;v01726/m357;v01710/m357;v01738/m357;v0002\
      7/m0;v00114/m2;v00802/m2977;v00056/m0;v00138/m2;v00823/m2977;v00141/m3;v00765/m2977;v008\
      39/m2977;v00941/m59;v00957/m59"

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
    3;v00489;v00610;v00575;v00540;v00658;v00634;v00502;v01293;v01309;v02565;v02552;v02586;v02607;v\
    02565;v02586;v01726;v01694;v01738;v01710;v00056;v00138;v00823;v00027;v00114;v00802;v00141;v007\
    65;v00839;v00957;v00941"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m1;v00\
    215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v00017/m1;v0\
    0161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v00470/m20;v00513/m\
    21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v00502/m20;v01293/m863;v0\
    1309/m863;v02565/m1294;v02552/m1295;v02586/m1294;v02607/m1295;v02565/m1295;v02586/m1295;v01726\
    /m357;v01694/m359;v01738/m1298;v01710/m359;v00056/m0;v00138/m2;v00823/m2977;v00027/m1;v00114/m\
    4;v00802/m2978;v00141/m6;v00765/m2978;v00839/m2978;v00957/m59;v00941/m61"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows000From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v00521;v01354;v01394;v02635;v02580;v02656;v02711;v02669;\
    v02690;v01698;v01730;v01713;v01741;v00037;v00127;v00817;v00062;v00151;v00834;v00153;v00780;v00\
    854;v00952;v00965"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/\
      m8;v00190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;\
      v00200/m12;v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;\
      v00490/m21;v00514/m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v00521/m19;\
      v01354/m864;v01394/m863;v02635/m1294;v02580/m1294;v02656/m1294;v02711/m1294;v02669/m1295\
      \x3bv02690/m1294;v01698/m357;v01730/m357;v01713/m1298;v01741/m1299;v00037/m0;v00127/m2;v\
      00817/m2977;v00062/m0;v00151/m2;v00834/m2977;v00153/m3;v00780/m2977;v00854/m2977;v00952/\
      m59;v00965/m59"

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
      1 v01791;v01462 v01759;v01578 v01807;v01599 v01819;v01354 v01741;v05026 v07425 v09781 v1\
      0949;v05030 v07462 v09770 v10967;v05539 v07781 v09904 v11170;v05497 v07723 v09862 v11128\
      \x3bv05546 v07755 v09813 v11089;v05574 v07801 v09939 v11183;v05560 v07794 v09932 v11176;\
      v05567 v07815 v09918 v11189;v07407 v10929 v10929 v11761;v07420 v10933 v10933 v11764;v074\
      13 v10933 v10939 v11764;v07425 v10946 v10949 v11769;v00126;v00727 v00947;v03811 v04023 v\
      04098 v04596;v00150;v00738 v00961;v03817 v04030 v04104 v04602;v00741 v00914;v03800 v0397\
      9 v04079 v04571;v03823 v04043 v04109 v04613;v03854 v04180 v04180 v04669;v03859 v04186 v0\
      4186 v04674"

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
      819/m76;v01354/m55 v01741/m71;v05026/m2561 v07425/m2983 v09781/m2573 v10949/m2998;v05030\
      /m2561 v07462/m2565 v09770/m2572 v10967/m2578;v05539/m2980 v07781/m2985 v09904/m2993 v11\
      170/m3001;v05497/m2980 v07723/m2985 v09862/m2993 v11128/m3001;v05546/m2980 v07755/m2985 \
      v09813/m2993 v11089/m3001;v05574/m2980 v07801/m2985 v09939/m2993 v11183/m3001;v05560/m29\
      80 v07794/m2985 v09932/m2993 v11176/m3001;v05567/m2980 v07815/m2985 v09918/m2993 v11189/\
      m3001;v07407/m2981 v10929/m2987 v10929/m2996 v11761/m3006;v07420/m2981 v10933/m2987 v109\
      33/m2994 v11764/m3003;v07413/m2981 v10933/m2991 v10939/m2996 v11764/m3006;v07425/m2981 v\
      10946/m2987 v10949/m2996 v11769/m3006;v00126/m2;v00727/m27 v00947/m59;v03811/m3011 v0402\
      3/m3017 v04098/m3021 v04596/m3025;v00150/m2;v00738/m27 v00961/m59;v03817/m3011 v04030/m3\
      017 v04104/m3021 v04602/m3025;v00741/m29 v00914/m60;v03800/m3011 v03979/m3017 v04079/m30\
      22 v04571/m3026;v03823/m3011 v04043/m3017 v04109/m3022 v04613/m3026;v03854/m489 v04180/m\
      3019 v04180/m497 v04669/m3029;v03859/m489 v04186/m3019 v04186/m497 v04674/m3029"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows000From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v00503;v01296;v01315;v02580;v02559;v02601;v02614;v0\
      2575;v02596;v01730;v01698;v01741;v01713;v00062;v00151;v00834;v00037;v00127;v00817;v00153\
      \x3bv00780;v00854;v00965;v00952"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v00503/m22;v01296/m864;v01315\
      /m863;v02580/m1294;v02559/m1295;v02601/m1294;v02614/m1295;v02575/m1295;v02596/m1295;v017\
      30/m357;v01698/m359;v01741/m1298;v01713/m1299;v00062/m0;v00151/m2;v00834/m2977;v00037/m1\
      \x3bv00127/m4;v00817/m2978;v00153/m6;v00780/m2978;v00854/m2978;v00965/m59;v00952/m61"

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
      9;v01599 v01819;v01578 v01807;v01336 v01730;v04994 v07420 v09747 v10933;v05001 v07432 v0\
      9747 v10939;v05497 v07723 v09862 v11128;v05490 v07711 v09855 v11115;v05504 v07717 v0980\
      6 v11082;v05532 v07736 v09897 v11149;v05518 v07730 v09890 v11135;v05525 v07743 v09876 v1\
      1156;v07420 v10933 v10933 v11764;v07407 v10929 v10929 v11761;v07425 v10946 v10949 v11769\
      \x3bv07413 v10933 v10939 v11764;v00150;v00738 v00961;v03817 v04030 v04104 v04602;v00126;\
      v00727 v00947;v03811 v04023 v04098 v04596;v00741 v00914;v03800 v03979 v04079 v04571;v038\
      23 v04043 v04109 v04613;v03859 v04186 v04186 v04674;v03854 v04180 v04180 v04669"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m6;v00\
    802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m65;v00904/m4\
    7 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;v00749/m49 v01272\
    /m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;v00892/m51 v01462/m69;v\
    00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;v01351/m56 v01738/m73;v01330/\
    m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;v01462/m58 v01759/m78;v01599/m58 v0\
    1819/m78;v01578/m58 v01807/m78;v01336/m56 v01730/m73;v04994/m2979 v07420/m2565 v09747/m2573 v1\
    0933/m2999;v05001/m2979 v07432/m2565 v09747/m2572 v10939/m2999;v05497/m2980 v07723/m2985 v0986\
    2/m2993 v11128/m3001;v05490/m2980 v07711/m2985 v09855/m2993 v11115/m3001;v05504/m2980 v07717/m\
    2985 v09806/m2993 v11082/m3001;v05532/m2980 v07736/m2985 v09897/m2993 v11149/m3001;v05518/m298\
    0 v07730/m2985 v09890/m2993 v11135/m3001;v05525/m2980 v07743/m2985 v09876/m2993 v11156/m3001;v\
    07420/m2981 v10933/m2987 v10933/m2994 v11764/m3003;v07407/m2982 v10929/m2988 v10929/m2997 v117\
    61/m3007;v07425/m2982 v10946/m2988 v10949/m2997 v11769/m3009;v07413/m2982 v10933/m2992 v10939/\
    m2997 v11764/m3007;v00150/m2;v00738/m27 v00961/m59;v03817/m3011 v04030/m3017 v04104/m3021 v046\
    02/m3025;v00126/m4;v00727/m30 v00947/m61;v03811/m3013 v04023/m3018 v04098/m3023 v04596/m3027;v\
    00741/m2976 v00914/m62;v03800/m3013 v03979/m3018 v04079/m3024 v04571/m3028;v03823/m3013 v04043\
    /m3018 v04109/m3024 v04613/m3028;v03859/m489 v04186/m3019 v04186/m497 v04674/m3029;v03854/m49\
    1 v04180/m3020 v04180/m498 v04669/m3030"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows000From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541;v009\
    57 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;v00839 v01351;\
    v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v01309 v01710;v01388 v01\
    738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v01819;v01636 v01819;v0139\
    4 v01741;v05030 v07425 v09770 v10946;v05051 v07462 v09781 v10949;v05553 v07788 v09911 v11128;v\
    05511 v07723 v09869 v11122;v05588 v07755 v09820 v11082;v05637 v07808 v09974 v11149;v05623 v077\
    94 v09967 v11142;v05630 v07815 v09953 v11163;v07432 v10939 v10939 v11764;v07432 v10939 v10939 \
    v11764;v07462 v10949 v10967 v11769;v07462 v10949 v10967 v11769;v00150;v00738 v00910;v03817 v04\
    004 v04079 v04571;v00150;v00738 v00910;v03817 v04004 v04079 v04571;v00741 v00896;v03800 v0397\
    3 v04074 v04566;v03823 v04017 v04092 v04590;v03859 v04161 v04161 v04652;v03859 v04161 v04161 v\
    04652"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m\
      64;v00839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m\
      66;v00969/m46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67\
      \x3bv00839/m50 v01351/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/\
      m70;v00969/m53 v01599/m70;v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/\
      m74;v01388/m56 v01738/m75;v01557/m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/\
      m79;v01636/m57 v01819/m79;v01636/m58 v01819/m80;v01394/m56 v01741/m75;v05030/m2979 v0742\
      5/m2984 v09770/m2573 v10946/m2579;v05051/m2561 v07462/m2566 v09781/m2572 v10949/m3000;v0\
      5553/m2980 v07788/m2985 v09911/m2993 v11128/m3002;v05511/m2980 v07723/m2986 v09869/m299\
      3 v11122/m3001;v05588/m2980 v07755/m2986 v09820/m2993 v11082/m3002;v05637/m2980 v07808/m\
      2986 v09974/m2993 v11149/m3002;v05623/m2980 v07794/m2986 v09967/m2993 v11142/m3002;v0563\
      0/m2980 v07815/m2986 v09953/m2993 v11163/m3002;v07432/m2981 v10939/m2987 v10939/m2994 v1\
      1764/m3004;v07432/m2982 v10939/m2988 v10939/m2995 v11764/m3005;v07462/m2981 v10949/m298\
      9 v10967/m2996 v11769/m3010;v07462/m2982 v10949/m2990 v10967/m2997 v11769/m3008;v00150/m\
      3;v00738/m28 v00910/m59;v03817/m3012 v04004/m3017 v04079/m3021 v04571/m3025;v00150/m7;v0\
      0738/m33 v00910/m61;v03817/m3015 v04004/m3018 v04079/m3023 v04571/m3027;v00741/m35 v0089\
      6/m59;v03800/m3014 v03973/m3017 v04074/m3021 v04566/m3025;v03823/m3014 v04017/m3017 v040\
      92/m3021 v04590/m3025;v03859/m3016 v04161/m3019 v04161/m497 v04652/m3029;v03859/m620 v04\
      161/m3020 v04161/m498 v04652/m3030"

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
      0544;v00638;v00659;v00517;v01361;v01398;v02623;v02568;v02644;v02699;v02665;v02678;v01705\
      \x3bv01733;v01721;v01745;v00031;v00120;v00805;v00057;v00142;v00824;v00147;v00768;v00842;\
      v00944;v00958"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v00517/m16;v01361/m864;v01398/m863;v02623/m1294;v02568/m1294;v02644/m1294;v0269\
    9/m1294;v02665/m1294;v02678/m1294;v01705/m357;v01733/m359;v01721/m357;v01745/m1299;v00031/m0;v\
    00120/m2;v00805/m2977;v00057/m1;v00142/m4;v00824/m2978;v00147/m3;v00768/m2977;v00842/m2977;v00\
    944/m59;v00958/m61"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows008From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v01120 v0\
    2049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v02620;v0186\
    4 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v02565;v01351 v02662;v\
    02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v01361 v02665;v04234 v062\
    42 v07612 v10300;v04238 v06319 v07581 v10333;v06207 v12545 v10276 v14678;v06228 v12521 v10293 \
    v14659;v06249 v12549 v10293 v14659;v06214 v12521 v10281 v14659;v06242 v12556 v10300 v14681;v06\
    235 v12559 v10288 v14670;v04318 v07781 v07781 v11170;v04336 v07801 v07801 v11183;v04324 v0772\
    3 v07788 v11128;v04342 v07794 v07808 v11176;v00167;v00750 v01275;v04694 v05012 v05409 v06256;v\
    00200;v00766 v01312;v04706 v05019 v05421 v06263;v00768 v01296;v04701 v04994 v05416 v06214;v047\
    20 v05030 v05435 v06291;v04751 v05539 v05539 v06710;v04764 v05553 v05553 v06716"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v01361/m143 v02665/m179;v04234/m2586 v06242/m2596 v07612/m2607 v1030\
    0/m2619;v04238/m2586 v06319/m2596 v07581/m2608 v10333/m2619;v06207/m3032 v12545/m3042 v10276/m\
    3048 v14678/m3055;v06228/m3032 v12521/m3039 v10293/m3048 v14659/m3055;v06249/m3032 v12549/m303\
    9 v10293/m3049 v14659/m3056;v06214/m3032 v12521/m3042 v10281/m3049 v14659/m3061;v06242/m3032 v\
    12556/m3042 v10300/m3048 v14681/m3059;v06235/m3032 v12559/m3039 v10288/m3048 v14670/m3059;v043\
    18/m3035 v07781/m3045 v07781/m3052 v11170/m3064;v04336/m3035 v07801/m3045 v07801/m3052 v11183/\
    m3064;v04324/m3035 v07723/m3045 v07788/m3052 v11128/m3064;v04342/m3035 v07794/m3045 v07808/m30\
    52 v11176/m3064;v00167/m9;v00750/m40 v01275/m151;v04694/m3068 v05012/m3075 v05409/m3081 v06256\
    /m3086;v00200/m8;v00766/m40 v01312/m151;v04706/m3068 v05019/m3075 v05421/m3081 v06263/m3086;v0\
    0768/m41 v01296/m151;v04701/m3068 v04994/m3075 v05416/m3082 v06214/m3086;v04720/m3068 v05030/m\
    3075 v05435/m3081 v06291/m3086;v04751/m622 v05539/m3078 v05539/m629 v06710/m3088;v04764/m622 v\
    05553/m3078 v05553/m629 v06716/m3088"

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
    06;v01300;v01319;v02568;v02555;v02589;v02610;v02571;v02592;v01733;v01701;v01745;v01717;v00057;\
    v00142;v00824;v00028;v00117;v00803;v00142;v00766;v00840;v00958;v00942"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052/m0;v\
    00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m14;v00490/m\
    17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m24;v00635/m24;v00\
    506/m20;v01300/m863;v01319/m863;v02568/m1294;v02555/m1294;v02589/m1294;v02610/m1294;v02571/m12\
    95;v02592/m1295;v01733/m359;v01701/m359;v01745/m359;v01717/m359;v00057/m1;v00142/m4;v00824/m29\
    78;v00028/m1;v00117/m4;v00803/m2978;v00142/m6;v00766/m2978;v00840/m2978;v00958/m61;v00942/m61"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows008From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v0\
      2165;v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717\
      \x3bv01975 v02586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;\
      v02107 v03034;v02239 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v01437 v02699;v042\
      16 v06214 v07601 v10281;v04222 v06263 v07570 v10314;v06228 v12521 v10293 v14659;v06333 v\
      12516 v10373 v14649;v06354 v12528 v10387 v14654;v06270 v12535 v10340 v14675;v06347 v1252\
      1 v10380 v14659;v06340 v12528 v10359 v14654;v04336 v07801 v07801 v11183;v04360 v07841 v0\
      7841 v11230;v04342 v07736 v07808 v11149;v04366 v07828 v07848 v11209;v00200;v00766 v01312\
      \x3bv04706 v05019 v05421 v06263;v00235;v00803 v01375;v04727 v05044 v05449 v06298;v00824 \
      v01315;v04706 v05001 v05421 v06221;v04732 v05051 v05459 v06326;v04764 v05553 v05553 v067\
      16;v04816 v05616 v05616 v06741"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v01437\
    /m143 v02699/m179;v04216/m2587 v06214/m2596 v07601/m2608 v10281/m2618;v04222/m2587 v06263/m259\
    6 v07570/m2608 v10314/m2619;v06228/m3032 v12521/m3039 v10293/m3048 v14659/m3055;v06333/m3032 v\
    12516/m3040 v10373/m3048 v14649/m3058;v06354/m3032 v12528/m3039 v10387/m3048 v14654/m3055;v062\
    70/m3032 v12535/m3042 v10340/m3049 v14675/m3058;v06347/m3032 v12521/m3040 v10380/m3048 v14659/\
    m3058;v06340/m3032 v12528/m3040 v10359/m3048 v14654/m3058;v04336/m3035 v07801/m3045 v07801/m30\
    52 v11183/m3064;v04360/m3035 v07841/m3045 v07841/m3052 v11230/m3064;v04342/m3036 v07736/m3045 \
    v07808/m3053 v11149/m3064;v04366/m3035 v07828/m3045 v07848/m3052 v11209/m3064;v00200/m8;v00766\
    /m40 v01312/m151;v04706/m3068 v05019/m3075 v05421/m3081 v06263/m3086;v00235/m8;v00803/m40 v013\
    75/m151;v04727/m3068 v05044/m3075 v05449/m3082 v06298/m3086;v00824/m40 v01315/m152;v04706/m306\
    9 v05001/m3075 v05421/m3082 v06221/m3086;v04732/m3069 v05051/m3075 v05459/m3081 v06326/m3086;v\
    04764/m622 v05553/m3078 v05553/m629 v06716/m3088;v04816/m622 v05616/m3078 v05616/m629 v06741/m\
    3088"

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
    65 v02903;v02065 v02882;v02181 v02979;v01398 v02678;v04238 v06235 v07581 v10288;v04251 v06312 \
    v07577 v10319;v06221 v12549 v10281 v14659;v06305 v12538 v10326 v14666;v06326 v12582 v10340 v14\
    675;v06263 v12528 v10314 v14654;v06319 v12559 v10333 v14670;v06312 v12578 v10319 v14666;v0433\
    0 v07755 v07755 v11089;v04354 v07768 v07768 v11102;v04330 v07717 v07755 v11082;v04354 v07762 v\
    07768 v11095;v00190;v00787 v01333;v04713 v05037 v05442 v06284;v00256;v00840 v01391;v04732 v050\
    55 v05459 v06319;v00842 v01357;v04720 v05008 v05435 v06242;v04746 v05055 v05485 v06389;v04770 \
    v05574 v05574 v06729;v04822 v05637 v05637 v06754"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v01398/m144 v02678/m179;v042\
    38/m3031 v06235/m2596 v07581/m2609 v10288/m2619;v04251/m2586 v06312/m2596 v07577/m2607 v10319/\
    m2619;v06221/m3032 v12549/m3042 v10281/m3048 v14659/m3060;v06305/m3032 v12538/m3040 v10326/m30\
    48 v14666/m3057;v06326/m3032 v12582/m3042 v10340/m3048 v14675/m3057;v06263/m3032 v12528/m3042 \
    v10314/m3048 v14654/m3060;v06319/m3032 v12559/m3041 v10333/m3048 v14670/m3057;v06312/m3032 v12\
    578/m3042 v10319/m3048 v14666/m3059;v04330/m3035 v07755/m3045 v07755/m3052 v11089/m3064;v04354\
    /m3035 v07768/m3045 v07768/m3052 v11102/m3064;v04330/m3036 v07717/m3045 v07755/m3053 v11082/m3\
    064;v04354/m3036 v07762/m3045 v07768/m3053 v11095/m3064;v00190/m9;v00787/m40 v01333/m151;v0471\
    3/m3068 v05037/m3075 v05442/m3081 v06284/m3086;v00256/m9;v00840/m40 v01391/m151;v04732/m3068 v\
    05055/m3075 v05459/m3082 v06319/m3086;v00842/m41 v01357/m152;v04720/m3069 v05008/m3075 v05435/\
    m3082 v06242/m3086;v04746/m3068 v05055/m3076 v05485/m3082 v06389/m3086;v04770/m622 v05574/m307\
    8 v05574/m629 v06729/m3088;v04822/m622 v05637/m3078 v05637/m629 v06754/m3088"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock022.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows008From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v02610 v03177;v06270 v09118 v10340 v11223;v06305 v09135 v10326 v11236;\
    v09612 v12874 v13458 v14826;v09619 v12836 v13479 v14734;v09624 v12887 v13498 v14787;v09638 v12\
    908 v13472 v14844;v09652 v12894 v13491 v14837;v09659 v12901 v13484 v14851;v07711 v11115 v1111\
    5 v11787;v07730 v11135 v11135 v11809;v07723 v11122 v11128 v11793;v07736 v11142 v11149 v11815;v\
    00289;v00877 v01523;v04782 v05304 v05581 v06508;v00348;v00905 v01560;v04795 v05311 v05588 v065\
    15;v00907 v01544;v04757 v05227 v05546 v06466;v04802 v05325 v05609 v06543;v04852 v05740 v05740 \
    v06910;v04868 v05752 v05752 v06916"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v02610/m145 v03177/m181;v06270/m2589 v09118/m2599 \
    v10340/m2611 v11223/m2621;v06305/m2589 v09135/m2597 v10326/m2610 v11236/m2620;v09612/m3033 v12\
    874/m3043 v13458/m3050 v14826/m3062;v09619/m3033 v12836/m3043 v13479/m3050 v14734/m3062;v09624\
    /m3033 v12887/m3043 v13498/m3050 v14787/m3062;v09638/m3033 v12908/m3043 v13472/m3050 v14844/m3\
    062;v09652/m3033 v12894/m3043 v13491/m3050 v14837/m3062;v09659/m3033 v12901/m3043 v13484/m305\
    0 v14851/m3062;v07711/m3037 v11115/m3046 v11115/m3054 v11787/m3065;v07730/m3037 v11135/m3046 v\
    11135/m3054 v11809/m3065;v07723/m3037 v11122/m3046 v11128/m3054 v11793/m3065;v07736/m3037 v111\
    42/m3046 v11149/m3054 v11815/m3065;v00289/m10;v00877/m42 v01523/m153;v04782/m3070 v05304/m307\
    7 v05581/m3083 v06508/m3087;v00348/m10;v00905/m42 v01560/m153;v04795/m3070 v05311/m3077 v05588\
    /m3083 v06515/m3087;v00907/m119 v01544/m153;v04757/m3070 v05227/m3077 v05546/m3083 v06466/m308\
    7;v04802/m3070 v05325/m3077 v05609/m3083 v06543/m3087;v04852/m3072 v05740/m3079 v05740/m3084 v\
    06910/m3089;v04868/m3072 v05752/m3079 v05752/m3084 v06916/m3089"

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
    ";;;;;;;;;;;;;v01620 v02361;v01557 v02308;v01636 v02372;v00329;v01864 v02641;v00399;v01832 v026\
    20;v01848 v02696;v02436 v02945;v02420 v02924;v02449 v02840;v02461 v03000;v02565 v03126;v02620 \
    v03218;v02662 v03176;v02696 v03234;v02819 v03372;v02924 v03464;v02840 v03307;v02958 v03422;v03\
    000 v03480;v02699 v03235;v06214 v09094 v10281 v11203;v06221 v09099 v10281 v11209;v09619 v1283\
    6 v13479 v14734;v09612 v12830 v13458 v14720;v09631 v12843 v13505 v14727;v09652 v12861 v13491 v\
    14766;v09638 v12849 v13472 v14759;v09645 v12855 v13465 v14773;v07730 v11135 v11135 v11809;v078\
    22 v11196 v11196 v11822;v07794 v11142 v11176 v11815;v07828 v11203 v11209 v11827;v00348;v00905 \
    v01560;v04795 v05311 v05588 v06515;v00411;v00942 v01623;v04816 v05339 v05616 v06550;v00958 v01\
    563;v04764 v05234 v05553 v06473;v04822 v05353 v05637 v06578;v04868 v05752 v05752 v06916;v0488\
    6 v05780 v05780 v06941"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v003\
      29/m10;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m17\
      3;v02436/m138 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v0\
      3000/m178;v02565/m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696\
      /m145 v03234/m181;v02819/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m18\
      6;v02958/m149 v03422/m188;v03000/m149 v03480/m186;v02699/m145 v03235/m181;v06214/m2589 v\
      09094/m2597 v10281/m2611 v11203/m2620;v06221/m2589 v09099/m2597 v10281/m2610 v11209/m262\
      0;v09619/m3033 v12836/m3043 v13479/m3050 v14734/m3062;v09612/m3034 v12830/m3043 v13458/m\
      3051 v14720/m3062;v09631/m3034 v12843/m3043 v13505/m3051 v14727/m3062;v09652/m3034 v1286\
      1/m3043 v13491/m3051 v14766/m3062;v09638/m3034 v12849/m3043 v13472/m3051 v14759/m3062;v0\
      9645/m3034 v12855/m3043 v13465/m3051 v14773/m3062;v07730/m3037 v11135/m3046 v11135/m305\
      4 v11809/m3065;v07822/m3037 v11196/m3046 v11196/m3054 v11822/m3065;v07794/m3037 v11142/m\
      3047 v11176/m3054 v11815/m3067;v07828/m3037 v11203/m3046 v11209/m3054 v11827/m3065;v0034\
      8/m10;v00905/m42 v01560/m153;v04795/m3070 v05311/m3077 v05588/m3083 v06515/m3087;v00411/\
      m10;v00942/m42 v01623/m153;v04816/m3070 v05339/m3077 v05616/m3083 v06550/m3087;v00958/m4\
      2 v01563/m154;v04764/m3070 v05234/m3077 v05553/m3083 v06473/m3087;v04822/m3070 v05353/m3\
      077 v05637/m3083 v06578/m3087;v04868/m3072 v05752/m3079 v05752/m3084 v06916/m3089;v04886\
      /m3073 v05780/m3080 v05780/m3085 v06941/m3089"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows008From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v01917 v02\
    607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v03126;v0267\
    5 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409;v02979 v03422;v\
    02754 v03177;v06291 v09118 v10326 v11142;v06326 v09135 v10340 v11149;v09631 v12881 v13505 v147\
    02;v09624 v12836 v13498 v14688;v09673 v12887 v13606 v14695;v09692 v12915 v13585 v14713;v09678 \
    v12894 v13578 v14709;v09685 v12901 v13545 v14713;v07743 v11156 v11156 v11799;v07835 v11216 v11\
    216 v11809;v07815 v11163 v11189 v11804;v07854 v11223 v11236 v11815;v00317;v00893 v01465;v0478\
    9 v05269 v05504 v06417;v00348;v00905 v01486;v04795 v05276 v05511 v06424;v00907 v01468;v04757 v\
    05220 v05497 v06410;v04802 v05290 v05532 v06452;v04863 v05705 v05705 v06824;v04868 v05712 v057\
    12 v06830"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v02586/m1\
    73;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m178;v02436/m\
    140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v03110/m181;v02641\
    /m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v02840/m149 v03356/m186;v029\
    45/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m187;v02979/m150 v03422/m187;v0\
    2754/m145 v03177/m182;v06291/m2589 v09118/m3038 v10326/m2611 v11142/m2620;v06326/m2589 v09135/\
    m2598 v10340/m2610 v11149/m2620;v09631/m3033 v12881/m3043 v13505/m3050 v14702/m3062;v09624/m30\
    34 v12836/m3044 v13498/m3051 v14688/m3062;v09673/m3033 v12887/m3044 v13606/m3050 v14695/m3062;\
    v09692/m3034 v12915/m3044 v13585/m3050 v14713/m3062;v09678/m3034 v12894/m3044 v13578/m3051 v14\
    709/m3062;v09685/m3034 v12901/m3044 v13545/m3051 v14713/m3063;v07743/m3037 v11156/m3046 v11156\
    /m3054 v11799/m3065;v07835/m3037 v11216/m3046 v11216/m3054 v11809/m3066;v07815/m3037 v11163/m3\
    047 v11189/m3054 v11804/m3067;v07854/m3037 v11223/m3047 v11236/m3054 v11815/m3066;v00317/m10;v\
    00893/m42 v01465/m153;v04789/m3070 v05269/m3077 v05504/m3083 v06417/m3087;v00348/m11;v00905/m1\
    20 v01486/m153;v04795/m3071 v05276/m3077 v05511/m3083 v06424/m3087;v00907/m121 v01468/m154;v04\
    757/m3071 v05220/m3077 v05497/m3083 v06410/m3087;v04802/m3071 v05290/m3077 v05532/m3083 v06452\
    /m3087;v04863/m3072 v05705/m3080 v05705/m3085 v06824/m3089;v04868/m3074 v05712/m3080 v05712/m3\
    085 v06830/m3089"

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
    ";;;;;;;;;;;;;;;v01678 v02404;v00364;v01991 v02738;v00423;v01885 v02675;v01938 v02751;v02461 v0\
    3000;v02477 v02979;v02477 v02903;v02505 v03076;v02586 v03197;v02675 v03246;v02641 v03197;v0275\
    1 v03246;v02882 v03443;v02979 v03492;v02903 v03323;v03034 v03443;v03076 v03492;v02757 v03247;v\
    06277 v09105 v10319 v11095;v06312 v09130 v10319 v11102;v09645 v12922 v13465 v14794;v09659 v128\
    68 v13484 v14752;v09685 v12954 v13545 v14801;v09713 v13017 v13526 v14819;v09725 v12979 v13538 \
    v14805;v09739 v12998 v13533 v14812;v07717 v11082 v11082 v11776;v07762 v11095 v11095 v11782;v07\
    755 v11082 v11089 v11776;v07768 v11095 v11102 v11782;v00383;v00926 v01581;v04809 v05332 v0560\
    2 v06536;v00435;v00970 v01639;v04828 v05360 v05630 v06571;v00972 v01605;v04776 v05255 v05567 v\
    06494;v04840 v05395 v05672 v06641;v04874 v05773 v05773 v06929;v04890 v05790 v05790 v06954"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v02757/m146 v03247/m183;v\
    06277/m2589 v09105/m2599 v10319/m2611 v11095/m2621;v06312/m2589 v09130/m2597 v10319/m2610 v111\
    02/m2620;v09645/m3033 v12922/m3043 v13465/m3050 v14794/m3063;v09659/m3034 v12868/m3043 v13484/\
    m3051 v14752/m3062;v09685/m3033 v12954/m3043 v13545/m3050 v14801/m3062;v09713/m3033 v13017/m30\
    43 v13526/m3050 v14819/m3063;v09725/m3034 v12979/m3043 v13538/m3050 v14805/m3063;v09739/m3033 \
    v12998/m3043 v13533/m3050 v14812/m3063;v07717/m3037 v11082/m3046 v11082/m3054 v11776/m3065;v07\
    762/m3037 v11095/m3046 v11095/m3054 v11782/m3065;v07755/m3037 v11082/m3047 v11089/m3054 v11776\
    /m3067;v07768/m3037 v11095/m3047 v11102/m3054 v11782/m3067;v00383/m10;v00926/m42 v01581/m153;v\
    04809/m3070 v05332/m3077 v05602/m3083 v06536/m3087;v00435/m10;v00970/m42 v01639/m153;v04828/m3\
    070 v05360/m3077 v05630/m3083 v06571/m3087;v00972/m119 v01605/m154;v04776/m3070 v05255/m3077 v\
    05567/m3083 v06494/m3087;v04840/m3070 v05395/m3077 v05672/m3083 v06641/m3087;v04874/m3072 v057\
    73/m3079 v05773/m3084 v06929/m3089;v04890/m3072 v05790/m3080 v05790/m3085 v06954/m3089"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows016From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v00515;v01366;v01403;v02630;v02575;v02651;v027\
    06;v02669;v02685;v01701;v01733;v01717;v01745;v00028;v00117;v00803;v00057;v00142;v00824;v00142;\
    v00766;v00840;v00942;v00958"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v00515/m16;v01366/m864;v01403/m863;v02630/m1294;v02575/m1294;v02651/m1\
    294;v02706/m1294;v02669/m1294;v02685/m1294;v01701/m357;v01733/m357;v01717/m357;v01745/m357;v00\
    028/m0;v00117/m2;v00803/m2977;v00057/m0;v00142/m2;v00824/m2977;v00142/m3;v00766/m2977;v00840/m\
    2977;v00942/m59;v00958/m59"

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
    055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v01366 v02614;v04092 v05532 v0726\
    3 v09897;v04109 v05637 v07233 v09974;v05644 v09706 v10030 v13566;v05518 v09638 v09890 v13472;v\
    05651 v09713 v09995 v13526;v05658 v09720 v10037 v13573;v05560 v09652 v09932 v13491;v05595 v096\
    92 v09841 v13585;v04360 v07841 v07841 v11230;v04336 v07801 v07801 v11183;v04366 v07828 v07848 \
    v11209;v04342 v07736 v07808 v11149;v00235;v00803 v01375;v04727 v05044 v05449 v06298;v00200;v00\
    766 v01312;v04706 v05019 v05421 v06263;v00824 v01315;v04706 v05001 v05421 v06221;v04732 v0505\
    1 v05459 v06326;v04816 v05616 v05616 v06741;v04764 v05553 v05553 v06716"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v01366/m260 v02614/m290;v04092/m2633 v05532/m2643 v07263/m\
    2651 v09897/m2660;v04109/m3090 v05637/m2643 v07233/m3105 v09974/m2660;v05644/m3091 v09706/m309\
    9 v10030/m3106 v13566/m3114;v05518/m3091 v09638/m3099 v09890/m3106 v13472/m3114;v05651/m3091 v\
    09713/m3099 v09995/m3106 v13526/m3114;v05658/m3091 v09720/m3100 v10037/m3106 v13573/m3115;v055\
    60/m3091 v09652/m3100 v09932/m3106 v13491/m3115;v05595/m3091 v09692/m3100 v09841/m3106 v13585/\
    m3114;v04360/m3096 v07841/m3102 v07841/m3111 v11230/m3118;v04336/m3096 v07801/m3102 v07801/m31\
    11 v11183/m3118;v04366/m3096 v07828/m3102 v07848/m3111 v11209/m3118;v04342/m3097 v07736/m3102 \
    v07808/m3112 v11149/m3118;v00235/m12;v00803/m239 v01375/m267;v04727/m3122 v05044/m3129 v05449/\
    m3136 v06298/m3140;v00200/m12;v00766/m239 v01312/m267;v04706/m3122 v05019/m3129 v05421/m3135 v\
    06263/m3140;v00824/m239 v01315/m268;v04706/m3123 v05001/m3129 v05421/m3136 v06221/m3140;v04732\
    /m3123 v05051/m3129 v05459/m3135 v06326/m3140;v04816/m1391 v05616/m3132 v05616/m1397 v06741/m3\
    142;v04764/m1391 v05553/m3132 v05553/m1397 v06716/m3142"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows016From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v00509;v01304;v01324;v02575;v02559;v02596;v0261\
      4;v02580;v02601;v01733;v01705;v01745;v01721;v00057;v00142;v00824;v00031;v00120;v00805;v0\
      0147;v00768;v00842;v00958;v00944"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373/m14;\
    v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v00659/m25;v0063\
    8/m24;v00509/m20;v01304/m863;v01324/m863;v02575/m1294;v02559/m1294;v02596/m1294;v02614/m1294;v\
    02580/m1295;v02601/m1295;v01733/m357;v01705/m359;v01745/m1298;v01721/m359;v00057/m0;v00142/m2;\
    v00824/m2977;v00031/m1;v00120/m4;v00805/m2978;v00147/m7;v00768/m2978;v00842/m2978;v00958/m59;v\
    00944/m61"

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
    02086 v02861;v02128 v02958;v02049 v02861;v01304 v02580;v04074 v05497 v07252 v09862;v04079 v055\
    53 v07226 v09911;v05518 v09638 v09890 v13472;v05490 v09612 v09855 v13458;v05525 v09645 v09876 \
    v13465;v05532 v09652 v09897 v13491;v05497 v09619 v09862 v13479;v05504 v09631 v09806 v13505;v04\
    336 v07801 v07801 v11183;v04318 v07781 v07781 v11170;v04342 v07794 v07808 v11176;v04324 v0772\
    3 v07788 v11128;v00200;v00766 v01312;v04706 v05019 v05421 v06263;v00167;v00750 v01275;v04694 v\
    05012 v05409 v06256;v00768 v01296;v04701 v04994 v05416 v06214;v04720 v05030 v05435 v06291;v047\
    64 v05553 v05553 v06716;v04751 v05539 v05539 v06710"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v01304/m259 v02580/m291;v04074/m2632 v05497/m2643 v07252/m265\
      0 v09862/m2660;v04079/m3090 v05553/m2643 v07226/m3105 v09911/m2660;v05518/m3091 v09638/m\
      3099 v09890/m3106 v13472/m3114;v05490/m3091 v09612/m3099 v09855/m3106 v13458/m3114;v0552\
      5/m3091 v09645/m3099 v09876/m3106 v13465/m3114;v05532/m3091 v09652/m3099 v09897/m3106 v1\
      3491/m3114;v05497/m3091 v09619/m3100 v09862/m3106 v13479/m3115;v05504/m3091 v09631/m309\
      9 v09806/m3106 v13505/m3114;v04336/m3096 v07801/m3102 v07801/m3111 v11183/m3118;v04318/m\
      3096 v07781/m3102 v07781/m3111 v11170/m3118;v04342/m3096 v07794/m3102 v07808/m3111 v1117\
      6/m3118;v04324/m3096 v07723/m3102 v07788/m3111 v11128/m3118;v00200/m12;v00766/m239 v0131\
      2/m267;v04706/m3122 v05019/m3129 v05421/m3135 v06263/m3140;v00167/m13;v00750/m239 v01275\
      /m267;v04694/m3122 v05012/m3129 v05409/m3135 v06256/m3140;v00768/m240 v01296/m267;v04701\
      /m3122 v04994/m3129 v05416/m3136 v06214/m3140;v04720/m3122 v05030/m3129 v05435/m3135 v06\
      291/m3140;v04764/m1391 v05553/m3132 v05553/m1397 v06716/m3142;v04751/m1391 v05539/m3132 \
      v05539/m1397 v06710/m3142"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows016From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218;v013\
    88 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;v02165 v02903;\
    v02181 v02979;v02065 v02882;v01324 v02601;v04079 v05504 v07226 v09806;v04104 v05588 v07221 v09\
    820;v05623 v09678 v09967 v13578;v05511 v09624 v09869 v13498;v05630 v09685 v09953 v13545;v0563\
    7 v09692 v09974 v13585;v05553 v09631 v09911 v13505;v05588 v09673 v09820 v13606;v04354 v07768 v\
    07768 v11102;v04330 v07755 v07755 v11089;v04354 v07762 v07768 v11095;v04330 v07717 v07755 v110\
    82;v00256;v00840 v01391;v04732 v05055 v05459 v06319;v00190;v00787 v01333;v04713 v05037 v05442 \
    v06284;v00842 v01357;v04720 v05008 v05435 v06242;v04746 v05055 v05485 v06389;v04822 v05637 v05\
    637 v06754;v04770 v05574 v05574 v06729"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m283;v0\
    1217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v02641/m291;\
    v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v02065/m263 v03034/m29\
    6;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m296;v01324/m260 v02601/m\
    291;v04079/m2633 v05504/m2643 v07226/m2651 v09806/m2660;v04104/m2632 v05588/m2643 v07221/m265\
    0 v09820/m2660;v05623/m3091 v09678/m3099 v09967/m3106 v13578/m3114;v05511/m3091 v09624/m3099 v\
    09869/m3106 v13498/m3114;v05630/m3091 v09685/m3099 v09953/m3106 v13545/m3114;v05637/m3091 v096\
    92/m3099 v09974/m3106 v13585/m3115;v05553/m3091 v09631/m3100 v09911/m3106 v13505/m3115;v05588/\
    m3091 v09673/m3100 v09820/m3106 v13606/m3115;v04354/m3096 v07768/m3102 v07768/m3111 v11102/m31\
    18;v04330/m3096 v07755/m3102 v07755/m3111 v11089/m3118;v04354/m3097 v07762/m3102 v07768/m3112 \
    v11095/m3118;v04330/m3097 v07717/m3102 v07755/m3112 v11082/m3118;v00256/m13;v00840/m239 v01391\
    /m267;v04732/m3122 v05055/m3129 v05459/m3136 v06319/m3140;v00190/m13;v00787/m239 v01333/m267;v\
    04713/m3122 v05037/m3129 v05442/m3135 v06284/m3140;v00842/m240 v01357/m268;v04720/m3123 v05008\
    /m3129 v05435/m3136 v06242/m3140;v04746/m3122 v05055/m3130 v05485/m3136 v06389/m3140;v04822/m1\
    391 v05637/m3132 v05637/m1397 v06754/m3142;v04770/m1391 v05574/m3132 v05574/m1397 v06729/m3142"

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
      3000 v03480;v02958 v03422;v02669 v03182;v05560 v08385 v09932 v11040;v05623 v08431 v0996\
      7 v11058;v07648 v10530 v13105 v13933;v07631 v10425 v13041 v13846;v07654 v10537 v13068 v1\
      3901;v07672 v10572 v13115 v13946;v07661 v10544 v13111 v13939;v07665 v10558 v13075 v13958\
      \x3bv07822 v11196 v11196 v11822;v07730 v11135 v11135 v11809;v07828 v11203 v11209 v11827;\
      v07794 v11142 v11176 v11815;v00411;v00942 v01623;v04816 v05339 v05616 v06550;v00348;v009\
      05 v01560;v04795 v05311 v05588 v06515;v00958 v01563;v04764 v05234 v05553 v06473;v04822 v\
      05353 v05637 v06578;v04886 v05780 v05780 v06941;v04868 v05752 v05752 v06916"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v02669/m261 v03182/m\
      294;v05560/m2634 v08385/m2682 v09932/m2652 v11040/m2703;v05623/m2634 v08431/m2644 v09967\
      /m2652 v11058/m2661;v07648/m3092 v10530/m3101 v13105/m3107 v13933/m3116;v07631/m3092 v10\
      425/m3101 v13041/m3107 v13846/m3116;v07654/m3093 v10537/m3101 v13068/m3108 v13901/m3116;\
      v07672/m3092 v10572/m3101 v13115/m3107 v13946/m3116;v07661/m3092 v10544/m3101 v13111/m31\
      07 v13939/m3116;v07665/m3093 v10558/m3101 v13075/m3110 v13958/m3116;v07822/m3098 v11196/\
      m3103 v11196/m3113 v11822/m3119;v07730/m3098 v11135/m3103 v11135/m3113 v11809/m3119;v078\
      28/m3098 v11203/m3103 v11209/m3113 v11827/m3119;v07794/m3098 v11142/m3104 v11176/m3113 v\
      11815/m3121;v00411/m14;v00942/m241 v01623/m269;v04816/m3124 v05339/m3131 v05616/m3137 v0\
      6550/m3141;v00348/m14;v00905/m241 v01560/m269;v04795/m3124 v05311/m3131 v05588/m3137 v06\
      515/m3141;v00958/m241 v01563/m270;v04764/m3124 v05234/m3131 v05553/m3137 v06473/m3141;v0\
      4822/m3124 v05353/m3131 v05637/m3137 v06578/m3141;v04886/m3127 v05780/m3134 v05780/m313\
      9 v06941/m3143;v04868/m3126 v05752/m3133 v05752/m3138 v06916/m3143"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows016From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v02580 v03153;v05497 v08344 v09862 v11002;v05511 v08357 v09869 v11008;v07631 v10425 v13041 v\
    13846;v07627 v10411 v13030 v13826;v07637 v10432 v13034 v13839;v07644 v10467 v13047 v13867;v076\
    31 v10439 v13041 v13853;v07637 v10453 v13034 v13881;v07730 v11135 v11135 v11809;v07711 v11115 \
    v11115 v11787;v07736 v11142 v11149 v11815;v07723 v11122 v11128 v11793;v00348;v00905 v01560;v04\
    795 v05311 v05588 v06515;v00289;v00877 v01523;v04782 v05304 v05581 v06508;v00907 v01544;v0475\
    7 v05227 v05546 v06466;v04802 v05325 v05609 v06543;v04868 v05752 v05752 v06916;v04852 v05740 v\
    05740 v06910"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v02580/m262 v03153/m292;v05497/m2634 v08344/m2644 v09862/m2652 v11\
    002/m2661;v05511/m2634 v08357/m2644 v09869/m2652 v11008/m2661;v07631/m3092 v10425/m3101 v13041\
    /m3107 v13846/m3116;v07627/m3092 v10411/m3101 v13030/m3107 v13826/m3116;v07637/m3093 v10432/m3\
    101 v13034/m3108 v13839/m3116;v07644/m3092 v10467/m3101 v13047/m3107 v13867/m3116;v07631/m309\
    4 v10439/m3101 v13041/m3109 v13853/m3116;v07637/m3095 v10453/m3101 v13034/m3110 v13881/m3116;v\
    07730/m3098 v11135/m3103 v11135/m3113 v11809/m3119;v07711/m3098 v11115/m3103 v11115/m3113 v117\
    87/m3119;v07736/m3098 v11142/m3103 v11149/m3113 v11815/m3119;v07723/m3098 v11122/m3103 v11128/\
    m3113 v11793/m3119;v00348/m14;v00905/m241 v01560/m269;v04795/m3124 v05311/m3131 v05588/m3137 v\
    06515/m3141;v00289/m14;v00877/m241 v01523/m269;v04782/m3124 v05304/m3131 v05581/m3137 v06508/m\
    3141;v00907/m243 v01544/m269;v04757/m3124 v05227/m3131 v05546/m3137 v06466/m3141;v04802/m3124 \
    v05325/m3131 v05609/m3137 v06543/m3141;v04868/m3126 v05752/m3133 v05752/m3138 v06916/m3143;v04\
    852/m3126 v05740/m3133 v05740/m3138 v06910/m3143"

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
      v02690 v03166;v05567 v08378 v09918 v11021;v05630 v08424 v09953 v11026;v07654 v10481 v130\
      68 v13846;v07637 v10418 v13034 v13833;v07685 v10488 v13062 v13839;v07700 v10523 v13082 v\
      13867;v07665 v10495 v13075 v13860;v07696 v10509 v13094 v13888;v07835 v11216 v11216 v1180\
      9;v07743 v11156 v11156 v11799;v07854 v11223 v11236 v11815;v07815 v11163 v11189 v11804;v0\
      0348;v00905 v01486;v04795 v05276 v05511 v06424;v00317;v00893 v01465;v04789 v05269 v0550\
      4 v06417;v00907 v01468;v04757 v05220 v05497 v06410;v04802 v05290 v05532 v06452;v04868 v0\
      5712 v05712 v06830;v04863 v05705 v05705 v06824"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v02690/m262 v03166/m293;v05567/m2634 v08378/m2682 v09918/m2652 v11\
      021/m2703;v05630/m2634 v08424/m2644 v09953/m2652 v11026/m2662;v07654/m3092 v10481/m3101 \
      v13068/m3107 v13846/m3117;v07637/m3092 v10418/m3101 v13034/m3107 v13833/m3116;v07685/m30\
      92 v10488/m3101 v13062/m3107 v13839/m3117;v07700/m3092 v10523/m3101 v13082/m3107 v13867/\
      m3117;v07665/m3094 v10495/m3101 v13075/m3107 v13860/m3117;v07696/m3092 v10509/m3101 v130\
      94/m3107 v13888/m3117;v07835/m3098 v11216/m3103 v11216/m3113 v11809/m3120;v07743/m3098 v\
      11156/m3103 v11156/m3113 v11799/m3119;v07854/m3098 v11223/m3104 v11236/m3113 v11815/m312\
      0;v07815/m3098 v11163/m3104 v11189/m3113 v11804/m3121;v00348/m15;v00905/m242 v01486/m269\
      \x3bv04795/m3125 v05276/m3131 v05511/m3137 v06424/m3141;v00317/m14;v00893/m241 v01465/m2\
      69;v04789/m3124 v05269/m3131 v05504/m3137 v06417/m3141;v00907/m244 v01468/m270;v04757/m3\
      125 v05220/m3131 v05497/m3137 v06410/m3141;v04802/m3125 v05290/m3131 v05532/m3137 v06452\
      /m3141;v04868/m3128 v05712/m3134 v05712/m3139 v06830/m3143;v04863/m3126 v05705/m3134 v05\
      705/m3139 v06824/m3143"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock022.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows024From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v03197;\
    v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v02656 v03203;v05546 v08\
    350 v09813 v10976;v05588 v08398 v09820 v10983;v07665 v10551 v13075 v13952;v07637 v10446 v1303\
    4 v13874;v07696 v10593 v13094 v13920;v07700 v10677 v13082 v14012;v07654 v10628 v13068 v13985;v\
    07685 v10663 v13062 v14031;v07762 v11095 v11095 v11782;v07717 v11082 v11082 v11776;v07768 v110\
    95 v11102 v11782;v07755 v11082 v11089 v11776;v00435;v00970 v01639;v04828 v05360 v05630 v06571;\
    v00383;v00926 v01581;v04809 v05332 v05602 v06536;v00972 v01605;v04776 v05255 v05567 v06494;v04\
    840 v05395 v05672 v06641;v04890 v05790 v05790 v06954;v04874 v05773 v05773 v06929"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v0319\
      7/m292;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m2\
      65 v03443/m297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v\
      02656/m262 v03203/m294;v05546/m2634 v08350/m2682 v09813/m2652 v10976/m2703;v05588/m2634 \
      v08398/m2644 v09820/m2652 v10983/m2661;v07665/m3092 v10551/m3101 v13075/m3109 v13952/m31\
      16;v07637/m3094 v10446/m3101 v13034/m3109 v13874/m3116;v07696/m3093 v10593/m3101 v13094/\
      m3108 v13920/m3116;v07700/m3094 v10677/m3101 v13082/m3109 v14012/m3116;v07654/m3094 v106\
      28/m3101 v13068/m3109 v13985/m3116;v07685/m3094 v10663/m3101 v13062/m3109 v14031/m3116;v\
      07762/m3098 v11095/m3103 v11095/m3113 v11782/m3119;v07717/m3098 v11082/m3103 v11082/m311\
      3 v11776/m3119;v07768/m3098 v11095/m3104 v11102/m3113 v11782/m3121;v07755/m3098 v11082/m\
      3104 v11089/m3113 v11776/m3121;v00435/m14;v00970/m241 v01639/m269;v04828/m3124 v05360/m3\
      131 v05630/m3137 v06571/m3141;v00383/m14;v00926/m241 v01581/m269;v04809/m3124 v05332/m31\
      31 v05602/m3137 v06536/m3141;v00972/m243 v01605/m270;v04776/m3124 v05255/m3131 v05567/m3\
      137 v06494/m3141;v04840/m3124 v05395/m3131 v05672/m3137 v06641/m3141;v04890/m3126 v05790\
      /m3134 v05790/m3139 v06954/m3143;v04874/m3126 v05773/m3133 v05773/m3138 v06929/m3143"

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
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v01745 v03191;v04342 v0669\
      6 v07808 v10523;v04354 v06754 v07768 v10614;v07822 v12960 v11196 v14858;v07730 v12849 v1\
      1135 v14759;v07835 v12966 v11216 v14862;v07828 v12972 v11209 v14862;v07794 v12894 v1117\
      6 v14837;v07762 v12935 v11095 v14805;v04448 v08107 v08107 v11577;v04458 v08118 v08118 v1\
      1583;v04453 v08078 v08113 v11538;v04462 v08094 v08123 v11556;v00474;v01273 v01695;v0703\
      7 v07438 v07594 v07841;v00502;v01294 v01711;v07044 v07445 v07601 v07848;v01310 v01713;v0\
      7017 v07413 v07570 v07828;v07064 v07462 v07616 v07854;v07246 v07781 v07781 v08107;v0725\
      2 v07788 v07788 v08113"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v01745/m358 v03191/m401;v04342/m3144 v066\
    96/m2684 v07808/m2695 v10523/m2704;v04354/m2671 v06754/m2683 v07768/m2694 v10614/m2704;v07822/\
    m3145 v12960/m3159 v11196/m3171 v14858/m3181;v07730/m3145 v12849/m3159 v11135/m3171 v14759/m31\
    81;v07835/m3145 v12966/m3159 v11216/m3171 v14862/m3180;v07828/m3146 v12972/m3160 v11209/m3171 \
    v14862/m3181;v07794/m3146 v12894/m3160 v11176/m3171 v14837/m3181;v07762/m3145 v12935/m3159 v11\
    095/m3171 v14805/m3181;v04448/m3148 v08107/m3163 v08107/m3174 v11577/m3184;v04458/m3148 v08118\
    /m3163 v08118/m3174 v11583/m3184;v04453/m3149 v08078/m3164 v08113/m3174 v11538/m3184;v04462/m3\
    149 v08094/m3166 v08123/m3174 v11556/m3185;v00474/m19;v01273/m345 v01695/m375;v07037/m3189 v07\
    438/m3197 v07594/m3207 v07841/m3217;v00502/m16;v01294/m345 v01711/m375;v07044/m3189 v07445/m31\
    97 v07601/m3207 v07848/m3217;v01310/m345 v01713/m376;v07017/m3189 v07413/m3197 v07570/m3207 v0\
    7828/m3217;v07064/m3189 v07462/m3197 v07616/m3207 v07854/m3217;v07246/m3193 v07781/m3203 v0778\
    1/m3213 v08107/m3221;v07252/m3193 v07788/m3203 v07788/m3213 v08113/m3221"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows024From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v01721 v03141;v04324 v06668 v07788 v10481;v04330 v\
    06716 v07755 v10537;v07730 v12849 v11135 v14759;v07711 v12830 v11115 v14720;v07743 v12855 v111\
    56 v14773;v07736 v12861 v11149 v14766;v07723 v12836 v11128 v14734;v07717 v12843 v11082 v14727;\
    v04458 v08118 v08118 v11583;v04448 v08107 v08107 v11577;v04462 v08094 v08123 v11556;v04453 v08\
    078 v08113 v11538;v00502;v01294 v01711;v07044 v07445 v07601 v07848;v00474;v01273 v01695;v0703\
    7 v07438 v07594 v07841;v01310 v01713;v07017 v07413 v07570 v07828;v07064 v07462 v07616 v07854;v\
    07252 v07788 v07788 v08113;v07246 v07781 v07781 v08107"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v01721/m360 v03141/m401;v04324/m2672 v06668/m2684 v07788/m2694 v\
    10481/m2704;v04330/m2671 v06716/m2683 v07755/m2694 v10537/m2704;v07730/m3145 v12849/m3159 v111\
    35/m3171 v14759/m3181;v07711/m3145 v12830/m3159 v11115/m3171 v14720/m3181;v07743/m3145 v12855/\
    m3159 v11156/m3171 v14773/m3181;v07736/m3146 v12861/m3160 v11149/m3171 v14766/m3181;v07723/m31\
    46 v12836/m3160 v11128/m3171 v14734/m3181;v07717/m3145 v12843/m3159 v11082/m3171 v14727/m3181;\
    v04458/m3148 v08118/m3163 v08118/m3174 v11583/m3184;v04448/m3150 v08107/m3165 v08107/m3175 v11\
    577/m3185;v04462/m3153 v08094/m3164 v08123/m3176 v11556/m3184;v04453/m3151 v08078/m3166 v08113\
    /m3175 v11538/m3185;v00502/m16;v01294/m345 v01711/m375;v07044/m3189 v07445/m3197 v07601/m3207 \
    v07848/m3217;v00474/m20;v01273/m346 v01695/m377;v07037/m3190 v07438/m3198 v07594/m3208 v07841/\
    m3218;v01310/m346 v01713/m379;v07017/m3190 v07413/m3198 v07570/m3208 v07828/m3218;v07064/m319\
    0 v07462/m3198 v07616/m3208 v07854/m3218;v07252/m3193 v07788/m3203 v07788/m3213 v08113/m3221;v\
    07246/m3194 v07781/m3204 v07781/m3214 v08107/m3222"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v01738 v03163;v03126 v03616;v03176 v03632;v03246 v035\
    82;v03126 v03561;v03176 v03582;v01745 v03170;v04342 v06689 v07794 v10495;v04354 v06747 v07762 \
    v10586;v07828 v12972 v11203 v14759;v07736 v12861 v11142 v14741;v07854 v12991 v11223 v14766;v07\
    848 v13011 v11209 v14773;v07808 v12915 v11176 v14745;v07768 v12947 v11095 v14752;v04453 v0807\
    8 v08078 v11494;v04462 v08094 v08094 v11512;v04453 v08073 v08078 v11487;v04462 v08090 v08094 v\
    11505;v00490;v01331 v01727;v07050 v07451 v07607 v07801;v00514;v01352 v01739;v07057 v07457 v076\
    12 v07808;v01389 v01741;v07024 v07425 v07581 v07794;v07084 v07462 v07616 v07815;v07257 v07801 \
    v07801 v08118;v07263 v07808 v07808 v08123"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v0\
      3616/m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176\
      /m368 v03582/m407;v01745/m362 v03170/m398;v04342/m2675 v06689/m2684 v07794/m2695 v10495/\
      m2704;v04354/m2673 v06747/m2683 v07762/m2694 v10586/m2704;v07828/m3145 v12972/m3159 v112\
      03/m3171 v14759/m3180;v07736/m3145 v12861/m3159 v11142/m3171 v14741/m3181;v07854/m3145 v\
      12991/m3159 v11223/m3172 v14766/m3180;v07848/m3145 v13011/m3159 v11209/m3172 v14773/m318\
      0;v07808/m3146 v12915/m3160 v11176/m3172 v14745/m3180;v07768/m3145 v12947/m3159 v11095/m\
      3172 v14752/m3180;v04453/m3148 v08078/m3163 v08078/m3174 v11494/m3184;v04462/m3152 v0809\
      4/m3163 v08094/m3174 v11512/m3184;v04453/m3155 v08073/m3163 v08078/m3176 v11487/m3184;v0\
      4462/m3154 v08090/m3163 v08094/m3176 v11505/m3184;v00490/m21;v01331/m345 v01727/m375;v07\
      050/m3189 v07451/m3197 v07607/m3207 v07801/m3217;v00514/m21;v01352/m346 v01739/m377;v070\
      57/m3190 v07457/m3198 v07612/m3208 v07808/m3217;v01389/m345 v01741/m382;v07024/m3189 v07\
      425/m3197 v07581/m3207 v07794/m3217;v07084/m3189 v07462/m3199 v07616/m3209 v07815/m3217;\
      v07257/m3193 v07801/m3203 v07801/m3213 v08118/m3221;v07263/m3194 v07808/m3204 v07808/m32\
      14 v08123/m3222"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows024From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v0317\
      6 v03582;v03126 v03561;v01721 v03121;v04324 v06662 v07723 v10418;v04330 v06675 v07717 v1\
      0432;v07794 v12894 v11142 v14709;v07723 v12836 v11122 v14688;v07815 v12901 v11163 v14713\
      \x3bv07808 v12915 v11149 v14713;v07788 v12881 v11128 v14702;v07755 v12887 v11082 v14695;\
      v04462 v08094 v08094 v11512;v04453 v08078 v08078 v11494;v04462 v08090 v08094 v11505;v044\
      53 v08073 v08078 v11487;v00514;v01352 v01739;v07057 v07457 v07612 v07808;v00490;v01331 v\
      01727;v07050 v07451 v07607 v07801;v01389 v01741;v07024 v07425 v07581 v07794;v07084 v0746\
      2 v07616 v07815;v07263 v07808 v07808 v08123;v07257 v07801 v07801 v08118"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v01721/m364 v031\
    21/m400;v04324/m2675 v06662/m2683 v07723/m2695 v10418/m2704;v04330/m2673 v06675/m2683 v07717/m\
    2694 v10432/m2704;v07794/m3145 v12894/m3159 v11142/m3172 v14709/m3181;v07723/m3145 v12836/m315\
    9 v11122/m3171 v14688/m3181;v07815/m3145 v12901/m3159 v11163/m3172 v14713/m3180;v07808/m3145 v\
    12915/m3159 v11149/m3172 v14713/m3181;v07788/m3145 v12881/m3159 v11128/m3172 v14702/m3181;v077\
    55/m3145 v12887/m3159 v11082/m3172 v14695/m3181;v04462/m3148 v08094/m3165 v08094/m3175 v11512/\
    m3185;v04453/m3150 v08078/m3165 v08078/m3175 v11494/m3185;v04462/m3155 v08090/m3164 v08094/m31\
    77 v11505/m3185;v04453/m3156 v08073/m3165 v08078/m3177 v11487/m3185;v00514/m22;v01352/m345 v01\
    739/m375;v07057/m3189 v07457/m3197 v07612/m3207 v07808/m3218;v00490/m22;v01331/m346 v01727/m37\
    7;v07050/m3190 v07451/m3198 v07607/m3208 v07801/m3218;v01389/m346 v01741/m384;v07024/m3190 v07\
    425/m3198 v07581/m3208 v07794/m3218;v07084/m3190 v07462/m3200 v07616/m3210 v07815/m3218;v07263\
    /m3193 v07808/m3203 v07808/m3213 v08123/m3221;v07257/m3194 v07801/m3204 v07801/m3214 v08118/m3\
    222"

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
    3746;v03186 v03633;v06722 v09265 v10565 v11448;v06747 v09291 v10607 v11461;v10621 v13722 v1396\
    5 v15069;v10439 v13635 v13853 v15050;v10635 v13729 v13992 v15076;v10649 v13762 v13978 v15095;v\
    10544 v13736 v13939 v15083;v10586 v13741 v13907 v15088;v08067 v11525 v11525 v11882;v08085 v115\
    45 v11545 v11894;v08078 v11532 v11538 v11888;v08094 v11551 v11556 v11899;v00595;v01521 v01776;\
    v07155 v07528 v07678 v08041;v00623;v01542 v01792;v07162 v07535 v07685 v08048;v01558 v01794;v07\
    135 v07503 v07654 v08028;v07182 v07552 v07700 v08054;v07356 v07981 v07981 v08197;v07362 v0798\
    8 v07988 v08203"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 v0366\
    5/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v03186/m1300 v03633/m1308;v06722/m2676 \
    v09265/m2718 v10565/m2696 v11448/m2730;v06747/m2676 v09291/m2685 v10607/m2696 v11461/m2705;v10\
    621/m3147 v13722/m3161 v13965/m3173 v15069/m3182;v10439/m3147 v13635/m3161 v13853/m3173 v15050\
    /m3182;v10635/m3147 v13729/m3161 v13992/m3173 v15076/m3182;v10649/m3147 v13762/m3161 v13978/m3\
    173 v15095/m3182;v10544/m3147 v13736/m3162 v13939/m3173 v15083/m3183;v10586/m3147 v13741/m316\
    1 v13907/m3173 v15088/m3182;v08067/m3157 v11525/m3167 v11525/m3178 v11882/m3186;v08085/m3157 v\
    11545/m3167 v11545/m3178 v11894/m3186;v08078/m3157 v11532/m3167 v11538/m3178 v11888/m3186;v080\
    94/m3157 v11551/m3167 v11556/m3178 v11899/m3186;v00595/m23;v01521/m347 v01776/m385;v07155/m319\
    1 v07528/m3201 v07678/m3211 v08041/m3219;v00623/m23;v01542/m347 v01792/m385;v07162/m3191 v0753\
    5/m3201 v07685/m3211 v08048/m3219;v01558/m347 v01794/m386;v07135/m3191 v07503/m3201 v07654/m32\
    11 v08028/m3219;v07182/m3191 v07552/m3201 v07700/m3211 v08054/m3219;v07356/m3195 v07981/m3205 \
    v07981/m3215 v08197/m3223;v07362/m3195 v07988/m3205 v07988/m3215 v08203/m3223"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows024From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v03141 v\
    03623;v06668 v09224 v10481 v11428;v06675 v09230 v10488 v11434;v10439 v13635 v13853 v15050;v104\
    11 v13623 v13826 v15045;v10453 v13642 v13881 v15057;v10467 v13656 v13867 v15064;v10425 v13635 \
    v13846 v15050;v10432 v13642 v13839 v15057;v08085 v11545 v11545 v11894;v08067 v11525 v11525 v11\
    882;v08094 v11551 v11556 v11899;v08078 v11532 v11538 v11888;v00623;v01542 v01792;v07162 v0753\
    5 v07685 v08048;v00595;v01521 v01776;v07155 v07528 v07678 v08041;v01558 v01794;v07135 v07503 v\
    07654 v08028;v07182 v07552 v07700 v08054;v07362 v07988 v07988 v08203;v07356 v07981 v07981 v081\
    97"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m372 v037\
    46/m411;v03561/m372 v03730/m411;v03141/m1301 v03623/m1311;v06668/m2676 v09224/m2685 v10481/m26\
    96 v11428/m2705;v06675/m2676 v09230/m2685 v10488/m2696 v11434/m2705;v10439/m3147 v13635/m3161 \
    v13853/m3173 v15050/m3182;v10411/m3147 v13623/m3162 v13826/m3173 v15045/m3183;v10453/m3147 v13\
    642/m3161 v13881/m3173 v15057/m3182;v10467/m3147 v13656/m3162 v13867/m3173 v15064/m3183;v10425\
    /m3147 v13635/m3162 v13846/m3173 v15050/m3183;v10432/m3147 v13642/m3162 v13839/m3173 v15057/m3\
    183;v08085/m3157 v11545/m3167 v11545/m3178 v11894/m3186;v08067/m3158 v11525/m3168 v11525/m317\
    9 v11882/m3187;v08094/m3158 v11551/m3169 v11556/m3179 v11899/m3188;v08078/m3158 v11532/m3168 v\
    11538/m3179 v11888/m3187;v00623/m23;v01542/m347 v01792/m385;v07162/m3191 v07535/m3201 v07685/m\
    3211 v08048/m3219;v00595/m24;v01521/m348 v01776/m387;v07155/m3192 v07528/m3202 v07678/m3212 v0\
    8041/m3220;v01558/m348 v01794/m389;v07135/m3192 v07503/m3202 v07654/m3212 v08028/m3220;v07182/\
    m3192 v07552/m3202 v07700/m3212 v08054/m3220;v07362/m3195 v07988/m3205 v07988/m3215 v08203/m32\
    23;v07356/m3196 v07981/m3206 v07981/m3216 v08197/m3224"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v03257 v03585;v0\
      6735 v09251 v10551 v11367;v06760 v09284 v10593 v11374;v10628 v13668 v13985 v14920;v1044\
      6 v13628 v13874 v14913;v10663 v13675 v14031 v14927;v10677 v13715 v14012 v14948;v10551 v1\
      3687 v13952 v14934;v10593 v13694 v13920 v14941;v08101 v11563 v11563 v11869;v08101 v1156\
      3 v11563 v11869;v08127 v11570 v11588 v11875;v08127 v11570 v11588 v11875;v00560;v01463 v0\
      1760;v07109 v07485 v07637 v07898;v00560;v01463 v01760;v07109 v07485 v07637 v07898;v0148\
      4 v01763;v07103 v07479 v07631 v07892;v07123 v07492 v07644 v07905;v07308 v07885 v07885 v0\
      8147;v07308 v07885 v07885 v08147"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m37\
      4 v03686/m410;v03257/m1301 v03585/m1309;v06735/m2676 v09251/m2718 v10551/m2696 v11367/m2\
      705;v06760/m2676 v09284/m2685 v10593/m2696 v11374/m2705;v10628/m3147 v13668/m3161 v13985\
      /m3173 v14920/m3182;v10446/m3147 v13628/m3161 v13874/m3173 v14913/m3182;v10663/m3147 v13\
      675/m3161 v14031/m3173 v14927/m3182;v10677/m3147 v13715/m3161 v14012/m3173 v14948/m3182;\
      v10551/m3147 v13687/m3161 v13952/m3173 v14934/m3182;v10593/m3147 v13694/m3161 v13920/m31\
      73 v14941/m3182;v08101/m3157 v11563/m3167 v11563/m3178 v11869/m3186;v08101/m3158 v11563/\
      m3168 v11563/m3179 v11869/m3187;v08127/m3157 v11570/m3169 v11588/m3178 v11875/m3186;v081\
      27/m3158 v11570/m3170 v11588/m3179 v11875/m3187;v00560/m23;v01463/m347 v01760/m385;v0710\
      9/m3191 v07485/m3201 v07637/m3211 v07898/m3219;v00560/m24;v01463/m348 v01760/m387;v07109\
      /m3192 v07485/m3202 v07637/m3212 v07898/m3220;v01484/m347 v01763/m388;v07103/m3191 v0747\
      9/m3201 v07631/m3211 v07892/m3219;v07123/m3191 v07492/m3201 v07644/m3211 v07905/m3219;v0\
      7308/m3195 v07885/m3205 v07885/m3215 v08147/m3223;v07308/m3196 v07885/m3206 v07885/m321\
      6 v08147/m3224"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows032From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v03186 v03588;v06722 v09237 v1054\
    4 v11320;v06747 v09278 v10586 v11327;v10642 v13755 v13972 v14995;v10460 v13649 v13860 v14974;v\
    10691 v13788 v13999 v15002;v10712 v13814 v13978 v15009;v10565 v13748 v13939 v14981;v10607 v137\
    81 v13907 v14988;v08073 v11487 v11487 v11847;v08090 v11505 v11505 v11853;v08078 v11487 v11494 \
    v11847;v08094 v11505 v11512 v11853;v00644;v01579 v01808;v07168 v07541 v07691 v08001;v00664;v01\
    600 v01820;v07175 v07547 v07696 v08008;v01637 v01822;v07142 v07515 v07665 v07994;v07202 v0755\
    2 v07700 v08015;v07367 v08001 v08001 v08208;v07373 v08008 v08008 v08213"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v03186/m1367 v\
    03588/m1742;v06722/m2715 v09237/m2718 v10544/m2696 v11320/m2730;v06747/m2715 v09278/m2685 v105\
    86/m2696 v11327/m2705;v10642/m3147 v13755/m3161 v13972/m3173 v14995/m3183;v10460/m3147 v13649/\
    m3162 v13860/m3173 v14974/m3183;v10691/m3147 v13788/m3161 v13999/m3227 v15002/m3183;v10712/m31\
    47 v13814/m3162 v13978/m3227 v15009/m3183;v10565/m3147 v13748/m3162 v13939/m3227 v14981/m3183;\
    v10607/m3147 v13781/m3162 v13907/m3227 v14988/m3183;v08073/m3157 v11487/m3167 v11487/m3178 v11\
    847/m3186;v08090/m3225 v11505/m3167 v11505/m3178 v11853/m3186;v08078/m3225 v11487/m3169 v11494\
    /m3178 v11847/m3188;v08094/m3225 v11505/m3169 v11512/m3178 v11853/m3188;v00644/m25;v01579/m34\
    7 v01808/m385;v07168/m3191 v07541/m3201 v07691/m3211 v08001/m3219;v00664/m25;v01600/m348 v0182\
    0/m387;v07175/m3192 v07547/m3202 v07696/m3212 v08008/m3219;v01637/m347 v01822/m467;v07142/m319\
    1 v07515/m3201 v07665/m3211 v07994/m3219;v07202/m3191 v07552/m3234 v07700/m3236 v08015/m3219;v\
    07367/m3195 v08001/m3205 v08001/m3215 v08208/m3223;v07373/m3196 v08008/m3206 v08008/m3216 v082\
    13/m3224"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03141 v03571;v06668 v09184 v10425 v11281;\
      v06675 v09191 v10432 v11288;v10495 v13687 v13860 v14934;v10418 v13628 v13833 v14913;v105\
      09 v13694 v13888 v14941;v10523 v13715 v13867 v14948;v10481 v13668 v13846 v14920;v10488 v\
      13675 v13839 v14927;v08090 v11505 v11505 v11853;v08073 v11487 v11487 v11847;v08094 v1150\
      5 v11512 v11853;v08078 v11487 v11494 v11847;v00664;v01600 v01820;v07175 v07547 v07696 v0\
      8008;v00644;v01579 v01808;v07168 v07541 v07691 v08001;v01637 v01822;v07142 v07515 v0766\
      5 v07994;v07202 v07552 v07700 v08015;v07373 v08008 v08008 v08213;v07367 v08001 v08001 v0\
      8208"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v03141/m1368 v03571/m1743;v06668/m271\
    5 v09184/m2718 v10425/m2696 v11281/m2730;v06675/m2715 v09191/m2685 v10432/m2696 v11288/m2705;v\
    10495/m3147 v13687/m3162 v13860/m3227 v14934/m3183;v10418/m3147 v13628/m3162 v13833/m3173 v149\
    13/m3183;v10509/m3147 v13694/m3162 v13888/m3227 v14941/m3183;v10523/m3147 v13715/m3162 v13867/\
    m3227 v14948/m3183;v10481/m3147 v13668/m3162 v13846/m3227 v14920/m3183;v10488/m3147 v13675/m31\
    62 v13839/m3227 v14927/m3183;v08090/m3157 v11505/m3168 v11505/m3179 v11853/m3187;v08073/m3158 \
    v11487/m3168 v11487/m3179 v11847/m3187;v08094/m3226 v11505/m3170 v11512/m3179 v11853/m3228;v08\
    078/m3226 v11487/m3170 v11494/m3179 v11847/m3228;v00664/m26;v01600/m347 v01820/m385;v07175/m31\
    91 v07547/m3201 v07696/m3211 v08008/m3220;v00644/m26;v01579/m348 v01808/m387;v07168/m3192 v075\
    41/m3202 v07691/m3212 v08001/m3220;v01637/m348 v01822/m469;v07142/m3192 v07515/m3202 v07665/m3\
    212 v07994/m3220;v07202/m3192 v07552/m3235 v07700/m3237 v08015/m3220;v07373/m3195 v08008/m320\
    5 v08008/m3215 v08213/m3223;v07367/m3196 v08001/m3206 v08001/m3216 v08208/m3224"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block022.Rows032From000

open EN.Certificate.ReplayGluingRows.Block022



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01725 v03125;v04329 v06667 v07729 v10424;v04335 v06681 v077\
    22 v10438;v07800 v12900 v11148 v14712;v07729 v12842 v11127 v14694;v07821 v12907 v11169 v14718;\
    v07814 v12921 v11155 v14719;v07793 v12886 v11134 v14708;v07761 v12893 v11088 v14701;v04465 v08\
    100 v08100 v11517;v04457 v08084 v08084 v11499;v04465 v08093 v08100 v11511;v04457 v08077 v0808\
    4 v11493;v00521;v01355 v01742;v07058 v07458 v07613 v07810;v00503;v01337 v01731;v07052 v07453 v\
    07609 v07803;v01395 v01744;v07026 v07427 v07583 v07796;v07086 v07464 v07618 v07817;v07264 v078\
    09 v07809 v08124;v07259 v07803 v07803 v08120"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01725/m364 v03125/m400;v04329/m2675 v06667/m2683 v07729/m26\
    95 v10424/m2704;v04335/m2673 v06681/m2683 v07722/m2694 v10438/m2704;v07800/m3145 v12900/m3159 \
    v11148/m3172 v14712/m3180;v07729/m3145 v12842/m3159 v11127/m3171 v14694/m3181;v07821/m3145 v12\
    907/m3159 v11169/m3172 v14718/m3180;v07814/m3145 v12921/m3159 v11155/m3172 v14719/m3181;v07793\
    /m3145 v12886/m3159 v11134/m3172 v14708/m3181;v07761/m3145 v12893/m3159 v11088/m3172 v14701/m3\
    181;v04465/m3148 v08100/m3165 v08100/m3175 v11517/m3185;v04457/m3150 v08084/m3165 v08084/m317\
    5 v11499/m3185;v04465/m3155 v08093/m3164 v08100/m3177 v11511/m3185;v04457/m3156 v08077/m3165 v\
    08084/m3177 v11493/m3185;v00521/m19;v01355/m345 v01742/m375;v07058/m3189 v07458/m3197 v07613/m\
    3207 v07810/m3218;v00503/m22;v01337/m346 v01731/m377;v07052/m3190 v07453/m3198 v07609/m3208 v0\
    7803/m3218;v01395/m346 v01744/m380;v07026/m3190 v07427/m3198 v07583/m3208 v07796/m3218;v07086/\
    m3190 v07464/m3200 v07618/m3210 v07817/m3218;v07264/m3193 v07809/m3203 v07809/m3213 v08124/m32\
    21;v07259/m3194 v07803/m3204 v07803/m3214 v08120/m3222"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16066 v16617 v17168 v18737 v17168 v18737 v24987 v27337 v17\
    489 v25247 v20285 v28787 v20285 v28787 v29832 v37396;v16067 v16619 v17167 v18739 v17181 v1874\
    9 v24989 v27340 v17485 v25239 v20276 v28776 v20291 v28797 v29823 v37397;v17182 v22369 v19271 v\
    26324 v25005 v28615 v35070 v37337 v20298 v32387 v21203 v33605 v29841 v41038 v36196 v42167;v171\
    68 v22358 v19267 v26317 v24990 v28600 v35067 v37329 v20285 v32381 v21196 v33598 v29833 v41017 \
    v36190 v42158;v17185 v22370 v19274 v26326 v25007 v28616 v35072 v37338 v20301 v32383 v21200 v33\
    601 v29844 v41040 v36193 v42161;v17184 v22372 v19272 v26325 v25005 v28612 v35068 v37333 v2030\
    0 v32386 v21204 v33604 v29841 v41035 v36194 v42163;v17180 v22366 v19268 v26319 v24990 v28590 v\
    35055 v37317 v20297 v32380 v21197 v33597 v29833 v40996 v36176 v42146;v17174 v22367 v19260 v263\
    18 v24998 v28610 v35048 v37330 v20278 v32371 v21188 v33585 v29824 v41007 v36168 v42134;v16112 \
    v17397 v17397 v19808 v17583 v20564 v25496 v29510 v17583 v25496 v20564 v29510 v20708 v30105 v30\
    105 v37714;v16109 v17393 v17393 v19804 v17580 v20561 v25492 v29506 v17580 v25492 v20561 v2950\
    6 v20705 v30101 v30101 v37711;v16112 v17396 v17397 v19807 v17581 v20562 v25493 v29507 v17583 v\
    25495 v20564 v29509 v20706 v30102 v30103 v37712;v16109 v17392 v17393 v19803 v17570 v20551 v254\
    81 v29492 v17580 v25490 v20561 v29504 v20698 v30070 v30091 v37698;v01354;v05027 v07426 v09782 \
    v10951;v18066 v18836 v24632 v24762 v19045 v19220 v27764 v27795 v27453 v29665 v27770 v29714 v32\
    143 v33098 v33318 v33543;v01296;v04996 v07421 v09752 v10937;v18056 v18830 v24630 v24760 v1903\
    9 v19217 v27763 v27794 v27445 v29663 v27763 v29712 v32138 v33097 v33317 v33542;v05032 v07427 v\
    09772 v10948;v18064 v18833 v24631 v24761 v19021 v19203 v27760 v27791 v27455 v29664 v27775 v297\
    13 v32131 v33089 v33309 v33541;v18065 v18834 v24634 v24764 v19034 v19213 v27762 v27793 v27451 \
    v29667 v27775 v29716 v32146 v33102 v33322 v33547;v22088 v24781 v24781 v25315 v27486 v27801 v29\
    727 v29920 v27486 v29727 v27801 v29920 v32349 v33550 v33550 v34406;v22080 v24760 v24760 v2531\
    3 v27479 v27794 v29712 v29918 v27479 v29712 v27794 v29918 v32343 v33542 v33542 v34405"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16066/m3245 v16617/m2949 v17168/m3268 v18737/m2953 v1\
      7168/m3279 v18737/m2956 v24987/m2958 v27337/m2960 v17489/m3306 v25247/m2964 v20285/m332\
      9 v28787/m2968 v20285/m3340 v28787/m2970 v29832/m2972 v37396/m2975;v16067/m3244 v16619/m\
      3258 v17167/m2951 v18739/m2953 v17181/m3279 v18749/m2956 v24989/m3291 v27340/m3299 v1748\
      5/m3305 v25239/m3319 v20276/m2966 v28776/m2968 v20291/m3340 v28797/m2970 v29823/m2973 v3\
      7397/m3359;v17182/m3246 v22369/m3259 v19271/m3270 v26324/m3275 v25005/m3280 v28615/m328\
      7 v35070/m3293 v37337/m3300 v20298/m3307 v32387/m3320 v21203/m3331 v33605/m3336 v29841/m\
      3341 v41038/m3348 v36196/m3353 v42167/m3360;v17168/m3246 v22358/m3259 v19267/m3269 v2631\
      7/m3275 v24990/m3280 v28600/m3287 v35067/m3292 v37329/m3300 v20285/m3307 v32381/m3320 v2\
      1196/m3330 v33598/m3336 v29833/m3341 v41017/m3348 v36190/m3352 v42158/m3360;v17185/m324\
      6 v22370/m3259 v19274/m3270 v26326/m3275 v25007/m3280 v28616/m3287 v35072/m3293 v37338/m\
      3300 v20301/m3307 v32383/m3320 v21200/m3331 v33601/m3336 v29844/m3342 v41040/m3348 v3619\
      3/m3353 v42161/m3360;v17184/m3246 v22372/m3259 v19272/m3270 v26325/m3275 v25005/m3281 v2\
      8612/m3287 v35068/m3293 v37333/m3300 v20300/m3307 v32386/m3320 v21204/m3331 v33604/m333\
      6 v29841/m3342 v41035/m3348 v36194/m3353 v42163/m3360;v17180/m3246 v22366/m3259 v19268/m\
      3270 v26319/m3275 v24990/m3281 v28590/m3287 v35055/m3293 v37317/m3300 v20297/m3307 v3238\
      0/m3320 v21197/m3331 v33597/m3336 v29833/m3342 v40996/m3348 v36176/m3353 v42146/m3360;v1\
      7174/m3246 v22367/m3259 v19260/m3270 v26318/m3275 v24998/m3281 v28610/m3287 v35048/m329\
      3 v37330/m3300 v20278/m3307 v32371/m3320 v21188/m3331 v33585/m3336 v29824/m3342 v41007/m\
      3348 v36168/m3353 v42134/m3360;v16112/m3252 v17397/m3264 v17397/m3272 v19808/m3277 v1758\
      3/m3284 v20564/m3289 v25496/m3296 v29510/m3303 v17583/m3313 v25496/m3325 v20564/m3333 v2\
      9510/m3338 v20708/m3345 v30105/m3350 v30105/m3356 v37714/m3363;v16109/m3251 v17393/m326\
      4 v17393/m3272 v19804/m3277 v17580/m3283 v20561/m3289 v25492/m3296 v29506/m3303 v17580/m\
      3312 v25492/m3325 v20561/m3333 v29506/m3338 v20705/m3344 v30101/m3350 v30101/m3356 v3771\
      1/m3363;v16112/m3254 v17396/m3264 v17397/m3273 v19807/m3277 v17581/m3284 v20562/m3289 v2\
      5493/m3296 v29507/m3303 v17583/m3315 v25495/m3325 v20564/m3334 v29509/m3338 v20706/m334\
      5 v30102/m3350 v30103/m3356 v37712/m3363;v16109/m3255 v17392/m3264 v17393/m3273 v19803/m\
      3277 v17570/m3284 v20551/m3289 v25481/m3296 v29492/m3303 v17580/m3316 v25490/m3325 v2056\
      1/m3334 v29504/m3338 v20698/m3345 v30070/m3350 v30091/m3356 v37698/m3363;v01354/m864;v05\
      027/m1312 v07426/m1334 v09782/m3229 v10951/m3239;v18066/m3365 v18836/m3371 v24632/m3377 \
      v24762/m3382 v19045/m3387 v19220/m3392 v27764/m3396 v27795/m3402 v27453/m3409 v29665/m34\
      16 v27770/m3421 v29714/m3427 v32143/m3432 v33098/m3438 v33318/m3443 v33543/m3447;v01296/\
      m864;v04996/m1313 v07421/m1332 v09752/m3232 v10937/m3240;v18056/m3365 v18830/m3369 v2463\
      0/m3376 v24760/m3382 v19039/m3387 v19217/m3391 v27763/m3396 v27794/m3402 v27445/m3409 v2\
      9663/m3414 v27763/m3421 v29712/m3427 v32138/m3433 v33097/m3437 v33317/m3442 v33542/m3447\
      \x3bv05032/m1313 v07427/m1335 v09772/m3230 v10948/m3239;v18064/m3365 v18833/m3371 v24631\
      /m3377 v24761/m3382 v19021/m3387 v19203/m3391 v27760/m3396 v27791/m3402 v27455/m3409 v29\
      664/m3415 v27775/m3421 v29713/m3427 v32131/m3432 v33089/m3437 v33309/m3442 v33541/m3447;\
      v18065/m3365 v18834/m3371 v24634/m3377 v24764/m3382 v19034/m3387 v19213/m3392 v27762/m33\
      96 v27793/m3402 v27451/m3409 v29667/m3416 v27775/m3422 v29716/m3427 v32146/m3433 v33102/\
      m3438 v33322/m3443 v33547/m3447;v22088/m3367 v24781/m3373 v24781/m3379 v25315/m3385 v274\
      86/m3389 v27801/m3394 v29727/m3399 v29920/m3406 v27486/m3412 v29727/m3418 v27801/m3425 v\
      29920/m3430 v32349/m3435 v33550/m3440 v33550/m3445 v34406/m3450;v22080/m3367 v24760/m337\
      3 v24760/m3379 v25313/m3384 v27479/m3389 v27794/m3394 v29712/m3399 v29918/m3405 v27479/m\
      3412 v29712/m3418 v27794/m3425 v29918/m3429 v32343/m3435 v33542/m3440 v33542/m3445 v3440\
      5/m3449"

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

end EN.Certificate.ReplayGluingRows.Block022.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block022 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block022



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block022.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block022.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block022.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block022.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block022.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block022.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block022.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block022.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block022
end
end
