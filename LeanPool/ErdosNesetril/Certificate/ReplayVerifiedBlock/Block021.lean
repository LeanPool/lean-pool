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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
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
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block020Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock021.B0003

/-! Check gluing witnesses and assemble the verified table for block 021. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock021.B0000 -/
section
/- ENReplay.Batches.GluingBlock021.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows000From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v02607;v00014;v00225;v00860\
      \x3bv00049;v00190;v00786;v00256;v00839;v00402;v01238;v00338;v01141;v00332;v01183;v00426;\
      v01217;v01259;v00471;v01409;v00490;v01330;v00495;v01430"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v02607/m354;v00014/m0;v00225/m12;v00860/m253;v00049/m0;v00190/m12;v00786/m253;\
      v00256/m12;v00839/m253;v00402/m15;v01238/m820;v00338/m14;v01141/m820;v00332/m15;v01183/m\
      820;v00426/m15;v01217/m862;v01259/m820;v00471/m16;v01409/m863;v00490/m16;v01330/m863;v00\
      495/m19;v01430/m863"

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
    3;v00489;v00610;v00575;v00540;v00658;v00634;v02696;v00049;v00190;v00786;v00021;v00167;v00749;v\
    00200;v00765;v00338;v01141;v00279;v01107;v00308;v01120;v00373;v01120;v01141;v00490;v01330;v004\
    74;v01272;v00514;v01351"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m1;v00\
    215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v00017/m1;v0\
    0161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v00470/m20;v00513/m\
    21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v02696/m353;v00049/m0;v00\
    190/m12;v00786/m253;v00021/m1;v00167/m12;v00749/m253;v00200/m13;v00765/m253;v00338/m14;v01141/\
    m820;v00279/m14;v01107/m820;v00308/m15;v01120/m820;v00373/m14;v01120/m862;v01141/m862;v00490/m\
    16;v01330/m863;v00474/m17;v01272/m863;v00514/m236;v01351/m863"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows000From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v02614;v00029;v00241;v00867;v00058;v00206;v00793;v00266;\
    v00849;v00414;v01253;v00354;v01156;v00351;v01198;v00438;v01227;v01266;v00482;v01415;v00503;v01\
    336;v00496;v01433"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/m8;v0\
    0190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;v00200/m12;\
    v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;v00490/m21;v00514\
    /m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v02614/m354;v00029/m0;v00241/m12;v\
    00867/m253;v00058/m0;v00206/m12;v00793/m253;v00266/m12;v00849/m253;v00414/m15;v01253/m820;v003\
    54/m14;v01156/m820;v00351/m15;v01198/m820;v00438/m15;v01227/m862;v01266/m862;v00482/m19;v01415\
    /m863;v00503/m16;v01336/m863;v00496/m21;v01433/m864"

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
    ";;;v00726 v00941;v00150;v00737 v00957;v00737 v00904;v00119;v00749 v01272;v00141;v00765 v01309;\
    v00786 v01330;v00876 v01520;v00904 v01557;v00892 v01462;v00925 v01578;v00114;v00802 v01372;v00\
    141;v00765 v01309;v00839 v01388;v00941 v01620;v00904 v01557;v00904 v01483;v00969 v01636;v0127\
    2 v01694;v01293 v01710;v01330 v01726;v01351 v01738;v01520 v01775;v01541 v01791;v01462 v01759;v\
    01578 v01807;v01599 v01819;v05532 v07736 v09897 v11149;v00115;v00812 v01375;v03882 v05044 v050\
    44 v07469;v00144;v00775 v01315;v03876 v05001 v05001 v07432;v00849 v01394;v03893 v05030 v05051 \
    v07462;v00947 v01623;v04023 v05339 v05616 v08418;v00914 v01563;v03979 v05234 v05511 v08357;v00\
    910 v01486;v04004 v05276 v05588 v08398;v00975 v01642;v04036 v05346 v05630 v08424;v04043 v0535\
    3 v05623 v08431;v01275 v01695;v05012 v07438 v09758 v10956;v01296 v01713;v04994 v07413 v09747 v\
    10939;v01333 v01727;v05037 v07451 v09785 v10962"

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
      819/m76;v05532/m2036 v07736/m2045 v09897/m2053 v11149/m2060;v00115/m3;v00812/m49 v01375/\
      m68;v03882/m2556 v05044/m2562 v05044/m2567 v07469/m2574;v00144/m2;v00775/m49 v01315/m67;\
      v03876/m2556 v05001/m2562 v05001/m2567 v07432/m2574;v00849/m49 v01394/m67;v03893/m2556 v\
      05030/m2563 v05051/m2567 v07462/m2574;v00947/m52 v01623/m70;v04023/m2559 v05339/m2564 v0\
      5616/m2569 v08418/m2576;v00914/m51 v01563/m69;v03979/m2559 v05234/m2564 v05511/m2569 v08\
      357/m2576;v00910/m52 v01486/m70;v04004/m2559 v05276/m2564 v05588/m2569 v08398/m2576;v009\
      75/m52 v01642/m69;v04036/m2559 v05346/m2564 v05630/m2569 v08424/m2576;v04043/m2559 v0535\
      3/m2564 v05623/m2569 v08431/m2576;v01275/m55 v01695/m72;v05012/m2561 v07438/m2565 v09758\
      /m2570 v10956/m2578;v01296/m55 v01713/m71;v04994/m2561 v07413/m2565 v09747/m2570 v10939/\
      m2578;v01333/m55 v01727/m72;v05037/m2561 v07451/m2565 v09785/m2570 v10962/m2578"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows000From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v02711;v00058;v00206;v00793;v00034;v00177;v00756;v0\
      0206;v00775;v00354;v01156;v00295;v01114;v00320;v01135;v00389;v01130;v01151;v00503;v01336\
      \x3bv00486;v01278;v00519;v01357"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v02711/m353;v00058/m0;v00206/\
      m12;v00793/m253;v00034/m1;v00177/m12;v00756/m253;v00206/m13;v00775/m253;v00354/m14;v0115\
      6/m820;v00295/m14;v01114/m862;v00320/m15;v01135/m820;v00389/m14;v01130/m862;v01151/m862;\
      v00503/m16;v01336/m863;v00486/m20;v01278/m863;v00519/m21;v01357/m863"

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
      9;v01599 v01819;v01578 v01807;v05574 v07801 v09939 v11183;v00144;v00775 v01315;v03876 v0\
      5001 v05001 v07432;v00123;v00756 v01278;v03873 v04990 v04990 v07407;v00793 v01336;v0387\
      6 v04994 v05001 v07413;v00914 v01563;v03979 v05234 v05511 v08357;v00883 v01526;v03967 v0\
      5213 v05490 v08337;v00896 v01468;v03973 v05220 v05504 v08350;v00932 v01584;v03986 v0524\
      1 v05525 v08364;v03992 v05248 v05518 v08371;v01296 v01713;v04994 v07413 v09747 v10939;v0\
      1278 v01698;v04990 v07407 v09744 v10929;v01357 v01741;v05008 v07425 v09754 v10949"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m6;v00\
    802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m65;v00904/m4\
    7 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;v00749/m49 v01272\
    /m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;v00892/m51 v01462/m69;v\
    00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;v01351/m56 v01738/m73;v01330/\
    m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;v01462/m58 v01759/m78;v01599/m58 v0\
    1819/m78;v01578/m58 v01807/m78;v05574/m2036 v07801/m2045 v09939/m2053 v11183/m2060;v00144/m2;v\
    00775/m49 v01315/m67;v03876/m2556 v05001/m2562 v05001/m2567 v07432/m2574;v00123/m4;v00756/m49 \
    v01278/m67;v03873/m2556 v04990/m2562 v04990/m2567 v07407/m2574;v00793/m49 v01336/m67;v03876/m2\
    558 v04994/m2563 v05001/m2568 v07413/m2574;v00914/m51 v01563/m69;v03979/m2559 v05234/m2564 v05\
    511/m2569 v08357/m2576;v00883/m51 v01526/m69;v03967/m2559 v05213/m2564 v05490/m2569 v08337/m25\
    76;v00896/m52 v01468/m69;v03973/m2559 v05220/m2564 v05504/m2569 v08350/m2576;v00932/m51 v01584\
    /m69;v03986/m2559 v05241/m2564 v05525/m2569 v08364/m2576;v03992/m2559 v05248/m2564 v05518/m256\
    9 v08371/m2576;v01296/m55 v01713/m71;v04994/m2561 v07413/m2565 v09747/m2570 v10939/m2578;v0127\
    8/m56 v01698/m73;v04990/m2561 v07407/m2565 v09744/m2573 v10929/m2578;v01357/m56 v01741/m1647;v\
    05008/m2561 v07425/m2565 v09754/m2572 v10949/m2578"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows000From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541;v009\
    57 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;v00839 v01351;\
    v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v01309 v01710;v01388 v01\
    738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v01819;v01636 v01819;v0563\
    7 v07808 v09974 v11149;v00139;v00830 v01312;v03888 v05019 v05019 v07432;v00144;v00775 v01296;v\
    03876 v04994 v04994 v07420;v00849 v01354;v03893 v05026 v05030 v07425;v00961 v01560;v04030 v053\
    11 v05553 v08357;v00914 v01544;v03979 v05227 v05497 v08344;v00910 v01465;v04004 v05269 v05546 \
    v08350;v00975 v01602;v04036 v05318 v05567 v08378;v04043 v05325 v05560 v08385;v01312 v01711;v05\
    019 v07445 v09765 v10939;v01315 v01713;v05001 v07413 v09747 v10933;v01391 v01739;v05055 v0745\
    7 v09774 v10949"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m64;v0\
    0839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m66;v00969/m\
    46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67;v00839/m50 v0135\
    1/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/m70;v00969/m53 v01599/m70;\
    v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/m74;v01388/m56 v01738/m75;v01557\
    /m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/m79;v01636/m57 v01819/m79;v01636/m58 v\
    01819/m80;v05637/m2036 v07808/m2046 v09974/m2053 v11149/m2061;v00139/m3;v00830/m49 v01312/m68;\
    v03888/m2556 v05019/m2562 v05019/m2567 v07432/m2575;v00144/m7;v00775/m50 v01296/m68;v03876/m25\
    57 v04994/m2562 v04994/m2567 v07420/m2574;v00849/m50 v01354/m68;v03893/m2557 v05026/m2562 v050\
    30/m2567 v07425/m2575;v00961/m52 v01560/m70;v04030/m2559 v05311/m2564 v05553/m2569 v08357/m257\
    7;v00914/m53 v01544/m70;v03979/m2560 v05227/m2564 v05497/m2569 v08344/m2576;v00910/m54 v01465/\
    m70;v04004/m2560 v05269/m2564 v05546/m2569 v08350/m2577;v00975/m54 v01602/m70;v04036/m2560 v05\
    318/m2564 v05567/m2569 v08378/m2577;v04043/m2560 v05325/m2564 v05560/m2569 v08385/m2577;v01312\
    /m55 v01711/m72;v05019/m2561 v07445/m2565 v09765/m2571 v10939/m2579;v01315/m56 v01713/m75;v050\
    01/m2561 v07413/m2566 v09747/m2571 v10933/m2578;v01391/m55 v01739/m74;v05055/m2561 v07457/m256\
    6 v09774/m2571 v10949/m2579"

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
      0544;v00638;v00659;v02614;v00019;v00226;v00864;v00053;v00191;v00790;v00257;v00845;v00403\
      \x3bv01239;v00339;v01142;v00333;v01184;v00427;v01220;v01260;v00475;v01419;v00493;v01340;\
      v00506;v01437"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v02614/m353;v00019/m0;v00226/m12;v00864/m253;v00053/m0;v00191/m12;v00790/m253;v\
    00257/m12;v00845/m253;v00403/m15;v01239/m820;v00339/m14;v01142/m820;v00333/m15;v01184/m820;v00\
    427/m15;v01220/m862;v01260/m820;v00475/m16;v01419/m863;v00493/m16;v01340/m863;v00506/m19;v0143\
    7/m863"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows008From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v011\
      20 v02049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v\
      02620;v01864 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v0256\
      5;v01351 v02662;v02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v0\
      5532 v09652 v09897 v13491;v00163;v01007 v02514;v03949 v05478 v05478 v07623;v00182;v0104\
      6 v02527;v03910 v05442 v05442 v07588;v01062 v02542;v03935 v05435 v05459 v07616;v01835 v0\
      2621;v05171 v08313 v09534 v10399;v01870 v02642;v05087 v08253 v09513 v10366;v01867 v02566\
      \x3bv05185 v08301 v09541 v10380;v01888 v02676;v05122 v08260 v09553 v10392;v05150 v08284 \
      v09548 v10406;v01282 v02626;v04209 v06382 v07594 v10399;v01340 v02702;v04229 v06284 v076\
      07 v10347;v01300 v02571;v04216 v06347 v07601 v10380"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v05532/m2070 v09652/m2081 v09897/m2095 v13491/m2110;v00163/m8;v01007\
    /m130 v02514/m166;v03949/m2580 v05478/m2591 v05478/m2601 v07623/m2612;v00182/m8;v01046/m130 v0\
    2527/m166;v03910/m2580 v05442/m2590 v05442/m2600 v07588/m2613;v01062/m130 v02542/m1671;v03935/\
    m2580 v05435/m2591 v05459/m2601 v07616/m2613;v01835/m135 v02621/m175;v05171/m2583 v08313/m259\
    3 v09534/m2603 v10399/m2615;v01870/m134 v02642/m175;v05087/m2583 v08253/m2593 v09513/m2603 v10\
    366/m2615;v01867/m135 v02566/m175;v05185/m2583 v08301/m2593 v09541/m2603 v10380/m2615;v01888/m\
    135 v02676/m175;v05122/m2583 v08260/m2594 v09553/m2603 v10392/m2616;v05150/m2583 v08284/m2593 \
    v09548/m2603 v10406/m2615;v01282/m143 v02626/m180;v04209/m2586 v06382/m2596 v07594/m2607 v1039\
    9/m2619;v01340/m143 v02702/m180;v04229/m2586 v06284/m2596 v07607/m2607 v10347/m2618;v01300/m14\
    3 v02571/m180;v04216/m2586 v06347/m2596 v07601/m2607 v10380/m2619"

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
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v027\
    06;v00053;v00191;v00790;v00022;v00168;v00753;v00203;v00771;v00339;v01142;v00280;v01108;v00309;\
    v01121;v00374;v01123;v01144;v00493;v01340;v00475;v01282;v00517;v01361"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052/m0;v\
    00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m14;v00490/m\
    17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m24;v00635/m24;v02\
    706/m353;v00053/m0;v00191/m12;v00790/m253;v00022/m1;v00168/m12;v00753/m253;v00203/m13;v00771/m\
    253;v00339/m14;v01142/m820;v00280/m14;v01108/m820;v00309/m15;v01121/m820;v00374/m14;v01123/m86\
    2;v01144/m862;v00493/m16;v01340/m863;v00475/m17;v01282/m863;v00517/m236;v01361/m863"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows008From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v0\
      2165;v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717\
      \x3bv01975 v02586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;\
      v02107 v03034;v02239 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v05658 v09720 v100\
      37 v13573;v00182;v01046 v02527;v03910 v05442 v05442 v07588;v00217;v01012 v02516;v03897 v\
      05409 v05409 v07564;v01033 v02535;v03903 v05416 v05421 v07570;v01870 v02642;v05087 v0825\
      3 v09513 v10366;v01960 v02718;v05066 v08227 v09508 v10354;v01978 v02587;v05101 v08246 v0\
      9520 v10359;v01997 v02739;v05073 v08234 v09520 v10359;v05080 v08239 v09513 v10366;v0134\
      0 v02702;v04229 v06284 v07607 v10347;v01419 v02775;v04209 v06256 v07594 v10307;v01361 v0\
      2610;v04234 v06270 v07612 v10340"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v05658\
    /m2070 v09720/m2082 v10037/m2095 v13573/m2111;v00182/m8;v01046/m130 v02527/m166;v03910/m2580 v\
    05442/m2590 v05442/m2600 v07588/m2613;v00217/m8;v01012/m131 v02516/m167;v03897/m2580 v05409/m2\
    590 v05409/m2600 v07564/m2613;v01033/m131 v02535/m170;v03903/m2580 v05416/m2590 v05421/m2600 v\
    07570/m2613;v01870/m134 v02642/m175;v05087/m2583 v08253/m2593 v09513/m2603 v10366/m2615;v01960\
    /m134 v02718/m175;v05066/m2583 v08227/m2593 v09508/m2603 v10354/m2615;v01978/m135 v02587/m175;\
    v05101/m2583 v08246/m2593 v09520/m2603 v10359/m2615;v01997/m134 v02739/m175;v05073/m2583 v0823\
    4/m2593 v09520/m2604 v10359/m2616;v05080/m2583 v08239/m2593 v09513/m2604 v10366/m2616;v01340/m\
    143 v02702/m180;v04229/m2586 v06284/m2596 v07607/m2607 v10347/m2618;v01419/m143 v02775/m179;v0\
    4209/m2587 v06256/m2596 v07594/m2608 v10307/m2618;v01361/m144 v02610/m179;v04234/m2588 v06270/\
    m2596 v07612/m2609 v10340/m2618"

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
    65 v02903;v02065 v02882;v02181 v02979;v05637 v09692 v09974 v13585;v00187;v01028 v02530;v03955 \
    v05471 v05471 v07588;v00252;v01067 v02546;v03916 v05428 v05428 v07577;v01101 v02546;v03942 v05\
    428 v05454 v07581;v01851 v02697;v05178 v08325 v09567 v10347;v01923 v02752;v05094 v08267 v0952\
    7 v10319;v01920 v02608;v05199 v08308 v09593 v10340;v01941 v02752;v05129 v08267 v09586 v10326;v\
    05157 v08291 v09560 v10333;v01319 v02647;v04222 v06368 v07570 v10366;v01398 v02757;v04238 v062\
    77 v07581 v10319;v01319 v02592;v04222 v06340 v07570 v10359"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v05637/m2070 v09692/m2081 v0\
    9974/m2095 v13585/m2111;v00187/m9;v01028/m130 v02530/m169;v03955/m2580 v05471/m2591 v05471/m26\
    01 v07588/m2612;v00252/m8;v01067/m131 v02546/m168;v03916/m2580 v05428/m2590 v05428/m2600 v0757\
    7/m2612;v01101/m130 v02546/m171;v03942/m2580 v05428/m2591 v05454/m2601 v07581/m2612;v01851/m13\
    5 v02697/m175;v05178/m2583 v08325/m2593 v09567/m2603 v10347/m2616;v01923/m134 v02752/m175;v050\
    94/m2583 v08267/m2593 v09527/m2604 v10319/m2616;v01920/m135 v02608/m175;v05199/m2583 v08308/m2\
    593 v09593/m2603 v10340/m2616;v01941/m135 v02752/m176;v05129/m2583 v08267/m2594 v09586/m2604 v\
    10326/m2616;v05157/m2583 v08291/m2593 v09560/m2604 v10333/m2616;v01319/m143 v02647/m180;v04222\
    /m2586 v06368/m2596 v07570/m2607 v10366/m2619;v01398/m143 v02757/m180;v04238/m2587 v06277/m259\
    6 v07581/m2607 v10319/m2618;v01319/m144 v02592/m180;v04222/m2588 v06340/m2596 v07570/m2609 v10\
    359/m2619"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock021.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows008From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v07644 v10467 v13047 v13867;v00271;v01969 v02720;v04538 v06396 v06396 \
    v07861;v00330;v01879 v02644;v04503 v06249 v06249 v07835;v01932 v02754;v04525 v06291 v06326 v07\
    854;v02423 v02925;v06162 v08866 v09666 v10684;v02440 v02946;v06087 v08691 v09624 v10635;v0243\
    7 v02820;v06175 v08845 v09673 v10663;v02480 v02980;v06118 v08740 v09685 v10691;v06143 v08782 v\
    09678 v10698;v02555 v03090;v06333 v09154 v10373 v11243;v02568 v03127;v06228 v09111 v10293 v112\
    16;v02571 v03148;v06347 v09161 v10380 v11250"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v07644/m2071 v10467/m2083 v13047/m2096 v13867/m211\
    2;v00271/m10;v01969/m132 v02720/m173;v04538/m2581 v06396/m2592 v06396/m2602 v07861/m2614;v0033\
    0/m10;v01879/m132 v02644/m173;v04503/m2581 v06249/m2592 v06249/m2602 v07835/m2614;v01932/m132 \
    v02754/m173;v04525/m2581 v06291/m2592 v06326/m2602 v07854/m2614;v02423/m137 v02925/m177;v06162\
    /m2584 v08866/m2595 v09666/m2605 v10684/m2617;v02440/m136 v02946/m177;v06087/m2584 v08691/m259\
    5 v09624/m2605 v10635/m2617;v02437/m139 v02820/m177;v06175/m2584 v08845/m2595 v09673/m2605 v10\
    663/m2617;v02480/m137 v02980/m177;v06118/m2584 v08740/m2595 v09685/m2605 v10691/m2617;v06143/m\
    2584 v08782/m2595 v09678/m2605 v10698/m2617;v02555/m145 v03090/m181;v06333/m2589 v09154/m2597 \
    v10373/m2610 v11243/m2620;v02568/m145 v03127/m181;v06228/m2589 v09111/m2597 v10293/m2610 v1121\
    6/m2620;v02571/m146 v03148/m181;v06347/m2589 v09161/m2597 v10380/m2610 v11250/m2620"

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
      \x3bv02958 v03422;v03000 v03480;v07672 v10572 v13115 v13946;v00330;v01879 v02644;v04503 \
      v06249 v06249 v07835;v00400;v01843 v02623;v04492 v06207 v06207 v07822;v01859 v02699;v044\
      97 v06214 v06221 v07828;v02440 v02946;v06087 v08691 v09624 v10635;v02427 v02927;v06069 v\
      08656 v09612 v10621;v02450 v02841;v06094 v08684 v09631 v10628;v02468 v03003;v06075 v0866\
      3 v09645 v10642;v06081 v08670 v09638 v10649;v02568 v03127;v06228 v09111 v10293 v11216;v0\
      2623 v03219;v06207 v09088 v10276 v11196;v02665 v03177;v06242 v09118 v10300 v11223"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v00329/m1\
    0;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m173;v02436/m1\
    38 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v03000/m178;v02565/\
    m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696/m145 v03234/m181;v0281\
    9/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m186;v02958/m149 v03422/m188;v03\
    000/m149 v03480/m186;v07672/m2071 v10572/m2083 v13115/m2096 v13946/m2112;v00330/m10;v01879/m13\
    2 v02644/m173;v04503/m2581 v06249/m2592 v06249/m2602 v07835/m2614;v00400/m10;v01843/m132 v0262\
    3/m173;v04492/m2581 v06207/m2592 v06207/m2602 v07822/m2614;v01859/m132 v02699/m173;v04497/m258\
    1 v06214/m2592 v06221/m2602 v07828/m2614;v02440/m136 v02946/m177;v06087/m2584 v08691/m2595 v09\
    624/m2605 v10635/m2617;v02427/m138 v02927/m178;v06069/m2584 v08656/m2595 v09612/m2605 v10621/m\
    2617;v02450/m139 v02841/m177;v06094/m2584 v08684/m2595 v09631/m2605 v10628/m2617;v02468/m138 v\
    03003/m178;v06075/m2584 v08663/m2595 v09645/m2605 v10642/m2617;v06081/m2584 v08670/m2595 v0963\
    8/m2605 v10649/m2617;v02568/m145 v03127/m181;v06228/m2589 v09111/m2597 v10293/m2610 v11216/m26\
    20;v02623/m145 v03219/m181;v06207/m2589 v09088/m2597 v10276/m2610 v11196/m2620;v02665/m145 v03\
    177/m183;v06242/m2589 v09118/m2597 v10300/m2610 v11223/m2620"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows008From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v0191\
      7 v02607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v0\
      3126;v02675 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409\
      \x3bv02979 v03422;v07700 v10523 v13082 v13867;v00306;v01986 v02589;v04544 v06354 v06354 \
      v07743;v00330;v01879 v02568;v04503 v06228 v06228 v07730;v01932 v02610;v04525 v06270 v063\
      05 v07736;v02452 v02843;v06169 v08817 v09631 v10453;v02440 v02822;v06087 v08677 v09619 v\
      10439;v02437 v02807;v06175 v08810 v09624 v10446;v02480 v02906;v06118 v08726 v09659 v1046\
      0;v06143 v08768 v09652 v10467;v02589 v03111;v06354 v09167 v10387 v11156;v02644 v03127;v0\
      6249 v09111 v10293 v11135;v02681 v03164;v06389 v09173 v10392 v11163"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v02586/m1\
    73;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m178;v02436/m\
    140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v03110/m181;v02641\
    /m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v02840/m149 v03356/m186;v029\
    45/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m187;v02979/m150 v03422/m187;v0\
    7700/m2071 v10523/m2083 v13082/m2096 v13867/m2113;v00306/m10;v01986/m132 v02589/m173;v04544/m2\
    581 v06354/m2592 v06354/m2602 v07743/m2614;v00330/m11;v01879/m133 v02568/m173;v04503/m2582 v06\
    228/m2592 v06228/m2602 v07730/m2614;v01932/m133 v02610/m173;v04525/m2582 v06270/m2592 v06305/m\
    2602 v07736/m2614;v02452/m137 v02843/m178;v06169/m2584 v08817/m2595 v09631/m2606 v10453/m2617;\
    v02440/m141 v02822/m178;v06087/m2585 v08677/m2595 v09619/m2605 v10439/m2617;v02437/m1670 v0280\
    7/m177;v06175/m2585 v08810/m2595 v09624/m2606 v10446/m2617;v02480/m142 v02906/m178;v06118/m258\
    5 v08726/m2595 v09659/m2606 v10460/m2617;v06143/m2585 v08768/m2595 v09652/m2606 v10467/m2617;v\
    02589/m145 v03111/m181;v06354/m2589 v09167/m2597 v10387/m2610 v11156/m2620;v02644/m145 v03127/\
    m182;v06249/m2589 v09111/m2598 v10293/m2611 v11135/m2620;v02681/m146 v03164/m182;v06389/m2589 \
    v09173/m2599 v10392/m2611 v11163/m2620"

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
    1 v03246;v02882 v03443;v02979 v03492;v02903 v03323;v03034 v03443;v03076 v03492;v07700 v10677 v\
    13082 v14012;v00365;v02006 v02741;v04549 v06375 v06375 v07775;v00424;v01896 v02678;v04509 v062\
    35 v06235 v07762;v01949 v02757;v04532 v06277 v06312 v07768;v02464 v03001;v06182 v08880 v09699 \
    v10600;v02484 v02982;v06100 v08705 v09659 v10586;v02478 v02904;v06195 v08859 v09685 v10593;v02\
    506 v03077;v06131 v08754 v09739 v10607;v06156 v08796 v09725 v10614;v02592 v03198;v06340 v0914\
    7 v10359 v11108;v02678 v03247;v06235 v09105 v10288 v11095;v02647 v03198;v06368 v09147 v10366 v\
    11108"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v018\
      85/m132 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m\
      178;v02477/m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 \
      v03246/m181;v02641/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v029\
      79/m149 v03492/m186;v02903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m\
      188;v07700/m2073 v10677/m2083 v13082/m2098 v14012/m2112;v00365/m10;v02006/m132 v02741/m1\
      73;v04549/m2581 v06375/m2592 v06375/m2602 v07775/m2614;v00424/m10;v01896/m132 v02678/m17\
      3;v04509/m2581 v06235/m2592 v06235/m2602 v07762/m2614;v01949/m132 v02757/m174;v04532/m25\
      81 v06277/m2592 v06312/m2602 v07768/m2614;v02464/m137 v03001/m177;v06182/m2584 v08880/m2\
      595 v09699/m2605 v10600/m2617;v02484/m138 v02982/m178;v06100/m2584 v08705/m2595 v09659/m\
      2605 v10586/m2617;v02478/m139 v02904/m177;v06195/m2584 v08859/m2595 v09685/m2606 v10593/\
      m2617;v02506/m139 v03077/m177;v06131/m2584 v08754/m2595 v09739/m2605 v10607/m2617;v06156\
      /m2584 v08796/m2595 v09725/m2605 v10614/m2617;v02592/m146 v03198/m181;v06340/m2589 v0914\
      7/m2597 v10359/m2610 v11108/m2620;v02678/m145 v03247/m181;v06235/m2589 v09105/m2597 v102\
      88/m2610 v11095/m2620;v02647/m146 v03198/m183;v06368/m2589 v09147/m2599 v10366/m2610 v11\
      108/m2621"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows016From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v02610;v00015;v00231;v00871;v00050;v00196;v007\
    97;v00262;v00854;v00405;v01248;v00344;v01151;v00335;v01193;v00429;v01232;v01266;v00472;v01424;\
    v00491;v01345;v00499;v01441"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v02610/m353;v00015/m0;v00231/m12;v00871/m253;v00050/m0;v00196/m12;v007\
    97/m253;v00262/m12;v00854/m253;v00405/m15;v01248/m820;v00344/m14;v01151/m820;v00335/m15;v01193\
    /m820;v00429/m15;v01232/m862;v01266/m820;v00472/m16;v01424/m863;v00491/m16;v01345/m863;v00499/\
    m19;v01441/m863"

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
      \x3bv02239 v03055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v06270 v12535 \
      v10340 v14675;v00231;v00871 v01908;v03829 v04834 v04834 v07209;v00196;v00797 v01855;v038\
      06 v04770 v04770 v07149;v00854 v01927;v03823 v04802 v04822 v07182;v01248 v02155;v04062 v\
      05388 v06137 v08761;v01151 v02075;v03992 v05248 v06081 v08670;v01193 v02071;v04056 v0537\
      4 v06112 v08719;v01232 v02171;v04017 v05290 v06150 v08775;v04043 v05353 v06143 v08782;v0\
      1424 v02779;v04116 v05679 v07275 v10044;v01345 v02711;v04086 v05574 v07257 v09939;v0144\
      1 v02706;v04122 v05658 v07281 v10037"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v06270/m2124 v12535/m2144 v10340/m2155 v14675/m2170;v00231\
    /m12;v00871/m253 v01908/m281;v03829/m2623 v04834/m2635 v04834/m2645 v07209/m2654;v00196/m12;v0\
    0797/m253 v01855/m281;v03806/m2623 v04770/m2635 v04770/m2645 v07149/m2654;v00854/m254 v01927/m\
    282;v03823/m2624 v04802/m2636 v04822/m2645 v07182/m2654;v01248/m255 v02155/m284;v04062/m2626 v\
    05388/m2638 v06137/m2647 v08761/m2657;v01151/m255 v02075/m283;v03992/m2626 v05248/m2638 v06081\
    /m2647 v08670/m2657;v01193/m255 v02071/m284;v04056/m2626 v05374/m2638 v06112/m2647 v08719/m265\
    7;v01232/m256 v02171/m284;v04017/m2626 v05290/m2638 v06150/m2647 v08775/m2657;v04043/m2627 v05\
    353/m2638 v06143/m2648 v08782/m2657;v01424/m259 v02779/m290;v04116/m2632 v05679/m2643 v07275/m\
    2650 v10044/m2660;v01345/m259 v02711/m291;v04086/m2632 v05574/m2643 v07257/m2650 v09939/m2660;\
    v01441/m259 v02706/m290;v04122/m2632 v05658/m2643 v07281/m2650 v10037/m2660"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows016From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v02699;v00050;v00196;v00797;v00024;v00173;v0076\
      0;v00210;v00780;v00344;v01151;v00285;v01114;v00311;v01130;v00379;v01135;v01156;v00491;v0\
      1345;v00477;v01287;v00515;v01366"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373\
      /m14;v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v0065\
      9/m25;v00638/m24;v02699/m353;v00050/m0;v00196/m12;v00797/m253;v00024/m1;v00173/m12;v0076\
      0/m253;v00210/m13;v00780/m253;v00344/m14;v01151/m820;v00285/m14;v01114/m820;v00311/m15;v\
      01130/m820;v00379/m14;v01135/m862;v01156/m862;v00491/m16;v01345/m863;v00477/m17;v01287/m\
      863;v00515/m236;v01366/m863"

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
      28 v03021;v02086 v02861;v02128 v02958;v02049 v02861;v06214 v12521 v10281 v14659;v00196;v\
      00797 v01855;v03806 v04770 v04770 v07149;v00173;v00760 v01839;v03795 v04751 v04751 v0712\
      9;v00780 v01874;v03800 v04757 v04764 v07135;v01151 v02075;v03992 v05248 v06081 v08670;v0\
      1114 v02038;v03967 v05213 v06069 v08656;v01130 v02055;v03986 v05241 v06075 v08663;v0113\
      5 v02096;v03973 v05220 v06094 v08684;v03979 v05234 v06087 v08691;v01345 v02711;v04086 v0\
      5574 v07257 v09939;v01287 v02635;v04068 v05539 v07246 v09904;v01366 v02669;v04092 v0556\
      0 v07263 v09932"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v06214/m2124 v12521/m2144 v10281/m2155 v14659/m2653;v00196/m12\
      \x3bv00797/m253 v01855/m281;v03806/m2623 v04770/m2635 v04770/m2645 v07149/m2654;v00173/m\
      12;v00760/m253 v01839/m281;v03795/m2623 v04751/m2635 v04751/m2645 v07129/m2654;v00780/m2\
      54 v01874/m282;v03800/m2624 v04757/m2636 v04764/m2645 v07135/m2654;v01151/m255 v02075/m2\
      83;v03992/m2626 v05248/m2638 v06081/m2647 v08670/m2657;v01114/m255 v02038/m283;v03967/m2\
      626 v05213/m2638 v06069/m2647 v08656/m2657;v01130/m255 v02055/m284;v03986/m2626 v05241/m\
      2638 v06075/m2647 v08663/m2657;v01135/m256 v02096/m283;v03973/m2626 v05220/m2638 v06094/\
      m2647 v08684/m2657;v03979/m2627 v05234/m2638 v06087/m2648 v08691/m2657;v01345/m259 v0271\
      1/m291;v04086/m2632 v05574/m2643 v07257/m2650 v09939/m2660;v01287/m259 v02635/m291;v0406\
      8/m2632 v05539/m2643 v07246/m2650 v09904/m2660;v01366/m259 v02669/m290;v04092/m2632 v055\
      60/m2643 v07263/m2650 v09932/m2660"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows016From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218;v013\
    88 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;v02165 v02903;\
    v02181 v02979;v02065 v02882;v06263 v12528 v10314 v14654;v00262;v00854 v01927;v03823 v04802 v04\
    802 v07123;v00210;v00780 v01874;v03800 v04757 v04757 v07103;v00834 v01982;v03817 v04789 v0479\
    5 v07109;v01266 v02191;v04043 v05325 v06143 v08768;v01156 v02117;v03979 v05227 v06087 v08677;v\
    01227 v02134;v04036 v05318 v06118 v08726;v01198 v02228;v04004 v05269 v06175 v08810;v04030 v053\
    11 v06169 v08817;v01403 v02766;v04109 v05609 v07233 v09848;v01324 v02656;v04079 v05546 v07226 \
    v09813;v01403 v02685;v04109 v05595 v07233 v09841"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m283;v0\
    1217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v02641/m291;\
    v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v02065/m263 v03034/m29\
    6;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m296;v06263/m2124 v12528/\
    m2144 v10314/m2154 v14654/m2172;v00262/m12;v00854/m253 v01927/m281;v03823/m2623 v04802/m2635 v\
    04802/m2645 v07123/m2654;v00210/m13;v00780/m253 v01874/m281;v03800/m2623 v04757/m2635 v04757/m\
    2645 v07103/m2654;v00834/m253 v01982/m281;v03817/m2623 v04789/m2635 v04795/m2645 v07109/m2654;\
    v01266/m255 v02191/m283;v04043/m2626 v05325/m2638 v06143/m2647 v08768/m2657;v01156/m256 v02117\
    /m283;v03979/m2626 v05227/m2638 v06087/m2647 v08677/m2657;v01227/m255 v02134/m284;v04036/m262\
    6 v05318/m2638 v06118/m2647 v08726/m2657;v01198/m256 v02228/m283;v04004/m2626 v05269/m2638 v06\
    175/m2647 v08810/m2657;v04030/m2626 v05311/m2638 v06169/m2647 v08817/m2657;v01403/m259 v02766/\
    m291;v04109/m2632 v05609/m2643 v07233/m2650 v09848/m2660;v01324/m259 v02656/m291;v04079/m2632 \
    v05546/m2643 v07226/m2650 v09813/m2660;v01403/m260 v02685/m290;v04109/m2633 v05595/m2643 v0723\
    3/m2651 v09841/m2660"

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
      3000 v03480;v02958 v03422;v09652 v12861 v13491 v14766;v00405;v01248 v02155;v04062 v0538\
      8 v05388 v07559;v00344;v01151 v02075;v03992 v05248 v05248 v07522;v01266 v02191;v04043 v0\
      5325 v05353 v07552;v01627 v02364;v04308 v05948 v06550 v09002;v01490 v02315;v04266 v0589\
      5 v06424 v08928;v01567 v02311;v04285 v05918 v06515 v08976;v01646 v02378;v04301 v05934 v0\
      6571 v09014;v04314 v05954 v06564 v09021;v02630 v03221;v05644 v08465 v10030 v11065;v0257\
      5 v03132;v05518 v08371 v09890 v11033;v02706 v03237;v05658 v08472 v10037 v11071"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v09652/m2125 v12861/\
      m2145 v13491/m2156 v14766/m2173;v00405/m15;v01248/m820 v02155/m826;v04062/m2625 v05388/m\
      2637 v05388/m2646 v07559/m2655;v00344/m14;v01151/m820 v02075/m825;v03992/m2625 v05248/m2\
      637 v05248/m2646 v07522/m2655;v01266/m820 v02191/m825;v04043/m2625 v05325/m2637 v05353/m\
      2646 v07552/m2655;v01627/m257 v02364/m289;v04308/m2628 v05948/m2639 v06550/m2649 v09002/\
      m2658;v01490/m257 v02315/m285;v04266/m2628 v05895/m2639 v06424/m2649 v08928/m2658;v01567\
      /m258 v02311/m289;v04285/m2629 v05918/m2640 v06515/m2649 v08976/m2658;v01646/m258 v02378\
      /m288;v04301/m2631 v05934/m2642 v06571/m2649 v09014/m2658;v04314/m2628 v05954/m2639 v065\
      64/m2649 v09021/m2658;v02630/m261 v03221/m293;v05644/m2634 v08465/m2644 v10030/m2652 v11\
      065/m2661;v02575/m261 v03132/m292;v05518/m2634 v08371/m2644 v09890/m2652 v11033/m2661;v0\
      2706/m261 v03237/m293;v05658/m2634 v08472/m2644 v10037/m2652 v11071/m2661"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows016From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v09638 v12908 v13472 v14844;v00344;v01151 v02075;v03992 v05248 v05248 v07522;v00285;v01114 v\
    02038;v03967 v05213 v05213 v07497;v01156 v02117;v03979 v05227 v05234 v07503;v01490 v02315;v042\
    66 v05895 v06424 v08928;v01453 v02283;v04255 v05884 v06403 v08908;v01472 v02298;v04259 v05888 \
    v06417 v08921;v01509 v02334;v04259 v05888 v06445 v08942;v04266 v05895 v06438 v08949;v02575 v03\
    132;v05518 v08371 v09890 v11033;v02559 v03095;v05490 v08337 v09855 v10995;v02614 v03182;v0553\
    2 v08385 v09897 v11040"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v09638/m2126 v12908/m2145 v13472/m2157 v14844/m2173;v00344/m14;v01\
    151/m820 v02075/m825;v03992/m2625 v05248/m2637 v05248/m2646 v07522/m2655;v00285/m14;v01114/m82\
    0 v02038/m825;v03967/m2625 v05213/m2637 v05213/m2646 v07497/m2655;v01156/m862 v02117/m825;v039\
    79/m2625 v05227/m2637 v05234/m2646 v07503/m2655;v01490/m257 v02315/m285;v04266/m2628 v05895/m2\
    639 v06424/m2649 v08928/m2658;v01453/m257 v02283/m285;v04255/m2628 v05884/m2639 v06403/m2649 v\
    08908/m2658;v01472/m258 v02298/m288;v04259/m2629 v05888/m2640 v06417/m2649 v08921/m2658;v01509\
    /m258 v02334/m286;v04259/m2631 v05888/m2642 v06445/m2649 v08942/m2658;v04266/m2630 v05895/m264\
    1 v06438/m2649 v08949/m2658;v02575/m261 v03132/m292;v05518/m2634 v08371/m2644 v09890/m2652 v11\
    033/m2661;v02559/m261 v03095/m292;v05490/m2634 v08337/m2644 v09855/m2652 v10995/m2661;v02614/m\
    261 v03182/m292;v05532/m2634 v08385/m2644 v09897/m2652 v11040/m2661"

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
      v09692 v12915 v13585 v14713;v00335;v01193 v02071;v04056 v05374 v05374 v07522;v00311;v011\
      30 v02055;v03986 v05241 v05241 v07510;v01227 v02134;v04036 v05318 v05346 v07515;v01567 v\
      02311;v04285 v05918 v06473 v08928;v01472 v02298;v04259 v05888 v06410 v08915;v01548 v0229\
      5;v04279 v05912 v06466 v08921;v01609 v02348;v04297 v05930 v06494 v08956;v04301 v05934 v0\
      6487 v08963;v02651 v03129;v05651 v08445 v09995 v11033;v02596 v03113;v05525 v08364 v0987\
      6 v11015;v02761 v03179;v05672 v08458 v10002 v11040"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v09692/m2125 v12915/m2146 v13585/m2157 v14713/m2173;v00335/m15;v01\
      193/m820 v02071/m826;v04056/m2625 v05374/m2637 v05374/m2646 v07522/m2656;v00311/m15;v011\
      30/m820 v02055/m826;v03986/m2625 v05241/m2637 v05241/m2646 v07510/m2655;v01227/m820 v021\
      34/m826;v04036/m2625 v05318/m2637 v05346/m2646 v07515/m2656;v01567/m257 v02311/m2622;v04\
      285/m2628 v05918/m2639 v06473/m2649 v08928/m2659;v01472/m257 v02298/m287;v04259/m2628 v0\
      5888/m2639 v06410/m2649 v08915/m2658;v01548/m257 v02295/m289;v04279/m2628 v05912/m2639 v\
      06466/m2649 v08921/m2659;v01609/m257 v02348/m2622;v04297/m2628 v05930/m2639 v06494/m264\
      9 v08956/m2659;v04301/m2628 v05934/m2639 v06487/m2649 v08963/m2659;v02651/m261 v03129/m2\
      93;v05651/m2634 v08445/m2644 v09995/m2652 v11033/m2662;v02596/m261 v03113/m293;v05525/m2\
      634 v08364/m2644 v09876/m2652 v11015/m2661;v02761/m261 v03179/m293;v05672/m2634 v08458/m\
      2644 v10002/m2652 v11040/m2662"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock021.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows024From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v03197;\
    v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v09713 v13017 v13526 v14\
    819;v00429;v01232 v02171;v04017 v05290 v05290 v07492;v00379;v01135 v02096;v03973 v05220 v0522\
    0 v07479;v01198 v02228;v04004 v05269 v05276 v07485;v01646 v02378;v04301 v05934 v06557 v09008;v\
    01509 v02334;v04259 v05888 v06431 v08935;v01609 v02348;v04297 v05930 v06522 v08982;v01685 v024\
    11;v04279 v05912 v06599 v09034;v04285 v05918 v06592 v09041;v02685 v03249;v05595 v08411 v09841 \
    v10989;v02601 v03203;v05504 v08350 v09806 v10976;v02766 v03249;v05609 v08411 v09848 v10989"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v09713/m2126 v1301\
    7/m2145 v13526/m2157 v14819/m2174;v00429/m15;v01232/m862 v02171/m826;v04017/m2625 v05290/m263\
    7 v05290/m2646 v07492/m2655;v00379/m14;v01135/m862 v02096/m825;v03973/m2625 v05220/m2637 v0522\
    0/m2646 v07479/m2655;v01198/m862 v02228/m825;v04004/m2625 v05269/m2637 v05276/m2646 v07485/m26\
    55;v01646/m257 v02378/m287;v04301/m2630 v05934/m2641 v06557/m2649 v09008/m2658;v01509/m257 v02\
    334/m285;v04259/m2630 v05888/m2641 v06431/m2649 v08935/m2658;v01609/m258 v02348/m289;v04297/m2\
    629 v05930/m2640 v06522/m2649 v08982/m2658;v01685/m257 v02411/m285;v04279/m2630 v05912/m2641 v\
    06599/m2649 v09034/m2658;v04285/m2630 v05918/m2641 v06592/m2649 v09041/m2658;v02685/m261 v0324\
    9/m293;v05595/m2634 v08411/m2644 v09841/m2652 v10989/m2661;v02601/m262 v03203/m292;v05504/m263\
    4 v08350/m2644 v09806/m2652 v10976/m2661;v02766/m262 v03249/m2664;v05609/m2634 v08411/m2682 v0\
    9848/m2652 v10989/m2703"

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
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v07736 v12861 v11149 v1476\
      6;v00472;v01424 v02779;v04116 v05679 v05679 v07707;v00491;v01345 v02711;v04086 v05574 v0\
      5574 v07672;v01403 v02766;v04109 v05609 v05637 v07700;v02630 v03221;v05644 v08465 v0970\
      6 v10719;v02575 v03132;v05518 v08371 v09638 v10649;v02651 v03129;v05651 v08445 v09713 v1\
      0712;v02685 v03249;v05595 v08411 v09692 v10677;v05623 v08431 v09678 v10698;v01701 v03225\
      \x3bv04360 v06793 v07841 v10719;v01733 v03241;v04336 v06729 v07801 v10572;v01717 v03136;\
      v04366 v06779 v07848 v10712"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v07736/m2187 v12861/m2200 v11149/m2212 v1\
    4766/m2223;v00472/m16;v01424/m863 v02779/m869;v04116/m2666 v05679/m2677 v05679/m2686 v07707/m2\
    698;v00491/m16;v01345/m863 v02711/m870;v04086/m2666 v05574/m2677 v05574/m2686 v07672/m2698;v01\
    403/m863 v02766/m870;v04109/m2666 v05609/m2677 v05637/m2686 v07700/m2698;v02630/m1294 v03221/m\
    1303;v05644/m2669 v08465/m2679 v09706/m2688 v10719/m2700;v02575/m1294 v03132/m1302;v05518/m266\
    9 v08371/m2679 v09638/m2688 v10649/m2700;v02651/m1294 v03129/m1303;v05651/m2669 v08445/m2679 v\
    09713/m2688 v10712/m2700;v02685/m1294 v03249/m1303;v05595/m2669 v08411/m2679 v09692/m2689 v106\
    77/m2700;v05623/m2669 v08431/m2679 v09678/m2688 v10698/m2700;v01701/m357 v03225/m398;v04360/m2\
    671 v06793/m2683 v07841/m2694 v10719/m2704;v01733/m357 v03241/m398;v04336/m2671 v06729/m2683 v\
    07801/m2694 v10572/m2704;v01717/m358 v03136/m399;v04366/m2672 v06779/m2684 v07848/m2694 v10712\
    /m2704"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows024From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v07828 v12972 v11209 v14862;v00491;v01345 v02711;v\
    04086 v05574 v05574 v07672;v00477;v01287 v02635;v04068 v05539 v05539 v07648;v01324 v02656;v040\
    79 v05546 v05553 v07654;v02575 v03132;v05518 v08371 v09638 v10649;v02559 v03095;v05490 v08337 \
    v09612 v10621;v02596 v03113;v05525 v08364 v09645 v10642;v02601 v03203;v05504 v08350 v09631 v10\
    628;v05511 v08357 v09624 v10635;v01733 v03241;v04336 v06729 v07801 v10572;v01705 v03229;v0431\
    8 v06710 v07781 v10530;v01745 v03186;v04342 v06722 v07808 v10565"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v07828/m2187 v12972/m2200 v11209/m2212 v14862/m2223;v00491/m16;v\
    01345/m863 v02711/m870;v04086/m2666 v05574/m2677 v05574/m2686 v07672/m2698;v00477/m17;v01287/m\
    863 v02635/m870;v04068/m2666 v05539/m2677 v05539/m2686 v07648/m2698;v01324/m863 v02656/m870;v0\
    4079/m2666 v05546/m2677 v05553/m2686 v07654/m2698;v02575/m1294 v03132/m1302;v05518/m2669 v0837\
    1/m2679 v09638/m2688 v10649/m2700;v02559/m1294 v03095/m1302;v05490/m2669 v08337/m2679 v09612/m\
    2688 v10621/m2700;v02596/m1294 v03113/m1303;v05525/m2669 v08364/m2679 v09645/m2688 v10642/m270\
    0;v02601/m1295 v03203/m1302;v05504/m2669 v08350/m2679 v09631/m2688 v10628/m2700;v05511/m2669 v\
    08357/m2679 v09624/m2688 v10635/m2700;v01733/m357 v03241/m398;v04336/m2671 v06729/m2683 v07801\
    /m2694 v10572/m2704;v01705/m359 v03229/m400;v04318/m2671 v06710/m2683 v07781/m2694 v10530/m270\
    4;v01745/m361 v03186/m399;v04342/m2672 v06722/m2684 v07808/m2694 v10565/m2704"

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
      6 v03582;v03126 v03561;v03176 v03582;v07808 v12915 v11149 v14713;v00499;v01441 v02706;v0\
      4122 v05658 v05658 v07672;v00515;v01366 v02669;v04092 v05560 v05560 v07661;v01403 v02685\
      \x3bv04109 v05595 v05623 v07665;v02706 v03237;v05658 v08472 v09720 v10572;v02614 v03182;\
      v05532 v08385 v09652 v10544;v02761 v03179;v05672 v08458 v09725 v10565;v02766 v03249;v056\
      09 v08411 v09678 v10551;v05637 v08431 v09692 v10558;v01717 v03136;v04366 v06779 v07828 v\
      10649;v01745 v03186;v04342 v06722 v07794 v10544;v01717 v03117;v04366 v06773 v07828 v1064\
      2"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v03616/\
    m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176/m368 v0358\
    2/m407;v07808/m2186 v12915/m2199 v11149/m2213 v14713/m2223;v00499/m19;v01441/m863 v02706/m869;\
    v04122/m2666 v05658/m2677 v05658/m2686 v07672/m2697;v00515/m236;v01366/m863 v02669/m869;v04092\
    /m2666 v05560/m2677 v05560/m2686 v07661/m2698;v01403/m864 v02685/m869;v04109/m2667 v05595/m267\
    7 v05623/m2686 v07665/m2697;v02706/m1294 v03237/m1303;v05658/m2669 v08472/m2679 v09720/m2688 v\
    10572/m2700;v02614/m1294 v03182/m1302;v05532/m2669 v08385/m2679 v09652/m2688 v10544/m2700;v027\
    61/m1294 v03179/m1303;v05672/m2669 v08458/m2679 v09725/m2689 v10565/m2700;v02766/m1295 v03249/\
    m2663;v05609/m2669 v08411/m2680 v09678/m2689 v10551/m2700;v05637/m2669 v08431/m2680 v09692/m26\
    88 v10558/m2700;v01717/m357 v03136/m398;v04366/m2671 v06779/m2683 v07828/m2694 v10649/m2704;v0\
    1745/m1298 v03186/m398;v04342/m2671 v06722/m2683 v07794/m2694 v10544/m2704;v01717/m363 v03117/\
    m398;v04366/m2675 v06773/m2683 v07828/m2695 v10642/m2704"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows024From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v0317\
      6 v03582;v03126 v03561;v07848 v13011 v11209 v14773;v00515;v01366 v02614;v04092 v05532 v0\
      5532 v07644;v00509;v01304 v02580;v04074 v05497 v05497 v07631;v01324 v02601;v04079 v0550\
      4 v05511 v07637;v02669 v03182;v05560 v08385 v09652 v10467;v02580 v03153;v05497 v08344 v0\
      9619 v10439;v02690 v03166;v05567 v08378 v09659 v10460;v02656 v03203;v05546 v08350 v0962\
      4 v10446;v05553 v08357 v09631 v10453;v01745 v03191;v04342 v06696 v07736 v10467;v01721 v0\
      3141;v04324 v06668 v07723 v10425;v01745 v03170;v04342 v06689 v07736 v10460"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v07848/m2186 v13\
    011/m2199 v11209/m2213 v14773/m2222;v00515/m16;v01366/m864 v02614/m869;v04092/m2667 v05532/m26\
    77 v05532/m2686 v07644/m2698;v00509/m20;v01304/m863 v02580/m870;v04074/m2666 v05497/m2677 v054\
    97/m2686 v07631/m2698;v01324/m864 v02601/m870;v04079/m2667 v05504/m2677 v05511/m2686 v07637/m2\
    698;v02669/m1294 v03182/m1304;v05560/m2669 v08385/m2680 v09652/m2689 v10467/m2700;v02580/m129\
    5 v03153/m1302;v05497/m2669 v08344/m2679 v09619/m2688 v10439/m2700;v02690/m1295 v03166/m1303;v\
    05567/m2669 v08378/m2680 v09659/m2689 v10460/m2700;v02656/m1295 v03203/m1304;v05546/m2669 v083\
    50/m2680 v09624/m2689 v10446/m2700;v05553/m2669 v08357/m2680 v09631/m2689 v10453/m2700;v01745/\
    m357 v03191/m400;v04342/m2673 v06696/m2683 v07736/m2694 v10467/m2704;v01721/m359 v03141/m400;v\
    04324/m2671 v06668/m2683 v07723/m2694 v10425/m2704;v01745/m363 v03170/m399;v04342/m2674 v06689\
    /m2683 v07736/m2695 v10460/m2704"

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
    3746;v10467 v13656 v13867 v15064;v00577;v02254 v03061;v04631 v06648 v06648 v08061;v00612;v0212\
    2 v03040;v04584 v06501 v06501 v08035;v02196 v03080;v04613 v06543 v06578 v08054;v02934 v03467;v\
    06613 v09075 v10247 v10917;v02829 v03378;v06438 v08949 v10226 v10884;v02949 v03375;v06620 v090\
    55 v10254 v10898;v02989 v03495;v06529 v08995 v10264 v10910;v06564 v09021 v10259 v10924;v03099 \
    v03604;v06766 v09345 v10705 v11468;v03157 v03617;v06682 v09258 v10516 v11441;v03136 v03620;v06\
    779 v09352 v10712 v11475"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 v0366\
    5/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v10467/m2188 v13656/m2202 v13867/m2214 \
    v15064/m2225;v00577/m23;v02254/m865 v03061/m871;v04631/m2668 v06648/m2678 v06648/m2687 v08061/\
    m2699;v00612/m23;v02122/m865 v03040/m871;v04584/m2668 v06501/m2678 v06501/m2687 v08035/m2699;v\
    02196/m865 v03080/m871;v04613/m2668 v06543/m2678 v06578/m2687 v08054/m2699;v02934/m1296 v03467\
    /m1306;v06613/m2670 v09075/m2681 v10247/m2690 v10917/m2701;v02829/m1296 v03378/m1305;v06438/m2\
    670 v08949/m2681 v10226/m2690 v10884/m2701;v02949/m1297 v03375/m1306;v06620/m2670 v09055/m268\
    1 v10254/m2691 v10898/m2701;v02989/m1296 v03495/m1306;v06529/m2670 v08995/m2681 v10264/m2690 v\
    10910/m2702;v06564/m2670 v09021/m2681 v10259/m2690 v10924/m2701;v03099/m1300 v03604/m1308;v067\
    66/m2676 v09345/m2685 v10705/m2696 v11468/m2705;v03157/m1300 v03617/m1308;v06682/m2676 v09258/\
    m2685 v10516/m2696 v11441/m2705;v03136/m1300 v03620/m1310;v06779/m2676 v09352/m2685 v10712/m26\
    96 v11475/m2705"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows024From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v10649 v\
    13762 v13978 v15095;v00612;v02122 v03040;v04584 v06501 v06501 v08035;v00582;v02043 v03025;v045\
    60 v06459 v06459 v08022;v02080 v03044;v04571 v06466 v06473 v08028;v02829 v03378;v06438 v08949 \
    v10226 v10884;v02795 v03341;v06403 v08908 v10216 v10872;v02850 v03359;v06445 v08942 v10233 v10\
    877;v02892 v03449;v06417 v08921 v10233 v10877;v06424 v08928 v10226 v10884;v03157 v03617;v0668\
    2 v09258 v10516 v11441;v03104 v03606;v06655 v09217 v10474 v11421;v03191 v03633;v06696 v09265 v\
    10523 v11448"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m37\
      2 v03746/m411;v03561/m372 v03730/m411;v10649/m2188 v13762/m2201 v13978/m2214 v15095/m222\
      4;v00612/m23;v02122/m865 v03040/m871;v04584/m2668 v06501/m2678 v06501/m2687 v08035/m2699\
      \x3bv00582/m24;v02043/m865 v03025/m871;v04560/m2668 v06459/m2678 v06459/m2687 v08022/m26\
      99;v02080/m865 v03044/m908;v04571/m2668 v06466/m2678 v06473/m2687 v08028/m2699;v02829/m1\
      296 v03378/m1305;v06438/m2670 v08949/m2681 v10226/m2690 v10884/m2701;v02795/m1296 v03341\
      /m1305;v06403/m2670 v08908/m2681 v10216/m2690 v10872/m2701;v02850/m1296 v03359/m1306;v06\
      445/m2670 v08942/m2681 v10233/m2690 v10877/m2701;v02892/m1296 v03449/m1305;v06417/m2670 \
      v08921/m2681 v10233/m2692 v10877/m2702;v06424/m2670 v08928/m2681 v10226/m2692 v10884/m27\
      02;v03157/m1300 v03617/m1308;v06682/m2676 v09258/m2685 v10516/m2696 v11441/m2705;v03104/\
      m1301 v03606/m1309;v06655/m2676 v09217/m2685 v10474/m2696 v11421/m2705;v03191/m1301 v036\
      33/m2665;v06696/m2676 v09265/m2685 v10523/m2696 v11448/m2705"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v10677 v13715 v1\
      4012 v14948;v00542;v02233 v02888;v04625 v06606 v06606 v07943;v00547;v02101 v02867;v0457\
      8 v06480 v06480 v07930;v02176 v02909;v04607 v06522 v06557 v07936;v02846 v03310;v06592 v0\
      9041 v10233 v10773;v02810 v03292;v06431 v08935 v10221 v10759;v02825 v03289;v06599 v0903\
      4 v10226 v10766;v02909 v03326;v06522 v08982 v10240 v10780;v06557 v09008 v10240 v10787;v0\
      3207 v03562;v06786 v09331 v10670 v11381;v03212 v03564;v06703 v09244 v10502 v11360;v0325\
      3 v03583;v06799 v09338 v10677 v11388"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m37\
      4 v03686/m410;v10677/m2188 v13715/m2201 v14012/m2214 v14948/m2224;v00542/m23;v02233/m86\
      5 v02888/m871;v04625/m2668 v06606/m2678 v06606/m2687 v07943/m2699;v00547/m24;v02101/m86\
      5 v02867/m871;v04578/m2668 v06480/m2678 v06480/m2687 v07930/m2699;v02176/m865 v02909/m87\
      1;v04607/m2668 v06522/m2678 v06557/m2687 v07936/m2699;v02846/m1297 v03310/m1306;v06592/m\
      2670 v09041/m2681 v10233/m2691 v10773/m2701;v02810/m1297 v03292/m1305;v06431/m2670 v0893\
      5/m2681 v10221/m2691 v10759/m2701;v02825/m1297 v03289/m1306;v06599/m2670 v09034/m2681 v1\
      0226/m2691 v10766/m2701;v02909/m1297 v03326/m1306;v06522/m2670 v08982/m2681 v10240/m269\
      3 v10780/m2701;v06557/m2670 v09008/m2681 v10240/m2691 v10787/m2701;v03207/m1300 v03562/m\
      1308;v06786/m2676 v09331/m2685 v10670/m2696 v11381/m2705;v03212/m1301 v03564/m1309;v0670\
      3/m2676 v09244/m2685 v10502/m2696 v11360/m2705;v03253/m1300 v03583/m1308;v06799/m2676 v0\
      9338/m2685 v10677/m2696 v11388/m2705"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows032From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v10523 v13715 v13867 v14948;v\
      00636;v02271 v03010;v04637 v06627 v06627 v07975;v00660;v02143 v02968;v04590 v06487 v0648\
      7 v07962;v02196 v02989;v04613 v06529 v06564 v07968;v03010 v03483;v06627 v09082 v10271 v1\
      0865;v02913 v03428;v06452 v08963 v10240 v10837;v02985 v03425;v06641 v09068 v10264 v10858\
      \x3bv03080 v03495;v06543 v08995 v10259 v10844;v06578 v09021 v10264 v10851;v03117 v03567;\
      v06773 v09311 v10642 v11333;v03170 v03588;v06689 v09237 v10495 v11320;v03136 v03567;v067\
      79 v09311 v10649 v11333"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v10523/m2188 v\
    13715/m2202 v13867/m2237 v14948/m2225;v00636/m23;v02271/m865 v03010/m908;v04637/m2668 v06627/m\
    2678 v06627/m2687 v07975/m2699;v00660/m25;v02143/m865 v02968/m908;v04590/m2668 v06487/m2678 v0\
    6487/m2687 v07962/m2699;v02196/m906 v02989/m908;v04613/m2714 v06529/m2678 v06564/m2687 v07968/\
    m2699;v03010/m1296 v03483/m1306;v06627/m2670 v09082/m2681 v10271/m2690 v10865/m2702;v02913/m12\
    96 v03428/m1305;v06452/m2670 v08963/m2681 v10240/m2692 v10837/m2702;v02985/m1297 v03425/m1306;\
    v06641/m2670 v09068/m2681 v10264/m2691 v10858/m2702;v03080/m1297 v03495/m2706;v06543/m2670 v08\
    995/m2717 v10259/m2727 v10844/m2702;v06578/m2670 v09021/m2717 v10264/m2728 v10851/m2702;v03117\
    /m1300 v03567/m1310;v06773/m2676 v09311/m2685 v10642/m2696 v11333/m2705;v03170/m1367 v03588/m1\
    310;v06689/m2676 v09237/m2685 v10495/m2696 v11320/m2705;v03136/m1367 v03567/m1742;v06779/m271\
    5 v09311/m2718 v10649/m2696 v11333/m2730"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v10712 v13814 v13978 v15009;v00660;v02143 v0291\
    3;v04590 v06452 v06452 v07905;v00641;v02060 v02871;v04566 v06410 v06410 v07892;v02080 v02892;v\
    04571 v06417 v06424 v07898;v02968 v03428;v06487 v08963 v10240 v10787;v02871 v03399;v06410 v089\
    15 v10221 v10759;v02964 v03412;v06494 v08956 v10240 v10780;v03044 v03449;v06466 v08921 v10226 \
    v10766;v06473 v08928 v10233 v10773;v03170 v03592;v06689 v09210 v10460 v11294;v03121 v03571;v06\
    662 v09184 v10418 v11281;v03191 v03592;v06696 v09210 v10467 v11294"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v10712/m2188 v13814/m2202 v13978\
      /m2237 v15009/m2225;v00660/m23;v02143/m906 v02913/m908;v04590/m2714 v06452/m2678 v06452/\
      m2687 v07905/m2699;v00641/m24;v02060/m865 v02871/m908;v04566/m2668 v06410/m2678 v06410/m\
      2687 v07892/m2699;v02080/m906 v02892/m908;v04571/m2714 v06417/m2678 v06424/m2687 v07898/\
      m2699;v02968/m1296 v03428/m1307;v06487/m2670 v08963/m2717 v10240/m2727 v10787/m2702;v028\
      71/m1296 v03399/m1305;v06410/m2670 v08915/m2681 v10221/m2692 v10759/m2702;v02964/m1297 v\
      03412/m1306;v06494/m2670 v08956/m2717 v10240/m2728 v10780/m2702;v03044/m1296 v03449/m130\
      7;v06466/m2670 v08921/m2717 v10226/m2727 v10766/m2702;v06473/m2670 v08928/m2717 v10233/m\
      2727 v10773/m2702;v03170/m1300 v03592/m1311;v06689/m2715 v09210/m2685 v10460/m2696 v1129\
      4/m2705;v03121/m1301 v03571/m1311;v06662/m2676 v09184/m2685 v10418/m2696 v11281/m2705;v0\
      3191/m1368 v03592/m1743;v06696/m2715 v09210/m2718 v10467/m2696 v11294/m2730"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block021.Rows032From000

open EN.Certificate.ReplayGluingRows.Block021



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19978 v23834 v28026 v33511 v28026 v33511 v41182 v41971 v238\
    64 v44862 v33720 v45258 v33720 v45258 v42259 v46652;v02612;v06276 v12537 v10346 v14676;v16559 \
    v22187 v22187 v23669 v18721 v26290 v28542 v33342 v18721 v28542 v26290 v33342 v20476 v29997 v29\
    997 v36270;v02701;v06220 v12527 v10287 v14665;v16551 v22182 v22182 v23667 v18710 v26284 v2853\
    4 v33337 v18710 v28534 v26284 v33337 v20464 v29990 v29990 v36268;v06269 v12534 v10318 v14658;v\
    16558 v22183 v22184 v23668 v18716 v26283 v28536 v33338 v18717 v28535 v26285 v33339 v20472 v299\
    89 v29991 v36269;v09656 v12864 v13496 v14767;v18645 v25878 v28290 v32649 v22976 v30545 v38294 \
    v39198 v27313 v37267 v37234 v41192 v29374 v37630 v41239 v42464;v09643 v12911 v13478 v14845;v18\
    634 v25866 v28282 v32646 v22957 v30531 v38288 v39193 v27303 v37251 v37226 v41190 v29349 v3761\
    5 v41229 v42462;v09696 v12917 v13591 v14714;v18647 v25879 v28292 v32651 v22980 v30542 v38295 v\
    39197 v27314 v37268 v37235 v41193 v29376 v37628 v41240 v42463;v09718 v13020 v13532 v14821;v186\
    43 v25876 v28289 v32647 v22966 v30521 v38289 v39194 v27311 v37262 v37232 v41195 v29359 v37604 \
    v41238 v42465;v18644 v25877 v28288 v32648 v22975 v30541 v38290 v39195 v27310 v37263 v37231 v41\
    194 v29369 v37625 v41237 v42466;v07741 v12865 v11154 v14770;v17331 v24336 v25367 v32649 v1973\
    9 v27077 v35255 v39198 v20481 v32861 v30003 v41192 v21287 v34047 v36258 v42464;v07833 v12976 v\
    11214 v14866;v17322 v24326 v25363 v32643 v19728 v27064 v35252 v39191 v20465 v32854 v30000 v411\
    88 v21277 v34039 v36253 v42457;v07813 v12919 v11154 v14717;v17334 v24338 v25369 v32651 v19739 \
    v27075 v35255 v39197 v20483 v32860 v30004 v41193 v21287 v34045 v36258 v42463"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19978/m2516 v23834/m2519 v28026/m2523 v33511/m2524 v28026/m\
    2526 v33511/m2527 v41182/m2531 v41971/m2534 v23864/m2538 v44862/m2541 v33720/m2545 v45258/m254\
    6 v33720/m2548 v45258/m2549 v42259/m2551 v46652/m2555;v02612/m353;v06276/m2707 v12537/m2719 v1\
    0346/m2732 v14676/m2741;v16559/m2751 v22187/m2759 v22187/m2767 v23669/m2777 v18721/m2784 v2629\
    0/m2793 v28542/m2799 v33342/m2808 v18721/m2814 v28542/m2823 v26290/m2831 v33342/m2839 v20476/m\
    2846 v29997/m2853 v29997/m2859 v36270/m2867;v02701/m353;v06220/m2707 v12527/m2720 v10287/m273\
    2 v14665/m2742;v16551/m2751 v22182/m2759 v22182/m2767 v23667/m2777 v18710/m2784 v26284/m2793 v\
    28534/m2799 v33337/m2808 v18710/m2814 v28534/m2823 v26284/m2831 v33337/m2839 v20464/m2846 v299\
    90/m2853 v29990/m2859 v36268/m2867;v06269/m2707 v12534/m2720 v10318/m2731 v14658/m2742;v16558/\
    m2751 v22183/m2759 v22184/m2767 v23668/m2777 v18716/m2783 v26283/m2793 v28536/m2799 v33338/m28\
    08 v18717/m2814 v28535/m2823 v26285/m2831 v33339/m2839 v20472/m2846 v29989/m2853 v29991/m2859 \
    v36269/m2867;v09656/m2708 v12864/m2721 v13496/m2733 v14767/m2743;v18645/m2752 v25878/m2760 v28\
    290/m2768 v32649/m2778 v22976/m2785 v30545/m2794 v38294/m2800 v39198/m2809 v27313/m2816 v37267\
    /m2824 v37234/m2832 v41192/m2840 v29374/m2847 v37630/m2854 v41239/m2860 v42464/m2868;v09643/m2\
    709 v12911/m2721 v13478/m2734 v14845/m2743;v18634/m2752 v25866/m2760 v28282/m2769 v32646/m277\
    8 v22957/m2785 v30531/m2794 v38288/m2800 v39193/m2809 v27303/m2816 v37251/m2824 v37226/m2833 v\
    41190/m2840 v29349/m2847 v37615/m2854 v41229/m2860 v42462/m2868;v09696/m2708 v12917/m2722 v135\
    91/m2734 v14714/m2743;v18647/m2752 v25879/m2760 v28292/m2769 v32651/m2778 v22980/m2785 v30542/\
    m2794 v38295/m2800 v39197/m2809 v27314/m2816 v37268/m2824 v37235/m2833 v41193/m2840 v29376/m28\
    47 v37628/m2854 v41240/m2860 v42463/m2868;v09718/m2709 v13020/m2721 v13532/m2734 v14821/m2744;\
    v18643/m2752 v25876/m2760 v28289/m2769 v32647/m2778 v22966/m2785 v30521/m2794 v38289/m2800 v39\
    194/m2809 v27311/m2816 v37262/m2824 v37232/m2833 v41195/m2840 v29359/m2847 v37604/m2854 v41238\
    /m2860 v42465/m2868;v18644/m2752 v25877/m2760 v28288/m2769 v32648/m2778 v22975/m2785 v30541/m2\
    794 v38290/m2800 v39195/m2809 v27310/m2815 v37263/m2824 v37231/m2833 v41194/m2840 v29369/m284\
    7 v37625/m2854 v41237/m2860 v42466/m2868;v07741/m2710 v12865/m2723 v11154/m2735 v14770/m2745;v\
    17331/m2753 v24336/m2761 v25367/m2770 v32649/m2779 v19739/m2786 v27077/m2795 v35255/m2801 v391\
    98/m2810 v20481/m2817 v32861/m2825 v30003/m2834 v41192/m2841 v21287/m2848 v34047/m2855 v36258/\
    m2861 v42464/m2869;v07833/m2710 v12976/m2723 v11214/m2735 v14866/m2745;v17322/m2753 v24326/m27\
    61 v25363/m2771 v32643/m2779 v19728/m2786 v27064/m2795 v35252/m2801 v39191/m2810 v20465/m2817 \
    v32854/m2825 v30000/m2835 v41188/m2841 v21277/m2848 v34039/m2855 v36253/m2861 v42457/m2869;v07\
    813/m2711 v12919/m2724 v11154/m2736 v14717/m2745;v17334/m2753 v24338/m2761 v25369/m2771 v32651\
    /m2779 v19739/m2787 v27075/m2795 v35255/m2802 v39197/m2810 v20483/m2817 v32860/m2825 v30004/m2\
    835 v41193/m2841 v21287/m2849 v34045/m2855 v36258/m2862 v42463/m2869"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00016;v00234;v00875;v00051;v00199;v00801;v00265;v0085\
      9;v00407;v01252;v00347;v01155;v00337;v01197;v00431;v01237;v01270;v00473;v01429;v00492;v0\
      1350;v00501;v01445"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00016/m0;v00234/m12;v00875/m253;v00051/m0;v00199/m12;v0080\
    1/m253;v00265/m12;v00859/m253;v00407/m15;v01252/m820;v00347/m14;v01155/m820;v00337/m15;v01197/\
    m820;v00431/m15;v01237/m862;v01270/m820;v00473/m16;v01429/m863;v00492/m16;v01350/m863;v00501/m\
    19;v01445/m863"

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

end EN.Certificate.ReplayGluingRows.Block021.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block021 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block021



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block021.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block021.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block021.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block021.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block021.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block021.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block021.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block021.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block021
end
end
