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
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block020Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock020.B0003

/-! Check gluing witnesses and assemble the verified table for block 020. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock020.B0000 -/
section
/- ENReplay.Batches.GluingBlock020.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows000From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v01885;v00270;v01954;v00329\
      \x3bv01864;v00305;v01975;v00364;v01991;v01917;v00474;v01272;v00490;v01330;v00502;v01293;\
      v01309;v00514;v01351;v02552;v02565;v02586;v02565;v02586"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v01885/m247;v00270/m10;v01954/m249;v00329/m10;v01864/m249;v00305/m10;v01975/m2\
      49;v00364/m10;v01991/m249;v01917/m249;v00474/m16;v01272/m349;v00490/m17;v01330/m349;v005\
      02/m19;v01293/m349;v01309/m349;v00514/m18;v01351/m349;v02552/m354;v02565/m353;v02586/m35\
      3;v02565/m354;v02586/m354"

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
    3;v00489;v00610;v00575;v00540;v00658;v00634;v01991;v00329;v01864;v00399;v01832;v00329;v01864;v\
    00423;v01885;v01848;v00490;v01330;v00471;v01409;v00514;v01351;v01388;v00495;v01430;v02565;v026\
    20;v02641;v02662;v02675"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m1;v00\
    215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v00017/m1;v0\
    0161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v00470/m20;v00513/m\
    21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v01991/m247;v00329/m10;v0\
    1864/m249;v00399/m10;v01832/m249;v00329/m11;v01864/m814;v00423/m10;v01885/m249;v01848/m249;v00\
    490/m17;v01330/m349;v00471/m17;v01409/m349;v00514/m17;v01351/m350;v01388/m349;v00495/m20;v0143\
    0/m349;v02565/m353;v02620/m353;v02641/m353;v02662/m354;v02675/m353"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows000From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v01892;v00290;v01964;v00349;v01874;v00318;v01982;v00384;\
    v02001;v01927;v00486;v01278;v00503;v01336;v00503;v01296;v01315;v00519;v01357;v02559;v02580;v02\
    601;v02575;v02596"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/\
      m8;v00190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;\
      v00200/m12;v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;\
      v00490/m21;v00514/m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v01892/m247\
      \x3bv00290/m10;v01964/m249;v00349/m10;v01874/m249;v00318/m10;v01982/m249;v00384/m10;v020\
      01/m249;v01927/m249;v00486/m19;v01278/m349;v00503/m17;v01336/m349;v00503/m21;v01296/m350\
      \x3bv01315/m349;v00519/m22;v01357/m349;v02559/m354;v02580/m353;v02601/m353;v02575/m354;v\
      02596/m354"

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
      1 v01791;v01462 v01759;v01578 v01807;v01599 v01819;v04776 v07142 v07269 v09925;v00877 v0\
      1521;v04782 v07215 v07155 v09946;v00907 v01558;v04757 v07226 v07135 v09911;v00893 v01463\
      \x3bv04789 v07221 v07109 v09820;v00926 v01579;v04809 v07240 v07168 v09960;v04802 v07233 \
      v07182 v09974;v01278 v01698;v04990 v07407 v09744 v10929;v01296 v01713;v04994 v07413 v097\
      47 v10939;v01336 v01730;v04994 v07420 v09747 v10933;v05001 v07432 v09747 v10939;v01357 v\
      01741;v05008 v07425 v09754 v10949;v05490 v07711 v09855 v11115;v05497 v07723 v09862 v1112\
      8;v05504 v07717 v09806 v11082;v05518 v07730 v09890 v11135;v05525 v07743 v09876 v11156"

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
      819/m76;v04776/m1653 v07142/m1657 v07269/m1661 v09925/m1669;v00877/m46 v01521/m65;v04782\
      /m2032 v07215/m2037 v07155/m2047 v09946/m2054;v00907/m45 v01558/m65;v04757/m2032 v07226/\
      m2037 v07135/m2047 v09911/m2054;v00893/m46 v01463/m65;v04789/m2032 v07221/m2037 v07109/m\
      2047 v09820/m2054;v00926/m46 v01579/m65;v04809/m2032 v07240/m2037 v07168/m2047 v09960/m2\
      054;v04802/m2032 v07233/m2037 v07182/m2047 v09974/m2054;v01278/m55 v01698/m71;v04990/m20\
      34 v07407/m2041 v09744/m2052 v10929/m2055;v01296/m56 v01713/m73;v04994/m2034 v07413/m204\
      1 v09747/m2049 v10939/m2055;v01336/m55 v01730/m71;v04994/m2035 v07420/m2041 v09747/m205\
      2 v10933/m2058;v05001/m2035 v07432/m2041 v09747/m2051 v10939/m2058;v01357/m55 v01741/m16\
      49;v05008/m2034 v07425/m2041 v09754/m2051 v10949/m2055;v05490/m2036 v07711/m2045 v09855/\
      m2053 v11115/m2060;v05497/m2036 v07723/m2045 v09862/m2053 v11128/m2060;v05504/m2036 v077\
      17/m2045 v09806/m2053 v11082/m2060;v05518/m2036 v07730/m2045 v09890/m2053 v11135/m2060;v\
      05525/m2036 v07743/m2045 v09876/m2053 v11156/m2060"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows000From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v02001;v00349;v01874;v00412;v01839;v00349;v01874;v0\
      0436;v01892;v01855;v00503;v01336;v00482;v01415;v00521;v01354;v01394;v00496;v01433;v02580\
      \x3bv02635;v02656;v02669;v02690"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v02001/m247;v00349/m10;v01874\
      /m249;v00412/m10;v01839/m249;v00349/m11;v01874/m814;v00436/m10;v01892/m249;v01855/m249;v\
      00503/m17;v01336/m349;v00482/m20;v01415/m349;v00521/m20;v01354/m350;v01394/m349;v00496/m\
      22;v01433/m350;v02580/m353;v02635/m353;v02656/m353;v02669/m354;v02690/m353"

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
    v01807;v04809 v07168 v07240 v09960;v00907 v01558;v04757 v07226 v07135 v09911;v00944 v01621;v04\
    751 v07246 v07129 v09904;v00907 v01484;v04757 v07226 v07103 v09813;v00972 v01637;v04776 v0726\
    9 v07142 v09925;v04770 v07257 v07149 v09939;v01296 v01713;v04994 v07413 v09747 v10939;v01275 v\
    01695;v05012 v07438 v09758 v10956;v01354 v01741;v05026 v07425 v09781 v10949;v05030 v07462 v097\
    70 v10967;v01333 v01727;v05037 v07451 v09785 v10962;v05497 v07723 v09862 v11128;v05539 v07781 \
    v09904 v11170;v05546 v07755 v09813 v11089;v05560 v07794 v09932 v11176;v05567 v07815 v09918 v11\
    189"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m6;v00\
    802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m65;v00904/m4\
    7 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;v00749/m49 v01272\
    /m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;v00892/m51 v01462/m69;v\
    00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;v01351/m56 v01738/m73;v01330/\
    m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;v01462/m58 v01759/m78;v01599/m58 v0\
    1819/m78;v01578/m58 v01807/m78;v04809/m1653 v07168/m1657 v07240/m1661 v09960/m1669;v00907/m45 \
    v01558/m65;v04757/m2032 v07226/m2037 v07135/m2047 v09911/m2054;v00944/m45 v01621/m65;v04751/m2\
    032 v07246/m2037 v07129/m2047 v09904/m2054;v00907/m47 v01484/m65;v04757/m2033 v07226/m2039 v07\
    103/m2047 v09813/m2054;v00972/m45 v01637/m65;v04776/m2032 v07269/m2037 v07142/m2047 v09925/m20\
    54;v04770/m2032 v07257/m2037 v07149/m2047 v09939/m2054;v01296/m56 v01713/m73;v04994/m2034 v074\
    13/m2041 v09747/m2049 v10939/m2055;v01275/m56 v01695/m2031;v05012/m2034 v07438/m2041 v09758/m2\
    049 v10956/m2055;v01354/m56 v01741/m73;v05026/m2034 v07425/m2043 v09781/m2052 v10949/m2057;v05\
    030/m2034 v07462/m2041 v09770/m2051 v10967/m2055;v01333/m56 v01727/m2031;v05037/m2034 v07451/m\
    2041 v09785/m2049 v10962/m2055;v05497/m2036 v07723/m2045 v09862/m2053 v11128/m2060;v05539/m203\
    6 v07781/m2045 v09904/m2053 v11170/m2060;v05546/m2036 v07755/m2045 v09813/m2053 v11089/m2060;v\
    05560/m2036 v07794/m2045 v09932/m2053 v11176/m2060;v05567/m2036 v07815/m2045 v09918/m2053 v111\
    89/m2060"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows000From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541\
      \x3bv00957 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;\
      v00839 v01351;v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v013\
      09 v01710;v01388 v01738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v\
      01819;v01636 v01819;v04828 v07175 v07269 v09883;v00905 v01542;v04795 v07226 v07162 v0986\
      9;v00958 v01558;v04764 v07252 v07135 v09862;v00905 v01463;v04795 v07226 v07109 v09806;v0\
      0970 v01600;v04828 v07269 v07175 v09883;v04822 v07263 v07182 v09897;v01315 v01713;v0500\
      1 v07413 v09747 v10933;v01312 v01711;v05019 v07445 v09765 v10939;v01394 v01741;v05030 v0\
      7425 v09770 v10946;v05051 v07462 v09781 v10949;v01391 v01739;v05055 v07457 v09774 v10949\
      \x3bv05511 v07723 v09869 v11122;v05553 v07788 v09911 v11128;v05588 v07755 v09820 v11082;\
      v05623 v07794 v09967 v11142;v05630 v07815 v09953 v11163"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m64;v0\
    0839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m66;v00969/m\
    46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67;v00839/m50 v0135\
    1/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/m70;v00969/m53 v01599/m70;\
    v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/m74;v01388/m56 v01738/m75;v01557\
    /m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/m79;v01636/m57 v01819/m79;v01636/m58 v\
    01819/m80;v04828/m1653 v07175/m1658 v07269/m1663 v09883/m1669;v00905/m46 v01542/m65;v04795/m20\
    32 v07226/m2038 v07162/m2047 v09869/m2054;v00958/m46 v01558/m66;v04764/m2032 v07252/m2037 v071\
    35/m2048 v09862/m2054;v00905/m48 v01463/m66;v04795/m2033 v07226/m2040 v07109/m2048 v09806/m205\
    4;v00970/m46 v01600/m66;v04828/m2032 v07269/m2038 v07175/m2048 v09883/m2054;v04822/m2032 v0726\
    3/m2038 v07182/m2048 v09897/m2054;v01315/m55 v01713/m74;v05001/m2034 v07413/m2042 v09747/m205\
    0 v10933/m2055;v01312/m56 v01711/m75;v05019/m2034 v07445/m2041 v09765/m2050 v10939/m2056;v0139\
    4/m55 v01741/m74;v05030/m2035 v07425/m2044 v09770/m2052 v10946/m2056;v05051/m2034 v07462/m204\
    2 v09781/m2051 v10949/m2059;v01391/m56 v01739/m75;v05055/m2034 v07457/m2042 v09774/m2050 v1094\
    9/m2056;v05511/m2036 v07723/m2046 v09869/m2053 v11122/m2060;v05553/m2036 v07788/m2045 v09911/m\
    2053 v11128/m2061;v05588/m2036 v07755/m2046 v09820/m2053 v11082/m2061;v05623/m2036 v07794/m204\
    6 v09967/m2053 v11142/m2061;v05630/m2036 v07815/m2046 v09953/m2053 v11163/m2061"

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
      0544;v00638;v00659;v01896;v00280;v01960;v00339;v01870;v00309;v01978;v00374;v01997;v01923\
      \x3bv00477;v01287;v00491;v01345;v00509;v01304;v01324;v00515;v01366;v02559;v02575;v02596;\
      v02580;v02601"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11\
      \x3bv00373/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m1\
      4;v00329/m15;v00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m2\
      4;v00544/m23;v00638/m23;v00659/m26;v01896/m247;v00280/m10;v01960/m249;v00339/m10;v01870/\
      m249;v00309/m11;v01978/m814;v00374/m10;v01997/m249;v01923/m249;v00477/m16;v01287/m349;v0\
      0491/m17;v01345/m349;v00509/m19;v01304/m349;v01324/m349;v00515/m18;v01366/m349;v02559/m3\
      53;v02575/m353;v02596/m353;v02580/m354;v02601/m354"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows008From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v011\
      20 v02049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v\
      02620;v01864 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v0256\
      5;v01351 v02662;v02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v0\
      4509 v06235 v12322 v12559;v01108 v02029;v05066 v09508 v08616 v12746;v01142 v02066;v0508\
      7 v09513 v08556 v12759;v01121 v02050;v05101 v09520 v08630 v12753;v01123 v02087;v05073 v0\
      9520 v08602 v12789;v05094 v09527 v08582 v12773;v01287 v02635;v04068 v05539 v07246 v09904\
      \x3bv01345 v02711;v04086 v05574 v07257 v09939;v01304 v02580;v04074 v05497 v07252 v09862;\
      v04079 v05553 v07226 v09911;v01366 v02669;v04092 v05560 v07263 v09932;v05490 v09612 v098\
      55 v13458;v05518 v09638 v09890 v13472;v05525 v09645 v09876 v13465;v05497 v09619 v09862 v\
      13479;v05504 v09631 v09806 v13505"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v04509/m1675 v06235/m1684 v12322/m1691 v12559/m1703;v01108/m126 v020\
    29/m159;v05066/m2063 v09508/m2075 v08616/m2084 v12746/m2100;v01142/m126 v02066/m159;v05087/m20\
    63 v09513/m2075 v08556/m2084 v12759/m2100;v01121/m126 v02050/m159;v05101/m2063 v09520/m2075 v0\
    8630/m2084 v12753/m2100;v01123/m127 v02087/m159;v05073/m2063 v09520/m2076 v08602/m2084 v12789/\
    m2100;v05094/m2063 v09527/m2076 v08582/m2084 v12773/m2100;v01287/m143 v02635/m180;v04068/m206\
    6 v05539/m2078 v07246/m2091 v09904/m2106;v01345/m143 v02711/m180;v04086/m2066 v05574/m2078 v07\
    257/m2091 v09939/m2106;v01304/m143 v02580/m180;v04074/m2066 v05497/m2078 v07252/m2091 v09862/m\
    2106;v04079/m2067 v05553/m2078 v07226/m2092 v09911/m2106;v01366/m143 v02669/m179;v04092/m2066 \
    v05560/m2078 v07263/m2091 v09932/m2106;v05490/m2070 v09612/m2081 v09855/m2095 v13458/m2110;v05\
    518/m2070 v09638/m2081 v09890/m2095 v13472/m2110;v05525/m2070 v09645/m2081 v09876/m2095 v13465\
    /m2110;v05497/m2070 v09619/m2082 v09862/m2095 v13479/m2111;v05504/m2070 v09631/m2081 v09806/m2\
    095 v13505/m2110"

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
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v020\
    06;v00339;v01870;v00403;v01835;v00333;v01867;v00427;v01888;v01851;v00491;v01345;v00472;v01424;\
    v00515;v01366;v01403;v00499;v01441;v02575;v02630;v02651;v02669;v02685"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052/m0;v\
    00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m14;v00490/m\
    17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m24;v00635/m24;v02\
    006/m247;v00339/m10;v01870/m249;v00403/m11;v01835/m814;v00333/m11;v01867/m814;v00427/m11;v0188\
    8/m814;v01851/m814;v00491/m17;v01345/m349;v00472/m17;v01424/m349;v00515/m17;v01366/m350;v01403\
    /m349;v00499/m20;v01441/m349;v02575/m353;v02630/m353;v02651/m353;v02669/m353;v02685/m353"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows008From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v0\
      2165;v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717\
      \x3bv01975 v02586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;\
      v02107 v03034;v02239 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v04549 v06375 v123\
      03 v12573;v01142 v02066;v05087 v09513 v08556 v12759;v01239 v02150;v05171 v09534 v08538 v\
      12796;v01184 v02066;v05185 v09541 v08556 v12759;v01220 v02166;v05122 v09553 v08550 v1281\
      2;v05178 v09567 v08544 v12806;v01345 v02711;v04086 v05574 v07257 v09939;v01424 v02779;v0\
      4116 v05679 v07275 v10044;v01366 v02614;v04092 v05532 v07263 v09897;v04109 v05637 v0723\
      3 v09974;v01441 v02706;v04122 v05658 v07281 v10037;v05518 v09638 v09890 v13472;v05644 v0\
      9706 v10030 v13566;v05651 v09713 v09995 v13526;v05560 v09652 v09932 v13491;v05595 v0969\
      2 v09841 v13585"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v04549\
    /m1675 v06375/m1684 v12303/m1691 v12573/m1703;v01142/m126 v02066/m159;v05087/m2063 v09513/m207\
    5 v08556/m2084 v12759/m2100;v01239/m126 v02150/m159;v05171/m2063 v09534/m2075 v08538/m2084 v12\
    796/m2100;v01184/m126 v02066/m160;v05185/m2063 v09541/m2075 v08556/m2085 v12759/m2101;v01220/m\
    127 v02166/m159;v05122/m2063 v09553/m2075 v08550/m2084 v12812/m2100;v05178/m2063 v09567/m2075 \
    v08544/m2084 v12806/m2100;v01345/m143 v02711/m180;v04086/m2066 v05574/m2078 v07257/m2091 v0993\
    9/m2106;v01424/m143 v02779/m179;v04116/m2066 v05679/m2078 v07275/m2091 v10044/m2106;v01366/m14\
    4 v02614/m179;v04092/m2068 v05532/m2078 v07263/m2093 v09897/m2106;v04109/m2067 v05637/m2078 v0\
    7233/m2092 v09974/m2106;v01441/m143 v02706/m179;v04122/m2066 v05658/m2078 v07281/m2091 v10037/\
    m2106;v05518/m2070 v09638/m2081 v09890/m2095 v13472/m2110;v05644/m2070 v09706/m2081 v10030/m20\
    95 v13566/m2110;v05651/m2070 v09713/m2081 v09995/m2095 v13526/m2110;v05560/m2070 v09652/m2082 \
    v09932/m2095 v13491/m2111;v05595/m2070 v09692/m2082 v09841/m2095 v13585/m2110"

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
    65 v02903;v02065 v02882;v02181 v02979;v04532 v06277 v12313 v12538;v01144 v02108;v05080 v09513 \
    v08623 v12780;v01260 v02182;v05150 v09548 v08563 v12766;v01218 v02129;v05164 v09553 v08636 v12\
    785;v01186 v02219;v05115 v09541 v08609 v12789;v05157 v09560 v08589 v12773;v01324 v02656;v0407\
    9 v05546 v07226 v09813;v01403 v02766;v04109 v05609 v07233 v09848;v01324 v02601;v04079 v05504 v\
    07226 v09806;v04104 v05588 v07221 v09820;v01403 v02685;v04109 v05595 v07233 v09841;v05511 v096\
    24 v09869 v13498;v05623 v09678 v09967 v13578;v05630 v09685 v09953 v13545;v05553 v09631 v09911 \
    v13505;v05588 v09673 v09820 v13606"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v04532/m1675 v06277/m1684 v1\
    2313/m1693 v12538/m1705;v01144/m127 v02108/m159;v05080/m2063 v09513/m2076 v08623/m2084 v12780/\
    m2102;v01260/m126 v02182/m159;v05150/m2063 v09548/m2075 v08563/m2084 v12766/m2102;v01218/m126 \
    v02129/m160;v05164/m2063 v09553/m2076 v08636/m2085 v12785/m2102;v01186/m127 v02219/m159;v05115\
    /m2063 v09541/m2076 v08609/m2084 v12789/m2102;v05157/m2063 v09560/m2076 v08589/m2084 v12773/m2\
    102;v01324/m143 v02656/m180;v04079/m2066 v05546/m2078 v07226/m2091 v09813/m2106;v01403/m143 v0\
    2766/m180;v04109/m2066 v05609/m2078 v07233/m2091 v09848/m2106;v01324/m144 v02601/m180;v04079/m\
    2068 v05504/m2078 v07226/m2093 v09806/m2106;v04104/m2066 v05588/m2078 v07221/m2091 v09820/m210\
    6;v01403/m144 v02685/m179;v04109/m2068 v05595/m2078 v07233/m2093 v09841/m2106;v05511/m2070 v09\
    624/m2081 v09869/m2095 v13498/m2110;v05623/m2070 v09678/m2081 v09967/m2095 v13578/m2110;v05630\
    /m2070 v09685/m2081 v09953/m2095 v13545/m2110;v05553/m2070 v09631/m2082 v09911/m2095 v13505/m2\
    111;v05588/m2070 v09673/m2082 v09820/m2095 v13606/m2111"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock020.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows008From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v06100 v08705 v12383 v12689;v01447 v02277;v07097 v09799 v11982 v13055;\
    v01484 v02309;v07103 v09813 v11953 v13068;v01463 v02293;v07109 v09820 v11988 v13062;v01500 v02\
    325;v07116 v09834 v11994 v13098;v07123 v09848 v11970 v13082;v02559 v03095;v05490 v08337 v0985\
    5 v10995;v02575 v03132;v05518 v08371 v09890 v11033;v02580 v03153;v05497 v08344 v09862 v11002;v\
    05511 v08357 v09869 v11008;v02614 v03182;v05532 v08385 v09897 v11040;v07627 v10411 v13030 v138\
    26;v07631 v10425 v13041 v13846;v07637 v10432 v13034 v13839;v07631 v10439 v13041 v13853;v07637 \
    v10453 v13034 v13881"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v06100/m1678 v08705/m1685 v12383/m1696 v12689/m170\
    6;v01447/m128 v02277/m161;v07097/m2064 v09799/m2077 v11982/m2086 v13055/m2103;v01484/m128 v023\
    09/m161;v07103/m2064 v09813/m2077 v11953/m2086 v13068/m2103;v01463/m129 v02293/m162;v07109/m20\
    65 v09820/m2077 v11988/m2087 v13062/m2103;v01500/m129 v02325/m162;v07116/m2065 v09834/m2077 v1\
    1994/m2087 v13098/m2103;v07123/m2064 v09848/m2077 v11970/m2086 v13082/m2103;v02559/m145 v03095\
    /m181;v05490/m2069 v08337/m2079 v09855/m2094 v10995/m2107;v02575/m145 v03132/m181;v05518/m206\
    9 v08371/m2079 v09890/m2094 v11033/m2107;v02580/m146 v03153/m181;v05497/m2069 v08344/m2079 v09\
    862/m2094 v11002/m2107;v05511/m2069 v08357/m2079 v09869/m2094 v11008/m2107;v02614/m145 v03182/\
    m181;v05532/m2069 v08385/m2079 v09897/m2094 v11040/m2107;v07627/m2071 v10411/m2083 v13030/m209\
    6 v13826/m2112;v07631/m2071 v10425/m2083 v13041/m2096 v13846/m2112;v07637/m2072 v10432/m2083 v\
    13034/m2097 v13839/m2112;v07631/m2073 v10439/m2083 v13041/m2098 v13853/m2112;v07637/m2074 v104\
    53/m2083 v13034/m2099 v13881/m2112"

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
      \x3bv02958 v03422;v03000 v03480;v06182 v08880 v12353 v12717;v01484 v02309;v07103 v09813 \
      v11953 v13068;v01621 v02362;v07129 v09904 v11943 v13105;v01558 v02309;v07135 v09911 v119\
      53 v13068;v01637 v02373;v07142 v09925 v11959 v13121;v07149 v09939 v11948 v13115;v02575 v\
      03132;v05518 v08371 v09890 v11033;v02630 v03221;v05644 v08465 v10030 v11065;v02669 v0318\
      2;v05560 v08385 v09932 v11040;v05623 v08431 v09967 v11058;v02706 v03237;v05658 v08472 v1\
      0037 v11071;v07631 v10425 v13041 v13846;v07648 v10530 v13105 v13933;v07654 v10537 v1306\
      8 v13901;v07661 v10544 v13111 v13939;v07665 v10558 v13075 v13958"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v003\
      29/m10;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m17\
      3;v02436/m138 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v0\
      3000/m178;v02565/m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696\
      /m145 v03234/m181;v02819/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m18\
      6;v02958/m149 v03422/m188;v03000/m149 v03480/m186;v06182/m1678 v08880/m1685 v12353/m169\
      6 v12717/m1706;v01484/m128 v02309/m161;v07103/m2064 v09813/m2077 v11953/m2086 v13068/m21\
      03;v01621/m128 v02362/m161;v07129/m2064 v09904/m2077 v11943/m2086 v13105/m2103;v01558/m1\
      29 v02309/m164;v07135/m2065 v09911/m2077 v11953/m2089 v13068/m2104;v01637/m129 v02373/m1\
      62;v07142/m2065 v09925/m2077 v11959/m2087 v13121/m2103;v07149/m2064 v09939/m2077 v11948/\
      m2086 v13115/m2103;v02575/m145 v03132/m181;v05518/m2069 v08371/m2079 v09890/m2094 v11033\
      /m2107;v02630/m145 v03221/m182;v05644/m2069 v08465/m2079 v10030/m2094 v11065/m2107;v0266\
      9/m145 v03182/m183;v05560/m2069 v08385/m2080 v09932/m2094 v11040/m2109;v05623/m2069 v084\
      31/m2079 v09967/m2094 v11058/m2107;v02706/m145 v03237/m182;v05658/m2069 v08472/m2079 v10\
      037/m2094 v11071/m2107;v07631/m2071 v10425/m2083 v13041/m2096 v13846/m2112;v07648/m2071 \
      v10530/m2083 v13105/m2096 v13933/m2112;v07654/m2072 v10537/m2083 v13068/m2097 v13901/m21\
      12;v07661/m2071 v10544/m2083 v13111/m2096 v13939/m2112;v07665/m2072 v10558/m2083 v13075/\
      m2099 v13958/m2112"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows008From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v0191\
      7 v02607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v0\
      3126;v02675 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409\
      \x3bv02979 v03422;v06195 v08859 v12383 v12664;v01463 v02293;v07109 v09806 v11988 v13034;\
      v01558 v02309;v07135 v09862 v11953 v13041;v01542 v02293;v07162 v09869 v11988 v13034;v016\
      00 v02346;v07175 v09883 v12001 v13051;v07182 v09897 v11970 v13047;v02596 v03113;v05525 v\
      08364 v09876 v11015;v02651 v03129;v05651 v08445 v09995 v11033;v02690 v03166;v05567 v0837\
      8 v09918 v11021;v05630 v08424 v09953 v11026;v02761 v03179;v05672 v08458 v10002 v11040;v0\
      7637 v10418 v13034 v13833;v07654 v10481 v13068 v13846;v07685 v10488 v13062 v13839;v0766\
      5 v10495 v13075 v13860;v07696 v10509 v13094 v13888"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v02586/m1\
    73;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m178;v02436/m\
    140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v03110/m181;v02641\
    /m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v02840/m149 v03356/m186;v029\
    45/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m187;v02979/m150 v03422/m187;v0\
    6195/m1678 v08859/m1685 v12383/m1698 v12664/m1706;v01463/m128 v02293/m161;v07109/m2064 v09806/\
    m2077 v11988/m2086 v13034/m2103;v01558/m128 v02309/m163;v07135/m2064 v09862/m2077 v11953/m208\
    8 v13041/m2103;v01542/m128 v02293/m165;v07162/m2064 v09869/m2077 v11988/m2090 v13034/m2104;v01\
    600/m128 v02346/m163;v07175/m2064 v09883/m2077 v12001/m2088 v13051/m2103;v07182/m2064 v09897/m\
    2077 v11970/m2088 v13047/m2103;v02596/m145 v03113/m182;v05525/m2069 v08364/m2079 v09876/m2094 \
    v11015/m2107;v02651/m145 v03129/m182;v05651/m2069 v08445/m2079 v09995/m2094 v11033/m2108;v0269\
    0/m146 v03166/m182;v05567/m2069 v08378/m2080 v09918/m2094 v11021/m2109;v05630/m2069 v08424/m20\
    79 v09953/m2094 v11026/m2108;v02761/m145 v03179/m182;v05672/m2069 v08458/m2079 v10002/m2094 v1\
    1040/m2108;v07637/m2071 v10418/m2083 v13034/m2096 v13833/m2112;v07654/m2071 v10481/m2083 v1306\
    8/m2096 v13846/m2113;v07685/m2071 v10488/m2083 v13062/m2096 v13839/m2113;v07665/m2073 v10495/m\
    2083 v13075/m2096 v13860/m2113;v07696/m2071 v10509/m2083 v13094/m2096 v13888/m2113"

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
      2;v06131 v08754 v12412 v12639;v01500 v02325;v07116 v09827 v11994 v13089;v01637 v02373;v0\
      7142 v09918 v11959 v13075;v01600 v02346;v07175 v09953 v12001 v13094;v01679 v02405;v0719\
      6 v09988 v12013 v13098;v07202 v10002 v11976 v13082;v02601 v03203;v05504 v08350 v09806 v1\
      0976;v02685 v03249;v05595 v08411 v09841 v10989;v02656 v03203;v05546 v08350 v09813 v10976\
      \x3bv05588 v08398 v09820 v10983;v02766 v03249;v05609 v08411 v09848 v10989;v07637 v10446 \
      v13034 v13874;v07665 v10551 v13075 v13952;v07696 v10593 v13094 v13920;v07654 v10628 v130\
      68 v13985;v07685 v10663 v13062 v14031"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v06131/m1678 v08754/m168\
    5 v12412/m1696 v12639/m1707;v01500/m128 v02325/m161;v07116/m2064 v09827/m2077 v11994/m2086 v13\
    089/m2103;v01637/m128 v02373/m161;v07142/m2064 v09918/m2077 v11959/m2086 v13075/m2105;v01600/m\
    129 v02346/m164;v07175/m2065 v09953/m2077 v12001/m2089 v13094/m2104;v01679/m128 v02405/m161;v0\
    7196/m2064 v09988/m2077 v12013/m2086 v13098/m2105;v07202/m2064 v10002/m2077 v11976/m2086 v1308\
    2/m2105;v02601/m146 v03203/m181;v05504/m2069 v08350/m2079 v09806/m2094 v10976/m2107;v02685/m14\
    5 v03249/m182;v05595/m2069 v08411/m2079 v09841/m2094 v10989/m2107;v02656/m146 v03203/m183;v055\
    46/m2069 v08350/m2080 v09813/m2094 v10976/m2109;v05588/m2069 v08398/m2079 v09820/m2094 v10983/\
    m2107;v02766/m146 v03249/m2062;v05609/m2069 v08411/m2080 v09848/m2094 v10989/m2109;v07637/m207\
    3 v10446/m2083 v13034/m2098 v13874/m2112;v07665/m2071 v10551/m2083 v13075/m2098 v13952/m2112;v\
    07696/m2072 v10593/m2083 v13094/m2097 v13920/m2112;v07654/m2073 v10628/m2083 v13068/m2098 v139\
    85/m2112;v07685/m2073 v10663/m2083 v13062/m2098 v14031/m2112"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows016From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v01888;v00271;v01969;v00330;v01879;v00306;v019\
    86;v00365;v02006;v01932;v00475;v01282;v00493;v01340;v00506;v01300;v01319;v00517;v01361;v02555;\
    v02568;v02589;v02571;v02592"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v01888/m248;v00271/m10;v01969/m249;v00330/m10;v01879/m249;v00306/m10;v\
    01986/m249;v00365/m10;v02006/m249;v01932/m249;v00475/m16;v01282/m349;v00493/m16;v01340/m349;v0\
    0506/m19;v01300/m349;v01319/m349;v00517/m16;v01361/m349;v02555/m353;v02568/m353;v02589/m353;v0\
    2571/m354;v02592/m354"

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
      \x3bv02239 v03055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v05122 v08550 \
      v09553 v12812;v01969 v02720;v04538 v12286 v06396 v12566;v01879 v02644;v04503 v12292 v062\
      49 v12549;v01986 v02589;v04544 v12298 v06354 v12528;v02006 v02741;v04549 v12303 v06375 v\
      12573;v04525 v12309 v06326 v12582;v01419 v02775;v04209 v06256 v07594 v10307;v01340 v0270\
      2;v04229 v06284 v07607 v10347;v01437 v02699;v04216 v06214 v07601 v10281;v04222 v06263 v0\
      7570 v10314;v01361 v02610;v04234 v06270 v07612 v10340;v06333 v12516 v10373 v14649;v0622\
      8 v12521 v10293 v14659;v06354 v12528 v10387 v14654;v06347 v12521 v10380 v14659;v06340 v1\
      2528 v10359 v14654"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v05122/m1711 v08550/m1718 v09553/m1729 v12812/m1735;v01969\
    /m249 v02720/m278;v04538/m2114 v12286/m2127 v06396/m2147 v12566/m2158;v01879/m249 v02644/m278;\
    v04503/m2114 v12292/m2127 v06249/m2147 v12549/m2158;v01986/m249 v02589/m278;v04544/m2114 v1229\
    8/m2127 v06354/m2147 v12528/m2158;v02006/m249 v02741/m278;v04549/m2114 v12303/m2127 v06375/m21\
    47 v12573/m2158;v04525/m2115 v12309/m2128 v06326/m2147 v12582/m2160;v01419/m259 v02775/m290;v0\
    4209/m2119 v06256/m2136 v07594/m2149 v10307/m2163;v01340/m259 v02702/m291;v04229/m2120 v06284/\
    m2136 v07607/m2150 v10347/m2163;v01437/m259 v02699/m290;v04216/m2119 v06214/m2136 v07601/m214\
    9 v10281/m2163;v04222/m2119 v06263/m2136 v07570/m2149 v10314/m2164;v01361/m260 v02610/m290;v04\
    234/m2122 v06270/m2136 v07612/m2151 v10340/m2163;v06333/m2124 v12516/m2142 v10373/m2154 v14649\
    /m2170;v06228/m2124 v12521/m2141 v10293/m2154 v14659/m2167;v06354/m2124 v12528/m2141 v10387/m2\
    154 v14654/m2167;v06347/m2124 v12521/m2142 v10380/m2154 v14659/m2170;v06340/m2124 v12528/m214\
    2 v10359/m2154 v14654/m2170"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows016From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v01997;v00330;v01879;v00400;v01843;v00330;v0187\
      9;v00424;v01896;v01859;v00493;v01340;v00475;v01419;v00517;v01361;v01398;v00506;v01437;v0\
      2568;v02623;v02644;v02665;v02678"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373/m14;\
    v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v00659/m25;v0063\
    8/m24;v01997/m247;v00330/m10;v01879/m249;v00400/m10;v01843/m249;v00330/m11;v01879/m814;v00424/\
    m10;v01896/m249;v01859/m249;v00493/m16;v01340/m349;v00475/m17;v01419/m349;v00517/m236;v01361/m\
    350;v01398/m349;v00506/m20;v01437/m349;v02568/m353;v02623/m353;v02644/m353;v02665/m353;v02678/\
    m353"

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
    02086 v02861;v02128 v02958;v02049 v02861;v05073 v08602 v09520 v12789;v01879 v02644;v04503 v122\
    92 v06249 v12549;v01843 v02623;v04492 v12319 v06207 v12545;v01879 v02568;v04503 v12292 v06228 \
    v12521;v01896 v02678;v04509 v12322 v06235 v12559;v04497 v12292 v06221 v12549;v01340 v02702;v04\
    229 v06284 v07607 v10347;v01282 v02626;v04209 v06382 v07594 v10399;v01361 v02665;v04234 v0624\
    2 v07612 v10300;v04238 v06319 v07581 v10333;v01300 v02571;v04216 v06347 v07601 v10380;v06228 v\
    12521 v10293 v14659;v06207 v12545 v10276 v14678;v06249 v12549 v10293 v14659;v06242 v12556 v103\
    00 v14681;v06235 v12559 v10288 v14670"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v05073/m1711 v08602/m1718 v09520/m1730 v12789/m1735;v01879/m24\
      9 v02644/m278;v04503/m2114 v12292/m2127 v06249/m2147 v12549/m2158;v01843/m249 v02623/m27\
      8;v04492/m2114 v12319/m2127 v06207/m2147 v12545/m2160;v01879/m814 v02568/m278;v04503/m21\
      16 v12292/m2129 v06228/m2147 v12521/m2158;v01896/m249 v02678/m278;v04509/m2114 v12322/m2\
      127 v06235/m2147 v12559/m2158;v04497/m2115 v12292/m2131 v06221/m2147 v12549/m2160;v01340\
      /m259 v02702/m291;v04229/m2120 v06284/m2136 v07607/m2150 v10347/m2163;v01282/m259 v02626\
      /m291;v04209/m2120 v06382/m2136 v07594/m2150 v10399/m2164;v01361/m259 v02665/m290;v04234\
      /m2120 v06242/m2136 v07612/m2150 v10300/m2164;v04238/m2120 v06319/m2136 v07581/m2149 v10\
      333/m2164;v01300/m259 v02571/m291;v04216/m2120 v06347/m2136 v07601/m2150 v10380/m2164;v0\
      6228/m2124 v12521/m2141 v10293/m2154 v14659/m2167;v06207/m2124 v12545/m2144 v10276/m215\
      4 v14678/m2167;v06249/m2124 v12549/m2141 v10293/m2155 v14659/m2168;v06242/m2124 v12556/m\
      2144 v10300/m2154 v14681/m2171;v06235/m2124 v12559/m2141 v10288/m2154 v14670/m2171"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows016From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218;v013\
    88 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;v02165 v02903;\
    v02181 v02979;v02065 v02882;v05115 v08609 v09541 v12789;v01932 v02754;v04525 v12309 v06291 v12\
    538;v01859 v02699;v04497 v12292 v06214 v12521;v01932 v02610;v04525 v12309 v06270 v12535;v0194\
    9 v02757;v04532 v12313 v06277 v12538;v04520 v12298 v06263 v12528;v01398 v02757;v04238 v06277 v\
    07581 v10319;v01319 v02647;v04222 v06368 v07570 v10366;v01398 v02678;v04238 v06235 v07581 v102\
    88;v04251 v06312 v07577 v10319;v01319 v02592;v04222 v06340 v07570 v10359;v06305 v12538 v10326 \
    v14666;v06221 v12549 v10281 v14659;v06326 v12582 v10340 v14675;v06319 v12559 v10333 v14670;v06\
    312 v12578 v10319 v14666"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m2\
      83;v01217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v\
      02641/m291;v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v0206\
      5/m263 v03034/m296;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m2\
      96;v05115/m1711 v08609/m1718 v09541/m1730 v12789/m1737;v01932/m249 v02754/m278;v04525/m2\
      114 v12309/m2127 v06291/m2147 v12538/m2159;v01859/m249 v02699/m278;v04497/m2114 v12292/m\
      2130 v06214/m2147 v12521/m2160;v01932/m814 v02610/m278;v04525/m2116 v12309/m2129 v06270/\
      m2147 v12535/m2159;v01949/m249 v02757/m824;v04532/m2114 v12313/m2130 v06277/m2147 v12538\
      /m2160;v04520/m2114 v12298/m2130 v06263/m2147 v12528/m2160;v01398/m259 v02757/m291;v0423\
      8/m2119 v06277/m2136 v07581/m2150 v10319/m2163;v01319/m259 v02647/m291;v04222/m2120 v063\
      68/m2136 v07570/m2150 v10366/m2164;v01398/m260 v02678/m290;v04238/m2121 v06235/m2136 v07\
      581/m2151 v10288/m2164;v04251/m2120 v06312/m2136 v07577/m2150 v10319/m2164;v01319/m260 v\
      02592/m291;v04222/m2122 v06340/m2136 v07570/m2151 v10359/m2164;v06305/m2124 v12538/m214\
      2 v10326/m2154 v14666/m2169;v06221/m2124 v12549/m2144 v10281/m2154 v14659/m2172;v06326/m\
      2124 v12582/m2144 v10340/m2154 v14675/m2169;v06319/m2124 v12559/m2143 v10333/m2154 v1467\
      0/m2169;v06312/m2124 v12578/m2144 v10319/m2154 v14666/m2171"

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
      3000 v03480;v02958 v03422;v07142 v11959 v09925 v13121;v02423 v02925;v06162 v12335 v0886\
      6 v12710;v02440 v02946;v06087 v12341 v08691 v12678;v02452 v02843;v06169 v12348 v08817 v1\
      2607;v02464 v03001;v06182 v12353 v08880 v12717;v06143 v12365 v08782 v12728;v02623 v03219\
      \x3bv06207 v09088 v10276 v11196;v02568 v03127;v06228 v09111 v10293 v11216;v02699 v03235;\
      v06214 v09094 v10281 v11203;v06221 v09099 v10281 v11209;v02665 v03177;v06242 v09118 v103\
      00 v11223;v09612 v12830 v13458 v14720;v09619 v12836 v13479 v14734;v09631 v12843 v13505 v\
      14727;v09638 v12849 v13472 v14759;v09645 v12855 v13465 v14773"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v07142/m1713 v11959/\
      m1721 v09925/m1731 v13121/m1738;v02423/m251 v02925/m279;v06162/m2117 v12335/m2132 v08866\
      /m2148 v12710/m2161;v02440/m250 v02946/m279;v06087/m2117 v12341/m2132 v08691/m2148 v1267\
      8/m2161;v02452/m251 v02843/m280;v06169/m2117 v12348/m2132 v08817/m2148 v12607/m2161;v024\
      64/m251 v03001/m279;v06182/m2117 v12353/m2132 v08880/m2148 v12717/m2161;v06143/m2117 v12\
      365/m2132 v08782/m2148 v12728/m2161;v02623/m261 v03219/m292;v06207/m2123 v09088/m2137 v1\
      0276/m2152 v11196/m2165;v02568/m261 v03127/m292;v06228/m2123 v09111/m2137 v10293/m2152 v\
      11216/m2165;v02699/m261 v03235/m292;v06214/m2123 v09094/m2137 v10281/m2153 v11203/m2165;\
      v06221/m2123 v09099/m2137 v10281/m2152 v11209/m2165;v02665/m261 v03177/m294;v06242/m212\
      3 v09118/m2137 v10300/m2152 v11223/m2165;v09612/m2125 v12830/m2145 v13458/m2156 v14720/m\
      2173;v09619/m2126 v12836/m2145 v13479/m2157 v14734/m2173;v09631/m2125 v12843/m2145 v1350\
      5/m2156 v14727/m2173;v09638/m2125 v12849/m2145 v13472/m2156 v14759/m2173;v09645/m2125 v1\
      2855/m2145 v13465/m2156 v14773/m2173"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows016From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v07116 v11994 v09834 v13098;v02440 v02946;v06087 v12341 v08691 v12678;v02427 v02927;v06069 v\
    12372 v08656 v12671;v02440 v02822;v06087 v12341 v08677 v12600;v02484 v02982;v06100 v12383 v087\
    05 v12689;v06081 v12395 v08670 v12703;v02568 v03127;v06228 v09111 v10293 v11216;v02555 v03090;\
    v06333 v09154 v10373 v11243;v02610 v03177;v06270 v09118 v10340 v11223;v06305 v09135 v10326 v11\
    236;v02571 v03148;v06347 v09161 v10380 v11250;v09619 v12836 v13479 v14734;v09612 v12874 v1345\
    8 v14826;v09624 v12887 v13498 v14787;v09652 v12894 v13491 v14837;v09659 v12901 v13484 v14851"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v07116/m1713 v11994/m1721 v09834/m1731 v13098/m1738;v02440/m250 v0\
    2946/m279;v06087/m2117 v12341/m2132 v08691/m2148 v12678/m2161;v02427/m252 v02927/m280;v06069/m\
    2117 v12372/m2132 v08656/m2148 v12671/m2161;v02440/m818 v02822/m280;v06087/m2118 v12341/m2134 \
    v08677/m2148 v12600/m2161;v02484/m252 v02982/m280;v06100/m2117 v12383/m2132 v08705/m2148 v1268\
    9/m2161;v06081/m2117 v12395/m2132 v08670/m2148 v12703/m2161;v02568/m261 v03127/m292;v06228/m21\
    23 v09111/m2137 v10293/m2152 v11216/m2165;v02555/m261 v03090/m292;v06333/m2123 v09154/m2137 v1\
    0373/m2152 v11243/m2165;v02610/m261 v03177/m292;v06270/m2123 v09118/m2139 v10340/m2153 v11223/\
    m2166;v06305/m2123 v09135/m2137 v10326/m2152 v11236/m2165;v02571/m262 v03148/m292;v06347/m212\
    3 v09161/m2137 v10380/m2152 v11250/m2165;v09619/m2126 v12836/m2145 v13479/m2157 v14734/m2173;v\
    09612/m2126 v12874/m2145 v13458/m2157 v14826/m2173;v09624/m2126 v12887/m2145 v13498/m2157 v147\
    87/m2173;v09652/m2126 v12894/m2145 v13491/m2157 v14837/m2173;v09659/m2126 v12901/m2145 v13484/\
    m2157 v14851/m2173"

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
    02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;v07175 v120\
    01 v09883 v13051;v02437 v02820;v06175 v12341 v08845 v12657;v02450 v02841;v06094 v12378 v08684 \
    v12650;v02437 v02807;v06175 v12341 v08810 v12593;v02478 v02904;v06195 v12383 v08859 v12664;v06\
    150 v12401 v08775 v12664;v02644 v03127;v06249 v09111 v10293 v11135;v02589 v03111;v06354 v0916\
    7 v10387 v11156;v02754 v03177;v06291 v09118 v10326 v11142;v06326 v09135 v10340 v11149;v02681 v\
    03164;v06389 v09173 v10392 v11163;v09624 v12836 v13498 v14688;v09631 v12881 v13505 v14702;v096\
    73 v12887 v13606 v14695;v09678 v12894 v13578 v14709;v09685 v12901 v13545 v14713"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v07175/m1712 v12001/m1722 v09883/m1731 v13051/m1740;v02437/m815 v0\
      2820/m279;v06175/m2117 v12341/m2133 v08845/m2148 v12657/m2161;v02450/m815 v02841/m279;v0\
      6094/m2117 v12378/m2132 v08684/m2148 v12650/m2161;v02437/m817 v02807/m279;v06175/m2118 v\
      12341/m2135 v08810/m2148 v12593/m2161;v02478/m815 v02904/m279;v06195/m2117 v12383/m2133 \
      v08859/m2148 v12664/m2161;v06150/m2117 v12401/m2133 v08775/m2148 v12664/m2162;v02644/m26\
      1 v03127/m293;v06249/m2123 v09111/m2138 v10293/m2153 v11135/m2165;v02589/m261 v03111/m29\
      2;v06354/m2123 v09167/m2137 v10387/m2152 v11156/m2165;v02754/m261 v03177/m293;v06291/m21\
      23 v09118/m2140 v10326/m2153 v11142/m2165;v06326/m2123 v09135/m2138 v10340/m2152 v11149/\
      m2165;v02681/m262 v03164/m293;v06389/m2123 v09173/m2139 v10392/m2153 v11163/m2165;v09624\
      /m2125 v12836/m2146 v13498/m2156 v14688/m2173;v09631/m2126 v12881/m2145 v13505/m2157 v14\
      702/m2173;v09673/m2126 v12887/m2146 v13606/m2157 v14695/m2173;v09678/m2125 v12894/m2146 \
      v13578/m2156 v14709/m2173;v09685/m2125 v12901/m2146 v13545/m2156 v14713/m2174"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock020.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows024From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v03197;\
    v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v07196 v12013 v09988 v13\
    098;v02480 v02980;v06118 v12359 v08740 v12632;v02468 v03003;v06075 v12389 v08663 v12614;v0248\
    0 v02906;v06118 v12359 v08726 v12628;v02506 v03077;v06131 v12412 v08754 v12639;v06112 v12428 v\
    08719 v12621;v02678 v03247;v06235 v09105 v10288 v11095;v02592 v03198;v06340 v09147 v10359 v111\
    08;v02757 v03247;v06277 v09105 v10319 v11095;v06312 v09130 v10319 v11102;v02647 v03198;v06368 \
    v09147 v10366 v11108;v09659 v12868 v13484 v14752;v09645 v12922 v13465 v14794;v09685 v12954 v13\
    545 v14801;v09725 v12979 v13538 v14805;v09739 v12998 v13533 v14812"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v07196/m1712 v1201\
    3/m1720 v09988/m1731 v13098/m1740;v02480/m251 v02980/m279;v06118/m2117 v12359/m2132 v08740/m21\
    48 v12632/m2162;v02468/m252 v03003/m280;v06075/m2117 v12389/m2132 v08663/m2148 v12614/m2162;v0\
    2480/m819 v02906/m280;v06118/m2118 v12359/m2134 v08726/m2148 v12628/m2162;v02506/m815 v03077/m\
    279;v06131/m2117 v12412/m2132 v08754/m2148 v12639/m2162;v06112/m2117 v12428/m2132 v08719/m214\
    8 v12621/m2162;v02678/m261 v03247/m292;v06235/m2123 v09105/m2137 v10288/m2152 v11095/m2165;v02\
    592/m262 v03198/m292;v06340/m2123 v09147/m2137 v10359/m2152 v11108/m2165;v02757/m262 v03247/m2\
    94;v06277/m2123 v09105/m2139 v10319/m2153 v11095/m2166;v06312/m2123 v09130/m2137 v10319/m2152 \
    v11102/m2165;v02647/m262 v03198/m294;v06368/m2123 v09147/m2139 v10366/m2152 v11108/m2166;v0965\
    9/m2125 v12868/m2145 v13484/m2156 v14752/m2173;v09645/m2126 v12922/m2145 v13465/m2157 v14794/m\
    2174;v09685/m2126 v12954/m2145 v13545/m2157 v14801/m2173;v09725/m2125 v12979/m2145 v13538/m215\
    7 v14805/m2174;v09739/m2126 v12998/m2145 v13533/m2157 v14812/m2174"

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
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v06235 v09105 v12559 v1297\
      9;v02555 v03090;v06333 v12516 v09154 v13004;v02568 v03127;v06228 v12521 v09111 v12972;v0\
      2589 v03111;v06354 v12528 v09167 v13011;v02592 v03198;v06340 v12528 v09147 v13017;v0630\
      5 v12538 v09135 v12991;v01705 v03229;v04318 v06710 v07781 v10530;v01733 v03241;v04336 v0\
      6729 v07801 v10572;v01721 v03141;v04324 v06668 v07788 v10481;v04330 v06716 v07755 v10537\
      \x3bv01745 v03186;v04342 v06722 v07808 v10565;v07711 v12830 v11115 v14720;v07730 v12849 \
      v11135 v14759;v07743 v12855 v11156 v14773;v07723 v12836 v11128 v14734;v07717 v12843 v110\
      82 v14727"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v06235/m1752 v09105/m1758 v12559/m1768 v1\
    2979/m1778;v02555/m353 v03090/m395;v06333/m2177 v12516/m2190 v09154/m2203 v13004/m2215;v02568/\
    m353 v03127/m395;v06228/m2177 v12521/m2189 v09111/m2203 v12972/m2215;v02589/m353 v03111/m395;v\
    06354/m2177 v12528/m2189 v09167/m2203 v13011/m2215;v02592/m354 v03198/m395;v06340/m2177 v12528\
    /m2190 v09147/m2203 v13017/m2215;v06305/m2177 v12538/m2190 v09135/m2203 v12991/m2215;v01705/m3\
    57 v03229/m398;v04318/m2179 v06710/m2195 v07781/m2209 v10530/m2219;v01733/m359 v03241/m400;v04\
    336/m2179 v06729/m2195 v07801/m2209 v10572/m2219;v01721/m358 v03141/m399;v04324/m2180 v06668/m\
    2196 v07788/m2209 v10481/m2219;v04330/m2179 v06716/m2195 v07755/m2209 v10537/m2219;v01745/m174\
    1 v03186/m401;v04342/m2180 v06722/m2196 v07808/m2209 v10565/m2219;v07711/m2186 v12830/m2199 v1\
    1115/m2212 v14720/m2223;v07730/m2186 v12849/m2199 v11135/m2212 v14759/m2223;v07743/m2186 v1285\
    5/m2199 v11156/m2212 v14773/m2223;v07723/m2187 v12836/m2200 v11128/m2212 v14734/m2223;v07717/m\
    2186 v12843/m2199 v11082/m2212 v14727/m2223"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows024From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v06340 v09147 v12528 v13017;v02568 v03127;v06228 v\
    12521 v09111 v12972;v02623 v03219;v06207 v12545 v09088 v12960;v02644 v03127;v06249 v12549 v091\
    11 v12972;v02678 v03247;v06235 v12559 v09105 v12979;v06221 v12549 v09099 v12966;v01733 v03241;\
    v04336 v06729 v07801 v10572;v01701 v03225;v04360 v06793 v07841 v10719;v01745 v03191;v04342 v06\
    696 v07808 v10523;v04354 v06754 v07768 v10614;v01717 v03136;v04366 v06779 v07848 v10712;v0773\
    0 v12849 v11135 v14759;v07822 v12960 v11196 v14858;v07835 v12966 v11216 v14862;v07794 v12894 v\
    11176 v14837;v07762 v12935 v11095 v14805"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v06340/m1752 v09147/m1758 v12528/m1769 v13017/m1778;v02568/m353 \
    v03127/m395;v06228/m2177 v12521/m2189 v09111/m2203 v12972/m2215;v02623/m353 v03219/m395;v06207\
    /m2177 v12545/m2192 v09088/m2203 v12960/m2215;v02644/m353 v03127/m866;v06249/m2177 v12549/m218\
    9 v09111/m2204 v12972/m2216;v02678/m353 v03247/m395;v06235/m2177 v12559/m2189 v09105/m2203 v12\
    979/m2215;v06221/m2177 v12549/m2192 v09099/m2203 v12966/m2215;v01733/m359 v03241/m400;v04336/m\
    2179 v06729/m2195 v07801/m2209 v10572/m2219;v01701/m359 v03225/m400;v04360/m2179 v06793/m2195 \
    v07841/m2209 v10719/m2219;v01745/m360 v03191/m399;v04342/m2182 v06696/m2196 v07808/m2210 v1052\
    3/m2219;v04354/m2179 v06754/m2195 v07768/m2209 v10614/m2219;v01717/m360 v03136/m401;v04366/m21\
    80 v06779/m2196 v07848/m2209 v10712/m2219;v07730/m2186 v12849/m2199 v11135/m2212 v14759/m2223;\
    v07822/m2186 v12960/m2199 v11196/m2212 v14858/m2223;v07835/m2186 v12966/m2199 v11216/m2212 v14\
    862/m2222;v07794/m2187 v12894/m2200 v11176/m2212 v14837/m2223;v07762/m2186 v12935/m2199 v11095\
    /m2212 v14805/m2223"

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
    82;v03126 v03561;v03176 v03582;v06277 v09105 v12538 v12868;v02571 v03148;v06347 v12521 v09161 \
    v12908;v02665 v03177;v06242 v12556 v09118 v12894;v02681 v03164;v06389 v12559 v09173 v12915;v02\
    647 v03198;v06368 v12549 v09147 v12922;v06319 v12559 v09135 v12901;v01721 v03141;v04324 v0666\
    8 v07723 v10425;v01745 v03191;v04342 v06696 v07736 v10467;v01721 v03121;v04324 v06662 v07723 v\
    10418;v04330 v06675 v07717 v10432;v01745 v03170;v04342 v06689 v07736 v10460;v07723 v12836 v111\
    22 v14688;v07794 v12894 v11142 v14709;v07815 v12901 v11163 v14713;v07788 v12881 v11128 v14702;\
    v07755 v12887 v11082 v14695"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v03616/\
    m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176/m368 v0358\
    2/m407;v06277/m1752 v09105/m1760 v12538/m1771 v12868/m1778;v02571/m354 v03148/m395;v06347/m217\
    7 v12521/m2190 v09161/m2203 v12908/m2215;v02665/m353 v03177/m396;v06242/m2177 v12556/m2192 v09\
    118/m2203 v12894/m2215;v02681/m354 v03164/m866;v06389/m2177 v12559/m2190 v09173/m2205 v12915/m\
    2215;v02647/m354 v03198/m396;v06368/m2177 v12549/m2190 v09147/m2205 v12922/m2215;v06319/m2177 \
    v12559/m2191 v09135/m2205 v12901/m2215;v01721/m357 v03141/m398;v04324/m2179 v06668/m2195 v0772\
    3/m2209 v10425/m2219;v01745/m359 v03191/m398;v04342/m2181 v06696/m2195 v07736/m2209 v10467/m22\
    19;v01721/m363 v03121/m398;v04324/m2184 v06662/m2195 v07723/m2210 v10418/m2219;v04330/m2181 v0\
    6675/m2195 v07717/m2209 v10432/m2219;v01745/m364 v03170/m401;v04342/m2183 v06689/m2195 v07736/\
    m2210 v10460/m2219;v07723/m2186 v12836/m2199 v11122/m2212 v14688/m2223;v07794/m2186 v12894/m21\
    99 v11142/m2213 v14709/m2223;v07815/m2186 v12901/m2199 v11163/m2213 v14713/m2222;v07788/m2186 \
    v12881/m2199 v11128/m2213 v14702/m2223;v07755/m2186 v12887/m2199 v11082/m2213 v14695/m2223"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows024From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v03176 v03\
    582;v03126 v03561;v06368 v09147 v12549 v12922;v02610 v03177;v06270 v12535 v09118 v12861;v0269\
    9 v03235;v06214 v12521 v09094 v12849;v02754 v03177;v06291 v12538 v09118 v12861;v02757 v03247;v\
    06277 v12538 v09105 v12868;v06263 v12528 v09099 v12855;v01745 v03186;v04342 v06722 v07794 v105\
    44;v01717 v03136;v04366 v06779 v07828 v10649;v01745 v03170;v04342 v06689 v07794 v10495;v04354 \
    v06747 v07762 v10586;v01717 v03117;v04366 v06773 v07828 v10642;v07736 v12861 v11142 v14741;v07\
    828 v12972 v11203 v14759;v07854 v12991 v11223 v14766;v07808 v12915 v11176 v14745;v07768 v1294\
    7 v11095 v14752"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v06368/m1752 v09\
    147/m1760 v12549/m1769 v12922/m1778;v02610/m353 v03177/m395;v06270/m2177 v12535/m2192 v09118/m\
    2205 v12861/m2215;v02699/m353 v03235/m395;v06214/m2177 v12521/m2192 v09094/m2203 v12849/m2215;\
    v02754/m353 v03177/m866;v06291/m2177 v12538/m2191 v09118/m2206 v12861/m2216;v02757/m354 v03247\
    /m396;v06277/m2177 v12538/m2192 v09105/m2205 v12868/m2215;v06263/m2177 v12528/m2192 v09099/m22\
    05 v12855/m2215;v01745/m1299 v03186/m400;v04342/m2179 v06722/m2195 v07794/m2209 v10544/m2219;v\
    01717/m359 v03136/m400;v04366/m2179 v06779/m2195 v07828/m2209 v10649/m2219;v01745/m2175 v03170\
    /m400;v04342/m2184 v06689/m2196 v07794/m2210 v10495/m2219;v04354/m2181 v06747/m2195 v07762/m22\
    09 v10586/m2219;v01717/m364 v03117/m400;v04366/m2184 v06773/m2195 v07828/m2210 v10642/m2219;v0\
    7736/m2186 v12861/m2199 v11142/m2212 v14741/m2223;v07828/m2186 v12972/m2199 v11203/m2212 v1475\
    9/m2222;v07854/m2186 v12991/m2199 v11223/m2213 v14766/m2222;v07808/m2187 v12915/m2200 v11176/m\
    2213 v14745/m2222;v07768/m2186 v12947/m2199 v11095/m2213 v14752/m2222"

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
    3746;v08705 v12056 v12689 v13338;v02788 v03336;v08803 v12586 v12101 v13363;v02822 v03373;v0867\
    7 v12600 v12042 v13331;v02843 v03357;v08817 v12607 v12108 v13370;v02885 v03444;v08831 v12621 v\
    12125 v13376;v08768 v12639 v12072 v13350;v03104 v03606;v06655 v09217 v10474 v11421;v03157 v036\
    17;v06682 v09258 v10516 v11441;v03141 v03623;v06668 v09224 v10481 v11428;v06675 v09230 v10488 \
    v11434;v03191 v03633;v06696 v09265 v10523 v11448;v10411 v13623 v13826 v15045;v10439 v13635 v13\
    853 v15050;v10453 v13642 v13881 v15057;v10425 v13635 v13846 v15050;v10432 v13642 v13839 v15057"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 \
      v03665/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v08705/m1753 v12056/m1762 v1\
      2689/m1772 v13338/m1780;v02788/m355 v03336/m397;v08803/m2178 v12586/m2193 v12101/m2207 v\
      13363/m2217;v02822/m355 v03373/m397;v08677/m2178 v12600/m2193 v12042/m2207 v13331/m2217;\
      v02843/m355 v03357/m397;v08817/m2178 v12607/m2193 v12108/m2207 v13370/m2217;v02885/m355 \
      v03444/m397;v08831/m2178 v12621/m2193 v12125/m2207 v13376/m2217;v08768/m2178 v12639/m219\
      3 v12072/m2207 v13350/m2217;v03104/m1300 v03606/m1308;v06655/m2185 v09217/m2197 v10474/m\
      2211 v11421/m2220;v03157/m1301 v03617/m1309;v06682/m2185 v09258/m2197 v10516/m2211 v1144\
      1/m2220;v03141/m1300 v03623/m1310;v06668/m2185 v09224/m2197 v10481/m2211 v11428/m2220;v0\
      6675/m2185 v09230/m2197 v10488/m2211 v11434/m2220;v03191/m1300 v03633/m2176;v06696/m218\
      5 v09265/m2197 v10523/m2211 v11448/m2220;v10411/m2188 v13623/m2202 v13826/m2214 v15045/m\
      2225;v10439/m2188 v13635/m2201 v13853/m2214 v15050/m2224;v10453/m2188 v13642/m2201 v1388\
      1/m2214 v15057/m2224;v10425/m2188 v13635/m2202 v13846/m2214 v15050/m2225;v10432/m2188 v1\
      3642/m2202 v13839/m2214 v15057/m2225"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows024From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v08831 v\
    12125 v12621 v13376;v02822 v03373;v08677 v12600 v12042 v13331;v02927 v03465;v08656 v12671 v120\
    19 v13319;v02946 v03373;v08691 v12678 v12042 v13331;v02982 v03493;v08705 v12689 v12056 v13338;\
    v08670 v12703 v12030 v13325;v03157 v03617;v06682 v09258 v10516 v11441;v03099 v03604;v06766 v09\
    345 v10705 v11468;v03186 v03633;v06722 v09265 v10565 v11448;v06747 v09291 v10607 v11461;v0313\
    6 v03620;v06779 v09352 v10712 v11475;v10439 v13635 v13853 v15050;v10621 v13722 v13965 v15069;v\
    10635 v13729 v13992 v15076;v10544 v13736 v13939 v15083;v10586 v13741 v13907 v15088"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m372 v037\
    46/m411;v03561/m372 v03730/m411;v08831/m1753 v12125/m1762 v12621/m1772 v13376/m1780;v02822/m35\
    5 v03373/m397;v08677/m2178 v12600/m2193 v12042/m2207 v13331/m2217;v02927/m355 v03465/m397;v086\
    56/m2178 v12671/m2193 v12019/m2207 v13319/m2217;v02946/m356 v03373/m868;v08691/m2178 v12678/m2\
    193 v12042/m2208 v13331/m2218;v02982/m355 v03493/m397;v08705/m2178 v12689/m2193 v12056/m2207 v\
    13338/m2217;v08670/m2178 v12703/m2193 v12030/m2207 v13325/m2217;v03157/m1301 v03617/m1309;v066\
    82/m2185 v09258/m2197 v10516/m2211 v11441/m2220;v03099/m1301 v03604/m1309;v06766/m2185 v09345/\
    m2197 v10705/m2211 v11468/m2220;v03186/m1301 v03633/m1309;v06722/m2185 v09265/m2198 v10565/m22\
    11 v11448/m2221;v06747/m2185 v09291/m2197 v10607/m2211 v11461/m2220;v03136/m1301 v03620/m1311;\
    v06779/m2185 v09352/m2197 v10712/m2211 v11475/m2220;v10439/m2188 v13635/m2201 v13853/m2214 v15\
    050/m2224;v10621/m2188 v13722/m2201 v13965/m2214 v15069/m2224;v10635/m2188 v13729/m2201 v13992\
    /m2214 v15076/m2224;v10544/m2188 v13736/m2202 v13939/m2214 v15083/m2225;v10586/m2188 v13741/m2\
    201 v13907/m2214 v15088/m2224"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v08859 v12096 v12664 \
    v13227;v02807 v03287;v08810 v12593 v12089 v13220;v02841 v03308;v08684 v12650 v12036 v13208;v02\
    820 v03287;v08845 v12657 v12089 v13220;v02904 v03324;v08859 v12664 v12096 v13227;v08775 v1266\
    4 v12067 v13214;v03212 v03564;v06703 v09244 v10502 v11360;v03207 v03562;v06786 v09331 v10670 v\
    11381;v03257 v03585;v06735 v09251 v10551 v11367;v06760 v09284 v10593 v11374;v03253 v03583;v067\
    99 v09338 v10677 v11388;v10446 v13628 v13874 v14913;v10628 v13668 v13985 v14920;v10663 v13675 \
    v14031 v14927;v10551 v13687 v13952 v14934;v10593 v13694 v13920 v14941"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m374 v03\
    686/m410;v08859/m1753 v12096/m1762 v12664/m1772 v13227/m1780;v02807/m356 v03287/m397;v08810/m2\
    178 v12593/m2193 v12089/m2207 v13220/m2217;v02841/m356 v03308/m397;v08684/m2178 v12650/m2193 v\
    12036/m2207 v13208/m2217;v02820/m356 v03287/m868;v08845/m2178 v12657/m2193 v12089/m2208 v13220\
    /m2218;v02904/m356 v03324/m397;v08859/m2178 v12664/m2193 v12096/m2207 v13227/m2217;v08775/m217\
    8 v12664/m2194 v12067/m2207 v13214/m2217;v03212/m1300 v03564/m1308;v06703/m2185 v09244/m2197 v\
    10502/m2211 v11360/m2220;v03207/m1301 v03562/m1309;v06786/m2185 v09331/m2197 v10670/m2211 v113\
    81/m2220;v03257/m1300 v03585/m1308;v06735/m2185 v09251/m2198 v10551/m2211 v11367/m2220;v06760/\
    m2185 v09284/m2197 v10593/m2211 v11374/m2220;v03253/m1301 v03583/m1309;v06799/m2185 v09338/m21\
    97 v10677/m2211 v11388/m2220;v10446/m2188 v13628/m2201 v13874/m2214 v14913/m2224;v10628/m2188 \
    v13668/m2201 v13985/m2214 v14920/m2224;v10663/m2188 v13675/m2201 v14031/m2214 v14927/m2224;v10\
    551/m2188 v13687/m2201 v13952/m2214 v14934/m2224;v10593/m2188 v13694/m2201 v13920/m2214 v14941\
    /m2224"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows032From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v08754 v12056 v12639 v13183;v\
      02864 v03394;v08824 v12614 v12114 v13267;v02961 v03423;v08698 v12685 v12049 v13253;v0295\
      9 v03410;v08873 v12696 v12120 v13274;v03037 v03444;v08894 v12703 v12125 v13281;v08789 v1\
      2689 v12072 v13260;v03121 v03571;v06662 v09184 v10418 v11281;v03170 v03592;v06689 v0921\
      0 v10460 v11294;v03141 v03571;v06668 v09184 v10425 v11281;v06675 v09191 v10432 v11288;v0\
      3191 v03592;v06696 v09210 v10467 v11294;v10418 v13628 v13833 v14913;v10495 v13687 v1386\
      0 v14934;v10509 v13694 v13888 v14941;v10481 v13668 v13846 v14920;v10488 v13675 v13839 v1\
      4927"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v08754/m1753 v\
    12056/m1789 v12639/m1773 v13183/m1780;v02864/m355 v03394/m397;v08824/m2178 v12614/m2193 v12114\
    /m2207 v13267/m2217;v02961/m355 v03423/m470;v08698/m2178 v12685/m2194 v12049/m2207 v13253/m221\
    7;v02959/m356 v03410/m868;v08873/m2178 v12696/m2194 v12120/m2208 v13274/m2217;v03037/m355 v034\
    44/m470;v08894/m2178 v12703/m2194 v12125/m2235 v13281/m2217;v08789/m2178 v12689/m2194 v12072/m\
    2235 v13260/m2217;v03121/m1300 v03571/m1310;v06662/m2185 v09184/m2197 v10418/m2211 v11281/m222\
    0;v03170/m1301 v03592/m1310;v06689/m2230 v09210/m2197 v10460/m2211 v11294/m2220;v03141/m1367 v\
    03571/m1742;v06668/m2230 v09184/m2198 v10425/m2211 v11281/m2221;v06675/m2230 v09191/m2197 v104\
    32/m2211 v11288/m2220;v03191/m1367 v03592/m1742;v06696/m2230 v09210/m2198 v10467/m2211 v11294/\
    m2221;v10418/m2188 v13628/m2202 v13833/m2214 v14913/m2225;v10495/m2188 v13687/m2202 v13860/m22\
    37 v14934/m2225;v10509/m2188 v13694/m2202 v13888/m2237 v14941/m2225;v10481/m2188 v13668/m2202 \
    v13846/m2237 v14920/m2225;v10488/m2188 v13675/m2202 v13839/m2237 v14927/m2225"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v08894 v12125 v12703 v13281;v02906 v03423;v0872\
    6 v12628 v12049 v13176;v03003 v03481;v08663 v12614 v12025 v13164;v02980 v03423;v08740 v12632 v\
    12049 v13176;v03077 v03493;v08754 v12639 v12056 v13183;v08719 v12621 v12030 v13170;v03170 v035\
    88;v06689 v09237 v10495 v11320;v03117 v03567;v06773 v09311 v10642 v11333;v03186 v03588;v06722 \
    v09237 v10544 v11320;v06747 v09278 v10586 v11327;v03136 v03567;v06779 v09311 v10649 v11333;v10\
    460 v13649 v13860 v14974;v10642 v13755 v13972 v14995;v10691 v13788 v13999 v15002;v10565 v1374\
    8 v13939 v14981;v10607 v13781 v13907 v14988"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v08894/m1753 v12125/m1789 v12703/m177\
    3 v13281/m1780;v02906/m355 v03423/m397;v08726/m2178 v12628/m2194 v12049/m2235 v13176/m2217;v03\
    003/m355 v03481/m397;v08663/m2178 v12614/m2194 v12025/m2207 v13164/m2217;v02980/m356 v03423/m8\
    68;v08740/m2178 v12632/m2194 v12049/m2236 v13176/m2218;v03077/m356 v03493/m470;v08754/m2178 v1\
    2639/m2194 v12056/m2235 v13183/m2217;v08719/m2178 v12621/m2194 v12030/m2235 v13170/m2217;v0317\
    0/m1368 v03588/m1311;v06689/m2185 v09237/m2197 v10495/m2211 v11320/m2220;v03117/m1301 v03567/m\
    1311;v06773/m2185 v09311/m2197 v10642/m2211 v11333/m2220;v03186/m1368 v03588/m1743;v06722/m223\
    0 v09237/m2198 v10544/m2211 v11320/m2221;v06747/m2230 v09278/m2197 v10586/m2211 v11327/m2220;v\
    03136/m1368 v03567/m1743;v06779/m2230 v09311/m2198 v10649/m2211 v11333/m2221;v10460/m2188 v136\
    49/m2202 v13860/m2214 v14974/m2225;v10642/m2188 v13755/m2201 v13972/m2214 v14995/m2225;v10691/\
    m2188 v13788/m2201 v13999/m2237 v15002/m2225;v10565/m2188 v13748/m2202 v13939/m2237 v14981/m22\
    25;v10607/m2188 v13781/m2202 v13907/m2237 v14988/m2225"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block020.Rows032From000

open EN.Certificate.ReplayGluingRows.Block020



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17750 v21571 v22743 v23272 v22743 v23272 v31400 v3176\
      2 v23519 v43748 v32190 v43861 v32190 v43861 v40991 v45123;v06103 v08707 v12384 v12690;v1\
      8390 v22683 v22526 v26721 v27426 v31317 v38264 v38882 v22687 v38135 v26734 v38155 v3132\
      6 v44812 v38893 v45146;v06186 v08882 v12357 v12718;v18387 v22699 v22523 v26749 v27424 v3\
      1337 v38257 v38907 v22679 v38132 v26719 v38150 v31312 v44810 v38876 v45148;v06198 v0886\
      1 v12384 v12665;v18398 v22703 v22535 v26751 v27431 v31341 v38270 v38908 v22687 v38135 v2\
      6731 v38153 v31326 v44812 v38890 v45138;v06134 v08756 v12413 v12641;v18396 v22689 v2253\
      3 v26730 v27441 v31330 v38272 v38891 v22689 v38134 v26730 v38152 v31330 v44822 v38891 v4\
      5170;v18395 v22706 v22532 v26750 v27436 v31345 v38267 v38894 v22686 v38133 v26729 v3815\
      1 v31319 v44816 v38887 v45164;v06241 v09110 v12562 v12983;v16554 v17854 v18712 v19730 v2\
      2196 v22929 v28546 v29218 v25167 v34786 v28546 v35267 v32171 v38467 v40972 v41552;v0634\
      6 v09153 v12532 v13022;v16570 v17862 v18728 v19750 v22221 v22952 v28572 v29253 v25178 v3\
      4791 v28568 v35277 v32201 v38487 v40978 v41557;v06283 v09110 v12544 v12872;v16560 v1785\
      4 v18718 v19730 v22188 v22922 v28537 v29208 v25173 v34786 v28561 v35267 v32179 v38460 v4\
      0964 v41551;v16566 v17859 v18718 v19738 v22209 v22940 v28561 v29235 v25160 v34781 v2853\
      7 v35253 v32186 v38473 v40964 v41553;v06374 v09153 v12553 v12927;v16574 v17862 v18729 v1\
      9750 v22214 v22945 v28570 v29251 v25183 v34791 v28569 v35277 v32205 v38486 v40977 v41556\
      \x3bv18640 v22922 v22960 v27057 v28286 v31357 v38306 v38925 v28326 v38460 v31425 v39207 \
      v38302 v44909 v45163 v45447;v18666 v22945 v22990 v27100 v28294 v31371 v38345 v38950 v283\
      47 v38486 v31464 v39255 v38292 v44901 v45152 v45451;v18673 v22949 v22998 v27101 v28306 v\
      31374 v38348 v38951 v28354 v38478 v31449 v39241 v38311 v44915 v45134 v45443;v18648 v2292\
      9 v22977 v27067 v28295 v31357 v38296 v38916 v28341 v38467 v31434 v39217 v38334 v44909 v4\
      5157 v45419;v18655 v22935 v22969 v27076 v28307 v31364 v38315 v38934 v28317 v38452 v3141\
      5 v39196 v38335 v44920 v45139 v45439"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17750/m1991 v21571/m1994 v22743/m2000 v23272/m2001 v22\
      743/m2003 v23272/m2004 v31400/m2006 v31762/m2007 v23519/m2008 v43748/m2011 v32190/m2017 \
      v43861/m2020 v32190/m2022 v43861/m2025 v40991/m2027 v45123/m2413;v06103/m2227 v08707/m22\
      33 v12384/m2245 v12690/m2256;v18390/m2263 v22683/m2274 v22526/m2287 v26721/m2295 v27426/\
      m2303 v31317/m2312 v38264/m2319 v38882/m2329 v22687/m2336 v38135/m2348 v26734/m2363 v381\
      55/m2371 v31326/m2383 v44812/m2392 v38893/m2403 v45146/m2414;v06186/m2226 v08882/m2233 v\
      12357/m2244 v12718/m2256;v18387/m2264 v22699/m2274 v22523/m2288 v26749/m2295 v27424/m230\
      4 v31337/m2312 v38257/m2320 v38907/m2329 v22679/m2336 v38132/m2348 v26719/m2363 v38150/m\
      2371 v31312/m2383 v44810/m2393 v38876/m2403 v45148/m2415;v06198/m2227 v08861/m2233 v1238\
      4/m2246 v12665/m2256;v18398/m2264 v22703/m2274 v22535/m2288 v26751/m2295 v27431/m2304 v3\
      1341/m2312 v38270/m2320 v38908/m2328 v22687/m2337 v38135/m2349 v26731/m2363 v38153/m237\
      1 v31326/m2384 v44812/m2394 v38890/m2403 v45138/m2415;v06134/m2227 v08756/m2233 v12413/m\
      2245 v12641/m2257;v18396/m2264 v22689/m2274 v22533/m2288 v26730/m2295 v27441/m2304 v3133\
      0/m2312 v38272/m2320 v38891/m2329 v22689/m2336 v38134/m2348 v26730/m2363 v38152/m2370 v3\
      1330/m2383 v44822/m2393 v38891/m2403 v45170/m2414;v18395/m2264 v22706/m2274 v22532/m228\
      8 v26750/m2295 v27436/m2304 v31345/m2312 v38267/m2320 v38894/m2328 v22686/m2336 v38133/m\
      2348 v26729/m2363 v38151/m2371 v31319/m2383 v44816/m2393 v38887/m2403 v45164/m2414;v0624\
      1/m2231 v09110/m2238 v12562/m2250 v12983/m2260;v16554/m2268 v17854/m2278 v18712/m2290 v1\
      9730/m2297 v22196/m2306 v22929/m2314 v28546/m2323 v29218/m2331 v25167/m2342 v34786/m235\
      4 v28546/m2365 v35267/m2374 v32171/m2387 v38467/m2398 v40972/m2406 v41552/m2419;v06346/m\
      2231 v09153/m2238 v12532/m2251 v13022/m2260;v16570/m2268 v17862/m2278 v18728/m2290 v1975\
      0/m2297 v22221/m2306 v22952/m2314 v28572/m2323 v29253/m2331 v25178/m2342 v34791/m2354 v2\
      8568/m2365 v35277/m2374 v32201/m2387 v38487/m2398 v40978/m2406 v41557/m2419;v06283/m223\
      1 v09110/m2239 v12544/m2252 v12872/m2260;v16560/m2268 v17854/m2280 v18718/m2291 v19730/m\
      2298 v22188/m2306 v22922/m2314 v28537/m2323 v29208/m2331 v25173/m2342 v34786/m2356 v2856\
      1/m2365 v35267/m2375 v32179/m2387 v38460/m2398 v40964/m2407 v41551/m2419;v16566/m2269 v1\
      7859/m2279 v18718/m2290 v19738/m2297 v22209/m2306 v22940/m2314 v28561/m2323 v29235/m233\
      1 v25160/m2343 v34781/m2355 v28537/m2365 v35253/m2374 v32186/m2387 v38473/m2398 v40964/m\
      2406 v41553/m2419;v06374/m2231 v09153/m2239 v12553/m2251 v12927/m2260;v16574/m2268 v1786\
      2/m2280 v18729/m2290 v19750/m2298 v22214/m2306 v22945/m2314 v28570/m2323 v29251/m2331 v2\
      5183/m2342 v34791/m2356 v28569/m2365 v35277/m2375 v32205/m2387 v38486/m2398 v40977/m240\
      6 v41556/m2419;v18640/m2271 v22922/m2282 v22960/m2293 v27057/m2300 v28286/m2309 v31357/m\
      2316 v38306/m2326 v38925/m2334 v28326/m2345 v38460/m2358 v31425/m2367 v39207/m2378 v3830\
      2/m2390 v44909/m2400 v45163/m2410 v45447/m2422;v18666/m2271 v22945/m2282 v22990/m2293 v2\
      7100/m2300 v28294/m2309 v31371/m2316 v38345/m2326 v38950/m2334 v28347/m2345 v38486/m235\
      8 v31464/m2367 v39255/m2378 v38292/m2390 v44901/m2400 v45152/m2410 v45451/m2422;v18673/m\
      2271 v22949/m2282 v22998/m2293 v27101/m2300 v28306/m2309 v31374/m2316 v38348/m2326 v3895\
      1/m2333 v28354/m2345 v38478/m2358 v31449/m2367 v39241/m2378 v38311/m2390 v44915/m2400 v4\
      5134/m2410 v45443/m2422;v18648/m2271 v22929/m2282 v22977/m2293 v27067/m2300 v28295/m231\
      0 v31357/m2317 v38296/m2326 v38916/m2334 v28341/m2345 v38467/m2358 v31434/m2367 v39217/m\
      2378 v38334/m2390 v44909/m2401 v45157/m2411 v45419/m2423;v18655/m2271 v22935/m2282 v2296\
      9/m2293 v27076/m2300 v28307/m2310 v31364/m2317 v38315/m2326 v38934/m2334 v28317/m2345 v3\
      8452/m2358 v31415/m2367 v39196/m2378 v38335/m2390 v44920/m2401 v45139/m2411 v45439/m2423"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01448 v02278;v07100 v09801 v11987 v13056;v01485 v02310;v07\
    106 v09815 v11958 v13069;v01464 v02294;v07113 v09822 v11993 v13063;v01501 v02326;v07120 v0983\
    6 v12000 v13099;v07126 v09850 v11975 v13083;v02561 v03096;v05494 v08339 v09859 v10999;v02577 v\
    03133;v05522 v08373 v09894 v11037;v02583 v03154;v05501 v08346 v09866 v11005;v05515 v08359 v098\
    73 v11012;v02616 v03183;v05536 v08387 v09901 v11044;v07629 v10413 v13031 v13827;v07633 v10427 \
    v13042 v13847;v07640 v10434 v13035 v13840;v07634 v10441 v13045 v13854;v07641 v10455 v13039 v13\
    882"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01448/m128 v02278/m161;v07100/m2064 v09801/m2077 v11987/m2\
    086 v13056/m2103;v01485/m128 v02310/m161;v07106/m2064 v09815/m2077 v11958/m2086 v13069/m2103;v\
    01464/m129 v02294/m162;v07113/m2065 v09822/m2077 v11993/m2087 v13063/m2103;v01501/m129 v02326/\
    m162;v07120/m2065 v09836/m2077 v12000/m2087 v13099/m2103;v07126/m2064 v09850/m2077 v11975/m208\
    6 v13083/m2103;v02561/m145 v03096/m181;v05494/m2069 v08339/m2079 v09859/m2094 v10999/m2107;v02\
    577/m145 v03133/m181;v05522/m2069 v08373/m2079 v09894/m2094 v11037/m2107;v02583/m146 v03154/m1\
    81;v05501/m2069 v08346/m2079 v09866/m2094 v11005/m2107;v05515/m2069 v08359/m2079 v09873/m2094 \
    v11012/m2107;v02616/m145 v03183/m181;v05536/m2069 v08387/m2079 v09901/m2094 v11044/m2107;v0762\
    9/m2071 v10413/m2083 v13031/m2096 v13827/m2112;v07633/m2071 v10427/m2083 v13042/m2096 v13847/m\
    2112;v07640/m2072 v10434/m2083 v13035/m2097 v13840/m2112;v07634/m2073 v10441/m2083 v13045/m209\
    8 v13854/m2112;v07641/m2074 v10455/m2083 v13039/m2099 v13882/m2112"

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

end EN.Certificate.ReplayGluingRows.Block020.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block020 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block020



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block020.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block020.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block020.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block020.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block020.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block020.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block020.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block020.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block020
end
end
