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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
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
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P014
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block026Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock026.B0003

/-! Check gluing witnesses and assemble the verified table for block 026. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock026.B0000 -/
section
/- ENReplay.Batches.GluingBlock026.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows000From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v02620;v02641;v02565;v02696\
      \x3bv02675;v02662;v02717;v02641;v02586;v02738;v02751;v02675;v02620;v02696;v02565;v02641;\
      v02662;v02675;v01901;v01848;v01917;v01938;v02772;v02696"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v02620/m276;v02641/m276;v02565/m276;v02696/m276;v02675/m276;v02662/m276;v02717\
      /m278;v02641/m278;v02586/m278;v02738/m278;v02751/m278;v02675/m824;v02620/m392;v02696/m39\
      2;v02565/m392;v02641/m392;v02662/m392;v02675/m392;v01901/m281;v01848/m281;v01917/m281;v0\
      1938/m281;v02772/m870;v02696/m870"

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
    3;v00489;v00610;v00575;v00540;v00658;v00634;v02641;v02717;v02586;v02751;v02738;v02675;v02641;v\
    02620;v02565;v02675;v02696;v02662;v02696;v02772;v02607;v02751;v02696;v02751;v01848;v01832;v018\
    64;v01885;v02696;v02620"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m\
      1;v00215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v\
      00017/m1;v00161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v0\
      0470/m20;v00513/m21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v0\
      2641/m276;v02717/m276;v02586/m276;v02751/m276;v02738/m276;v02675/m277;v02641/m278;v02620\
      /m278;v02565/m278;v02675/m278;v02696/m278;v02662/m278;v02696/m392;v02772/m392;v02607/m39\
      2;v02751/m392;v02696/m391;v02751/m391;v01848/m281;v01832/m281;v01864/m281;v01885/m281;v0\
      2696/m870;v02620/m870"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows000From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v02635;v02656;v02580;v02711;v02690;v02669;v02732;v02656;\
    v02601;v02745;v02766;v02685;v02623;v02699;v02568;v02644;v02665;v02678;v01912;v01859;v01932;v01\
    949;v02775;v02699"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/m8;v0\
    0190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;v00200/m12;\
    v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;v00490/m21;v00514\
    /m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v02635/m276;v02656/m276;v02580/m27\
    6;v02711/m276;v02690/m276;v02669/m277;v02732/m278;v02656/m278;v02601/m278;v02745/m824;v02766/m\
    278;v02685/m824;v02623/m392;v02699/m392;v02568/m392;v02644/m392;v02665/m392;v02678/m392;v01912\
    /m281;v01859/m281;v01932/m281;v01949/m281;v02775/m870;v02699/m870"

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
    01578 v01807;v01599 v01819;v05539 v07648 v07781 v10530;v05546 v07654 v07755 v10537;v05497 v076\
    31 v07723 v10425;v05574 v07672 v07801 v10572;v05567 v07665 v07815 v10558;v05560 v07661 v07794 \
    v10544;v05581 v07749 v07678 v10579;v05546 v07755 v07654 v10537;v05504 v07717 v07637 v10432;v05\
    602 v07775 v07691 v10600;v05609 v07768 v07700 v10614;v05595 v07762 v07665 v10586;v06207 v0782\
    2 v10276 v11196;v06214 v07828 v10281 v11209;v06228 v07730 v10293 v11135;v06249 v07835 v10293 v\
    11216;v06242 v07794 v10300 v11176;v06235 v07762 v10288 v11095;v04514 v06298 v06298 v09125;v044\
    97 v06221 v06221 v09099;v04525 v06305 v06326 v09135;v04532 v06312 v06312 v09130;v06256 v07841 \
    v10307 v11230;v06214 v07828 v10281 v11209"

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
      819/m76;v05539/m5731 v07648/m5737 v07781/m5748 v10530/m5759;v05546/m5731 v07654/m5737 v0\
      7755/m5748 v10537/m5759;v05497/m5731 v07631/m5737 v07723/m5748 v10425/m5759;v05574/m573\
      1 v07672/m5737 v07801/m5748 v10572/m5759;v05567/m5731 v07665/m5737 v07815/m5748 v10558/m\
      5759;v05560/m5731 v07661/m5737 v07794/m5748 v10544/m5759;v05581/m5732 v07749/m5741 v0767\
      8/m5750 v10579/m5760;v05546/m5732 v07755/m5741 v07654/m5750 v10537/m5760;v05504/m5732 v0\
      7717/m5741 v07637/m5750 v10432/m5760;v05602/m5732 v07775/m5741 v07691/m5750 v10600/m5760\
      \x3bv05609/m5732 v07768/m5741 v07700/m5750 v10614/m5760;v05595/m5732 v07762/m5741 v07665\
      /m5752 v10586/m5760;v06207/m5733 v07822/m5743 v10276/m5755 v11196/m5761;v06214/m5733 v07\
      828/m5743 v10281/m5754 v11209/m5761;v06228/m5733 v07730/m5743 v10293/m5755 v11135/m5761;\
      v06249/m5733 v07835/m5743 v10293/m5754 v11216/m5761;v06242/m5733 v07794/m5743 v10300/m57\
      55 v11176/m5761;v06235/m5733 v07762/m5743 v10288/m5755 v11095/m5761;v04514/m5734 v06298/\
      m5745 v06298/m5756 v09125/m5763;v04497/m5734 v06221/m5745 v06221/m5756 v09099/m5763;v045\
      25/m5734 v06305/m5745 v06326/m5756 v09135/m5763;v04532/m5734 v06312/m5745 v06312/m5756 v\
      09130/m5763;v06256/m5736 v07841/m5746 v10307/m5757 v11230/m5765;v06214/m5736 v07828/m574\
      6 v10281/m5757 v11209/m5765"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows000From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v02656;v02732;v02601;v02766;v02745;v02685;v02656;v0\
      2635;v02580;v02690;v02711;v02669;v02699;v02775;v02610;v02754;v02702;v02757;v01859;v01843\
      \x3bv01879;v01896;v02699;v02623"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v02656/m276;v02732/m276;v0260\
      1/m276;v02766/m276;v02745/m277;v02685/m277;v02656/m278;v02635/m278;v02580/m278;v02690/m2\
      78;v02711/m278;v02669/m824;v02699/m392;v02775/m392;v02610/m392;v02754/m392;v02702/m391;v\
      02757/m391;v01859/m281;v01843/m281;v01879/m281;v01896/m281;v02699/m870;v02623/m870"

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
    v01807;v05546 v07654 v07755 v10537;v05581 v07678 v07749 v10579;v05504 v07637 v07717 v10432;v05\
    609 v07700 v07768 v10614;v05602 v07691 v07775 v10600;v05595 v07665 v07762 v10586;v05546 v0775\
    5 v07654 v10537;v05539 v07781 v07648 v10530;v05497 v07723 v07631 v10425;v05567 v07815 v07665 v\
    10558;v05574 v07801 v07672 v10572;v05560 v07794 v07661 v10544;v06214 v07828 v10281 v11209;v062\
    56 v07841 v10307 v11230;v06270 v07736 v10340 v11149;v06291 v07854 v10326 v11236;v06284 v07801 \
    v10347 v11183;v06277 v07768 v10319 v11102;v04497 v06221 v06221 v09099;v04492 v06207 v06207 v09\
    088;v04503 v06228 v06249 v09111;v04509 v06235 v06235 v09105;v06214 v07828 v10281 v11209;v0620\
    7 v07822 v10276 v11196"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m6;v00\
    802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m65;v00904/m4\
    7 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;v00749/m49 v01272\
    /m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;v00892/m51 v01462/m69;v\
    00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;v01351/m56 v01738/m73;v01330/\
    m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;v01462/m58 v01759/m78;v01599/m58 v0\
    1819/m78;v01578/m58 v01807/m78;v05546/m5731 v07654/m5737 v07755/m5748 v10537/m5759;v05581/m573\
    1 v07678/m5737 v07749/m5748 v10579/m5759;v05504/m5731 v07637/m5737 v07717/m5748 v10432/m5759;v\
    05609/m5731 v07700/m5737 v07768/m5748 v10614/m5759;v05602/m5731 v07691/m5737 v07775/m5748 v106\
    00/m5759;v05595/m5731 v07665/m5739 v07762/m5748 v10586/m5759;v05546/m5732 v07755/m5741 v07654/\
    m5750 v10537/m5760;v05539/m5732 v07781/m5741 v07648/m5750 v10530/m5760;v05497/m5732 v07723/m57\
    41 v07631/m5750 v10425/m5760;v05567/m5732 v07815/m5741 v07665/m5750 v10558/m5760;v05574/m5732 \
    v07801/m5741 v07672/m5750 v10572/m5760;v05560/m5732 v07794/m5741 v07661/m5750 v10544/m5760;v06\
    214/m5733 v07828/m5743 v10281/m5754 v11209/m5761;v06256/m5733 v07841/m5743 v10307/m5754 v11230\
    /m5761;v06270/m5733 v07736/m5743 v10340/m5754 v11149/m5761;v06291/m5733 v07854/m5743 v10326/m5\
    754 v11236/m5761;v06284/m5733 v07801/m5743 v10347/m5754 v11183/m5761;v06277/m5733 v07768/m574\
    3 v10319/m5754 v11102/m5761;v04497/m5734 v06221/m5745 v06221/m5756 v09099/m5763;v04492/m5734 v\
    06207/m5745 v06207/m5756 v09088/m5763;v04503/m5734 v06228/m5745 v06249/m5756 v09111/m5763;v045\
    09/m5734 v06235/m5745 v06235/m5756 v09105/m5763;v06214/m5736 v07828/m5746 v10281/m5757 v11209/\
    m5765;v06207/m5736 v07822/m5746 v10276/m5758 v11196/m5765"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows000From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541\
      \x3bv00957 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;\
      v00839 v01351;v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v013\
      09 v01710;v01388 v01738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v\
      01819;v01636 v01819;v05553 v07654 v07788 v10481;v05588 v07685 v07755 v10488;v05511 v0763\
      7 v07723 v10418;v05637 v07700 v07808 v10523;v05630 v07696 v07815 v10509;v05623 v07665 v0\
      7794 v10495;v05588 v07755 v07685 v10488;v05553 v07788 v07654 v10481;v05511 v07723 v0763\
      7 v10418;v05630 v07815 v07696 v10509;v05637 v07808 v07700 v10523;v05623 v07794 v07665 v1\
      0495;v06221 v07828 v10281 v11203;v06263 v07848 v10314 v11209;v06305 v07736 v10326 v11142\
      \x3bv06326 v07854 v10340 v11223;v06319 v07808 v10333 v11176;v06312 v07768 v10319 v11095;\
      v04520 v06263 v06263 v09099;v04497 v06214 v06214 v09094;v04525 v06270 v06291 v09118;v045\
      32 v06277 v06277 v09105;v06263 v07848 v10314 v11209;v06221 v07828 v10281 v11203"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m64;v0\
    0839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m66;v00969/m\
    46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67;v00839/m50 v0135\
    1/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/m70;v00969/m53 v01599/m70;\
    v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/m74;v01388/m56 v01738/m75;v01557\
    /m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/m79;v01636/m57 v01819/m79;v01636/m58 v\
    01819/m80;v05553/m5731 v07654/m5738 v07788/m5748 v10481/m5759;v05588/m5731 v07685/m5737 v07755\
    /m5749 v10488/m5759;v05511/m5731 v07637/m5738 v07723/m5749 v10418/m5759;v05637/m5731 v07700/m5\
    738 v07808/m5749 v10523/m5759;v05630/m5731 v07696/m5738 v07815/m5749 v10509/m5759;v05623/m573\
    1 v07665/m5740 v07794/m5749 v10495/m5759;v05588/m5732 v07755/m5742 v07685/m5750 v10488/m5760;v\
    05553/m5732 v07788/m5741 v07654/m5751 v10481/m5760;v05511/m5732 v07723/m5742 v07637/m5751 v104\
    18/m5760;v05630/m5732 v07815/m5742 v07696/m5751 v10509/m5760;v05637/m5732 v07808/m5742 v07700/\
    m5751 v10523/m5760;v05623/m5732 v07794/m5742 v07665/m5753 v10495/m5760;v06221/m5733 v07828/m57\
    44 v10281/m5755 v11203/m5761;v06263/m5733 v07848/m5743 v10314/m5755 v11209/m5762;v06305/m5733 \
    v07736/m5744 v10326/m5755 v11142/m5761;v06326/m5733 v07854/m5744 v10340/m5755 v11223/m5762;v06\
    319/m5733 v07808/m5743 v10333/m5755 v11176/m5762;v06312/m5733 v07768/m5744 v10319/m5755 v11095\
    /m5762;v04520/m5734 v06263/m5745 v06263/m5756 v09099/m5764;v04497/m5735 v06214/m5745 v06214/m5\
    756 v09094/m5763;v04525/m5735 v06270/m5745 v06291/m5756 v09118/m5764;v04532/m5735 v06277/m574\
    5 v06277/m5756 v09105/m5764;v06263/m5736 v07848/m5746 v10314/m5758 v11209/m5766;v06221/m5736 v\
    07828/m5747 v10281/m5758 v11203/m5765"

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
      0544;v00638;v00659;v02623;v02644;v02568;v02699;v02678;v02665;v02718;v02642;v02587;v02739\
      \x3bv02752;v02676;v02635;v02711;v02580;v02656;v02669;v02690;v01902;v01849;v01918;v01939;\
      v02775;v02702"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v02623/m276;v02644/m276;v02568/m276;v02699/m276;v02678/m276;v02665/m276;v02718/\
    m278;v02642/m278;v02587/m278;v02739/m278;v02752/m278;v02676/m824;v02635/m392;v02711/m392;v0258\
    0/m392;v02656/m392;v02669/m391;v02690/m392;v01902/m281;v01849/m281;v01918/m281;v01939/m281;v02\
    775/m869;v02702/m870"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows008From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v011\
      20 v02049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v\
      02620;v01864 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v0256\
      5;v01351 v02662;v02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v0\
      6207 v07822 v12545 v12960;v06249 v07835 v12549 v12966;v06228 v07730 v12521 v12849;v0621\
      4 v07828 v12521 v12972;v06235 v07762 v12559 v12935;v06242 v07794 v12556 v12894;v08227 v1\
      0354 v09981 v13519;v08253 v10366 v09995 v13526;v08246 v10359 v09876 v13465;v08234 v1035\
      9 v09827 v13552;v08267 v10319 v10002 v13538;v08260 v10288 v09918 v13484;v05539 v07648 v0\
      9904 v13105;v05574 v07672 v09939 v13115;v05497 v07631 v09862 v13041;v05546 v07654 v0981\
      3 v13068;v05560 v07661 v09932 v13111;v05567 v07665 v09918 v13075;v05968 v09600 v09600 v1\
      2818;v05987 v09567 v09567 v12806;v05980 v09527 v09593 v12773;v05993 v09586 v09586 v12822\
      \x3bv06256 v09706 v10307 v13566;v06284 v09720 v10347 v13573"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156\
      \x3bv01107/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 \
      v02086/m159;v00162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m\
      130 v02539/m169;v01832/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;\
      v01885/m134 v02675/m175;v01272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v025\
      65/m180;v01351/m143 v02662/m180;v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m\
      147 v02861/m184;v02049/m147 v02861/m185;v02128/m147 v02958/m185;v06207/m5767 v07822/m578\
      4 v12545/m5806 v12960/m5831;v06249/m5767 v07835/m5784 v12549/m5806 v12966/m5831;v06228/m\
      5767 v07730/m5784 v12521/m5806 v12849/m5831;v06214/m5767 v07828/m5785 v12521/m5809 v1297\
      2/m5832;v06235/m5767 v07762/m5784 v12559/m5806 v12935/m5831;v06242/m5767 v07794/m5785 v1\
      2556/m5807 v12894/m5832;v08227/m5770 v10354/m5787 v09981/m5812 v13519/m5835;v08253/m577\
      0 v10366/m5787 v09995/m5812 v13526/m5835;v08246/m5770 v10359/m5787 v09876/m5812 v13465/m\
      5835;v08234/m5770 v10359/m5788 v09827/m5812 v13552/m5835;v08267/m5770 v10319/m5788 v1000\
      2/m5812 v13538/m5835;v08260/m5770 v10288/m5787 v09918/m5812 v13484/m5836;v05539/m5773 v0\
      7648/m5793 v09904/m5816 v13105/m5841;v05574/m5773 v07672/m5793 v09939/m5816 v13115/m5841\
      \x3bv05497/m5773 v07631/m5793 v09862/m5816 v13041/m5841;v05546/m5773 v07654/m5794 v09813\
      /m5816 v13068/m5842;v05560/m5773 v07661/m5793 v09932/m5816 v13111/m5841;v05567/m5773 v07\
      665/m5794 v09918/m5816 v13075/m5840;v05968/m5776 v09600/m5796 v09600/m5819 v12818/m5845;\
      v05987/m5776 v09567/m5797 v09567/m5820 v12806/m5846;v05980/m5776 v09527/m5796 v09593/m58\
      20 v12773/m5846;v05993/m5776 v09586/m5796 v09586/m5819 v12822/m5845;v06256/m5781 v09706/\
      m5802 v10307/m5824 v13566/m5848;v06284/m5781 v09720/m5802 v10347/m5824 v13573/m5848"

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
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v026\
    44;v02720;v02589;v02754;v02741;v02681;v02642;v02621;v02566;v02676;v02697;v02663;v02711;v02779;\
    v02614;v02766;v02706;v02761;v01849;v01833;v01865;v01886;v02702;v02626"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052\
      /m0;v00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m\
      14;v00490/m17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m\
      24;v00635/m24;v02644/m276;v02720/m276;v02589/m276;v02754/m276;v02741/m276;v02681/m277;v0\
      2642/m278;v02621/m278;v02566/m278;v02676/m278;v02697/m278;v02663/m278;v02711/m392;v02779\
      /m391;v02614/m391;v02766/m392;v02706/m391;v02761/m391;v01849/m281;v01833/m281;v01865/m28\
      1;v01886/m281;v02702/m870;v02626/m870"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows008From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v0\
      2165;v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717\
      \x3bv01975 v02586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;\
      v02107 v03034;v02239 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v06249 v07835 v125\
      49 v12966;v06396 v07861 v12566 v12985;v06354 v07743 v12528 v12855;v06291 v07854 v12538 v\
      12991;v06375 v07775 v12573 v12941;v06389 v07815 v12559 v12901;v08253 v10366 v09995 v1352\
      6;v08313 v10399 v10030 v13566;v08301 v10380 v09890 v13472;v08260 v10392 v09841 v13585;v0\
      8325 v10347 v10037 v13573;v08320 v10300 v09932 v13491;v05574 v07672 v09939 v13115;v0567\
      9 v07707 v10044 v13127;v05532 v07644 v09897 v13047;v05609 v07700 v09848 v13082;v05658 v0\
      7672 v10037 v13115;v05672 v07700 v10002 v13082;v05987 v09567 v09567 v12806;v06051 v0953\
      4 v09534 v12796;v06037 v09513 v09541 v12759;v06057 v09553 v09553 v12812;v06284 v09720 v1\
      0347 v13573;v06382 v09706 v10399 v13566"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/\
      m126 v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v\
      02526/m167;v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/\
      m175;v01954/m134 v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m14\
      3 v02696/m180;v01409/m143 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v0\
      2107/m147 v03034/m184;v02239/m147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903\
      /m185;v02260/m147 v03000/m185;v06249/m5767 v07835/m5784 v12549/m5806 v12966/m5831;v06396\
      /m5767 v07861/m5784 v12566/m5806 v12985/m5831;v06354/m5767 v07743/m5784 v12528/m5806 v12\
      855/m5831;v06291/m5767 v07854/m5785 v12538/m5808 v12991/m5832;v06375/m5767 v07775/m5784 \
      v12573/m5807 v12941/m5831;v06389/m5767 v07815/m5785 v12559/m5807 v12901/m5832;v08253/m57\
      70 v10366/m5787 v09995/m5812 v13526/m5835;v08313/m5770 v10399/m5787 v10030/m5812 v13566/\
      m5835;v08301/m5770 v10380/m5787 v09890/m5812 v13472/m5835;v08260/m5771 v10392/m5788 v098\
      41/m5812 v13585/m5835;v08325/m5770 v10347/m5788 v10037/m5812 v13573/m5835;v08320/m5770 v\
      10300/m5787 v09932/m5812 v13491/m5836;v05574/m5773 v07672/m5793 v09939/m5816 v13115/m584\
      1;v05679/m5773 v07707/m5793 v10044/m5816 v13127/m5841;v05532/m5773 v07644/m5793 v09897/m\
      5816 v13047/m5841;v05609/m5773 v07700/m5794 v09848/m5816 v13082/m5842;v05658/m5773 v0767\
      2/m5791 v10037/m5816 v13115/m5839;v05672/m5773 v07700/m5792 v10002/m5816 v13082/m5840;v0\
      5987/m5776 v09567/m5797 v09567/m5820 v12806/m5846;v06051/m5776 v09534/m5797 v09534/m582\
      0 v12796/m5846;v06037/m5776 v09513/m5797 v09541/m5820 v12759/m5846;v06057/m5776 v09553/m\
      5797 v09553/m5820 v12812/m5846;v06284/m5781 v09720/m5802 v10347/m5824 v13573/m5848;v0638\
      2/m5781 v09706/m5803 v10399/m5825 v13566/m5849"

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
    65 v02903;v02065 v02882;v02181 v02979;v06221 v07828 v12549 v12972;v06326 v07854 v12582 v12991;\
    v06305 v07736 v12538 v12861;v06263 v07848 v12528 v13011;v06312 v07768 v12578 v12947;v06319 v07\
    808 v12559 v12915;v08239 v10366 v09988 v13559;v08284 v10406 v10016 v13592;v08279 v10392 v0988\
    3 v13512;v08239 v10380 v09834 v13611;v08291 v10333 v10023 v13592;v08284 v10300 v09925 v13512;v\
    05553 v07654 v09911 v13068;v05637 v07700 v09974 v13082;v05511 v07637 v09869 v13034;v05588 v076\
    85 v09820 v13062;v05623 v07665 v09967 v13075;v05630 v07696 v09953 v13094;v05974 v09607 v09607 \
    v12806;v06012 v09560 v09560 v12802;v06005 v09527 v09586 v12766;v06018 v09593 v09593 v12812;v06\
    263 v09713 v10314 v13526;v06319 v09725 v10333 v13538"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v06221/m5767 v07828/m5784 v1\
    2549/m5809 v12972/m5831;v06326/m5767 v07854/m5784 v12582/m5806 v12991/m5831;v06305/m5767 v0773\
    6/m5784 v12538/m5807 v12861/m5831;v06263/m5767 v07848/m5784 v12528/m5809 v13011/m5831;v06312/m\
    5767 v07768/m5784 v12578/m5807 v12947/m5831;v06319/m5767 v07808/m5785 v12559/m5808 v12915/m583\
    2;v08239/m5770 v10366/m5788 v09988/m5812 v13559/m5835;v08284/m5770 v10406/m5787 v10016/m5812 v\
    13592/m5835;v08279/m5770 v10392/m5787 v09883/m5812 v13512/m5835;v08239/m5771 v10380/m5788 v098\
    34/m5812 v13611/m5836;v08291/m5770 v10333/m5788 v10023/m5812 v13592/m5836;v08284/m5771 v10300/\
    m5788 v09925/m5812 v13512/m5836;v05553/m5773 v07654/m5793 v09911/m5816 v13068/m5841;v05637/m57\
    73 v07700/m5793 v09974/m5816 v13082/m5841;v05511/m5773 v07637/m5793 v09869/m5816 v13034/m5841;\
    v05588/m5773 v07685/m5793 v09820/m5816 v13062/m5841;v05623/m5773 v07665/m5791 v09967/m5816 v13\
    075/m5841;v05630/m5773 v07696/m5793 v09953/m5816 v13094/m5841;v05974/m5776 v09607/m5797 v09607\
    /m5820 v12806/m5845;v06012/m5776 v09560/m5797 v09560/m5820 v12802/m5845;v06005/m5776 v09527/m5\
    797 v09586/m5820 v12766/m5846;v06018/m5776 v09593/m5796 v09593/m5819 v12812/m5845;v06263/m578\
    1 v09713/m5802 v10314/m5825 v13526/m5848;v06319/m5781 v09725/m5803 v10333/m5825 v13538/m5848"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock026.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows008From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v09612 v10621 v12874 v13722;v09624 v10635 v12887 v13729;v09619 v10439 \
    v12836 v13635;v09638 v10649 v12908 v13762;v09659 v10586 v12901 v13741;v09652 v10544 v12894 v13\
    736;v09799 v11076 v13055 v13895;v09813 v11089 v13068 v13901;v09806 v11082 v13034 v13839;v0982\
    7 v11108 v13089 v13926;v09848 v11102 v13082 v13914;v09841 v11095 v13075 v13907;v09612 v10621 v\
    13458 v13965;v09638 v10649 v13472 v13978;v09619 v10439 v13479 v13853;v09624 v10635 v13498 v139\
    92;v09652 v10544 v13491 v13939;v09659 v10586 v13484 v13907;v12286 v12566 v12566 v12985;v12292 \
    v12549 v12549 v12966;v12309 v12538 v12582 v12991;v12313 v12578 v12578 v12998;v12516 v13004 v14\
    649 v14869;v12521 v12972 v14659 v14862"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v09612/m5768 v10621/m5786 v12874/m5810 v13722/m583\
    3;v09624/m5768 v10635/m5786 v12887/m5810 v13729/m5833;v09619/m5768 v10439/m5786 v12836/m5810 v\
    13635/m5833;v09638/m5768 v10649/m5786 v12908/m5810 v13762/m5833;v09659/m5768 v10586/m5786 v129\
    01/m5810 v13741/m5833;v09652/m5768 v10544/m5786 v12894/m5810 v13736/m5833;v09799/m5772 v11076/\
    m5789 v13055/m5813 v13895/m5837;v09813/m5772 v11089/m5789 v13068/m5813 v13901/m5837;v09806/m57\
    72 v11082/m5790 v13034/m5813 v13839/m5838;v09827/m5772 v11108/m5790 v13089/m5815 v13926/m5838;\
    v09848/m5772 v11102/m5789 v13082/m5813 v13914/m5837;v09841/m5772 v11095/m5790 v13075/m5813 v13\
    907/m5838;v09612/m5774 v10621/m5795 v13458/m5817 v13965/m5843;v09638/m5774 v10649/m5795 v13472\
    /m5817 v13978/m5843;v09619/m5774 v10439/m5795 v13479/m5817 v13853/m5843;v09624/m5774 v10635/m5\
    795 v13498/m5817 v13992/m5843;v09652/m5774 v10544/m5795 v13491/m5817 v13939/m5843;v09659/m577\
    4 v10586/m5795 v13484/m5817 v13907/m5843;v12286/m5777 v12566/m5798 v12566/m5821 v12985/m5847;v\
    12292/m5777 v12549/m5798 v12549/m5821 v12966/m5847;v12309/m5779 v12538/m5800 v12582/m5821 v129\
    91/m5847;v12313/m5777 v12578/m5798 v12578/m5821 v12998/m5847;v12516/m5782 v13004/m5804 v14649/\
    m5826 v14869/m5850;v12521/m5782 v12972/m5804 v14659/m5826 v14862/m5850"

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
      \x3bv02958 v03422;v03000 v03480;v09624 v10635 v12887 v13729;v09666 v10684 v12929 v13769;\
      v09631 v10453 v12843 v13642;v09678 v10698 v12947 v13795;v09699 v10600 v12941 v13776;v096\
      92 v10558 v12935 v13741;v09813 v11089 v13068 v13901;v09904 v11170 v13105 v13933;v09862 v\
      11128 v13041 v13846;v09918 v11189 v13075 v13958;v09939 v11183 v13115 v13946;v09932 v1117\
      6 v13111 v13939;v09638 v10649 v13472 v13978;v09706 v10719 v13566 v14006;v09652 v10467 v1\
      3491 v13867;v09678 v10698 v13578 v14018;v09720 v10572 v13573 v13946;v09725 v10614 v1353\
      8 v13914;v12292 v12549 v12549 v12966;v12319 v12545 v12545 v12960;v12292 v12521 v12549 v1\
      2972;v12322 v12559 v12559 v12979;v12521 v12972 v14659 v14862;v12545 v12960 v14678 v14858"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v00329/m1\
    0;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m173;v02436/m1\
    38 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v03000/m178;v02565/\
    m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696/m145 v03234/m181;v0281\
    9/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m186;v02958/m149 v03422/m188;v03\
    000/m149 v03480/m186;v09624/m5768 v10635/m5786 v12887/m5810 v13729/m5833;v09666/m5768 v10684/m\
    5786 v12929/m5810 v13769/m5833;v09631/m5769 v10453/m5786 v12843/m5810 v13642/m5833;v09678/m576\
    8 v10698/m5786 v12947/m5810 v13795/m5833;v09699/m5768 v10600/m5786 v12941/m5810 v13776/m5833;v\
    09692/m5768 v10558/m5786 v12935/m5810 v13741/m5834;v09813/m5772 v11089/m5789 v13068/m5813 v139\
    01/m5837;v09904/m5772 v11170/m5789 v13105/m5813 v13933/m5837;v09862/m5772 v11128/m5790 v13041/\
    m5813 v13846/m5838;v09918/m5772 v11189/m5790 v13075/m5815 v13958/m5838;v09939/m5772 v11183/m57\
    89 v13115/m5813 v13946/m5837;v09932/m5772 v11176/m5790 v13111/m5815 v13939/m5838;v09638/m5774 \
    v10649/m5795 v13472/m5817 v13978/m5843;v09706/m5774 v10719/m5795 v13566/m5817 v14006/m5843;v09\
    652/m5775 v10467/m5795 v13491/m5818 v13867/m5843;v09678/m5774 v10698/m5795 v13578/m5817 v14018\
    /m5843;v09720/m5774 v10572/m5795 v13573/m5817 v13946/m5843;v09725/m5774 v10614/m5795 v13538/m5\
    818 v13914/m5843;v12292/m5777 v12549/m5798 v12549/m5821 v12966/m5847;v12319/m5779 v12545/m579\
    8 v12545/m5821 v12960/m5847;v12292/m5779 v12521/m5801 v12549/m5823 v12972/m5847;v12322/m5779 v\
    12559/m5801 v12559/m5823 v12979/m5847;v12521/m5782 v12972/m5804 v14659/m5826 v14862/m5850;v125\
    45/m5782 v12960/m5804 v14678/m5830 v14858/m5850"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows008From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v01917 v02\
    607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v03126;v0267\
    5 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409;v02979 v03422;v\
    09631 v10628 v12881 v13668;v09673 v10663 v12887 v13675;v09624 v10446 v12836 v13628;v09692 v106\
    77 v12915 v13715;v09685 v10593 v12901 v13694;v09678 v10551 v12894 v13687;v09820 v11082 v13062 \
    v13839;v09911 v11128 v13068 v13846;v09869 v11122 v13034 v13833;v09953 v11163 v13094 v13888;v09\
    974 v11149 v13082 v13867;v09967 v11142 v13075 v13860;v09645 v10642 v13465 v13972;v09713 v1071\
    2 v13526 v13978;v09659 v10460 v13484 v13860;v09685 v10691 v13545 v13999;v09725 v10565 v13538 v\
    13939;v09739 v10607 v13533 v13907;v12298 v12528 v12528 v12855;v12292 v12521 v12521 v12849;v123\
    09 v12535 v12538 v12861;v12313 v12538 v12538 v12868;v12528 v13011 v14654 v14773;v12549 v12972 \
    v14659 v14759"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v02586/m1\
    73;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m178;v02436/m\
    140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v03110/m181;v02641\
    /m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v02840/m149 v03356/m186;v029\
    45/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m187;v02979/m150 v03422/m187;v0\
    9631/m5768 v10628/m5786 v12881/m5810 v13668/m5833;v09673/m5768 v10663/m5786 v12887/m5811 v1367\
    5/m5833;v09624/m5769 v10446/m5786 v12836/m5811 v13628/m5833;v09692/m5769 v10677/m5786 v12915/m\
    5811 v13715/m5833;v09685/m5769 v10593/m5786 v12901/m5811 v13694/m5833;v09678/m5769 v10551/m578\
    6 v12894/m5811 v13687/m5833;v09820/m5772 v11082/m5789 v13062/m5813 v13839/m5837;v09911/m5772 v\
    11128/m5789 v13068/m5814 v13846/m5837;v09869/m5772 v11122/m5789 v13034/m5814 v13833/m5837;v099\
    53/m5772 v11163/m5789 v13094/m5815 v13888/m5837;v09974/m5772 v11149/m5789 v13082/m5814 v13867/\
    m5837;v09967/m5772 v11142/m5789 v13075/m5814 v13860/m5837;v09645/m5774 v10642/m5795 v13465/m58\
    17 v13972/m5843;v09713/m5774 v10712/m5795 v13526/m5817 v13978/m5844;v09659/m5775 v10460/m5795 \
    v13484/m5818 v13860/m5843;v09685/m5774 v10691/m5795 v13545/m5817 v13999/m5844;v09725/m5775 v10\
    565/m5795 v13538/m5817 v13939/m5844;v09739/m5774 v10607/m5795 v13533/m5817 v13907/m5844;v12298\
    /m5777 v12528/m5798 v12528/m5821 v12855/m5847;v12292/m5778 v12521/m5798 v12521/m5821 v12849/m5\
    847;v12309/m5780 v12535/m5798 v12538/m5822 v12861/m5847;v12313/m5778 v12538/m5798 v12538/m582\
    1 v12868/m5847;v12528/m5782 v13011/m5804 v14654/m5827 v14773/m5851;v12549/m5782 v12972/m5805 v\
    14659/m5827 v14759/m5851"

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
      2;v09645 v10642 v12922 v13755;v09685 v10691 v12954 v13788;v09659 v10460 v12868 v13649;v0\
      9713 v10712 v13017 v13814;v09739 v10607 v12998 v13781;v09725 v10565 v12979 v13748;v0983\
      4 v11108 v13098 v13926;v09925 v11189 v13121 v13958;v09883 v11163 v13051 v13888;v09988 v1\
      1250 v13098 v14045;v10023 v11236 v13131 v14018;v10016 v11223 v13121 v13999;v09631 v1062\
      8 v13505 v13985;v09692 v10677 v13585 v14012;v09624 v10446 v13498 v13874;v09673 v10663 v1\
      3606 v14031;v09678 v10551 v13578 v13952;v09685 v10593 v13545 v13920;v12303 v12573 v1257\
      3 v12941;v12322 v12559 v12559 v12935;v12313 v12538 v12578 v12947;v12332 v12582 v12582 v1\
      2954;v12528 v13017 v14654 v14819;v12559 v12979 v14670 v14805"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v09645/m5768 v10642/m578\
    6 v12922/m5810 v13755/m5833;v09685/m5768 v10691/m5786 v12954/m5810 v13788/m5833;v09659/m5769 v\
    10460/m5786 v12868/m5810 v13649/m5834;v09713/m5768 v10712/m5786 v13017/m5810 v13814/m5834;v097\
    39/m5768 v10607/m5786 v12998/m5810 v13781/m5834;v09725/m5769 v10565/m5786 v12979/m5810 v13748/\
    m5834;v09834/m5772 v11108/m5789 v13098/m5813 v13926/m5837;v09925/m5772 v11189/m5789 v13121/m58\
    13 v13958/m5837;v09883/m5772 v11163/m5790 v13051/m5815 v13888/m5838;v09988/m5772 v11250/m5789 \
    v13098/m5815 v14045/m5837;v10023/m5772 v11236/m5789 v13131/m5815 v14018/m5837;v10016/m5772 v11\
    223/m5790 v13121/m5815 v13999/m5838;v09631/m5774 v10628/m5795 v13505/m5817 v13985/m5843;v09692\
    /m5775 v10677/m5795 v13585/m5817 v14012/m5843;v09624/m5775 v10446/m5795 v13498/m5818 v13874/m5\
    843;v09673/m5774 v10663/m5795 v13606/m5817 v14031/m5843;v09678/m5775 v10551/m5795 v13578/m581\
    8 v13952/m5843;v09685/m5775 v10593/m5795 v13545/m5818 v13920/m5843;v12303/m5777 v12573/m5798 v\
    12573/m5822 v12941/m5847;v12322/m5777 v12559/m5798 v12559/m5821 v12935/m5847;v12313/m5779 v125\
    38/m5801 v12578/m5822 v12947/m5847;v12332/m5779 v12582/m5799 v12582/m5822 v12954/m5847;v12528/\
    m5783 v13017/m5804 v14654/m5828 v14819/m5851;v12559/m5782 v12979/m5804 v14670/m5829 v14805/m58\
    51"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows016From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v02621;v02642;v02566;v02697;v02676;v02663;v027\
    20;v02644;v02589;v02741;v02754;v02681;v02626;v02702;v02571;v02647;v02665;v02681;v01908;v01855;\
    v01927;v01945;v02779;v02711"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v02621/m276;v02642/m276;v02566/m276;v02697/m276;v02676/m276;v02663/m27\
    6;v02720/m278;v02644/m278;v02589/m278;v02741/m278;v02754/m278;v02681/m824;v02626/m392;v02702/m\
    392;v02571/m392;v02647/m392;v02665/m391;v02681/m392;v01908/m281;v01855/m281;v01927/m281;v01945\
    /m281;v02779/m869;v02711/m870"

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
      \x3bv02239 v03055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v08313 v10030 \
      v10399 v13566;v08253 v09995 v10366 v13526;v08301 v09890 v10380 v13472;v08325 v10037 v103\
      47 v13573;v08260 v09841 v10392 v13585;v08320 v09932 v10300 v13491;v06396 v12566 v07861 v\
      12985;v06249 v12549 v07835 v12966;v06354 v12528 v07743 v12855;v06375 v12573 v07775 v1294\
      1;v06291 v12538 v07854 v12991;v06389 v12559 v07815 v12901;v06382 v09706 v10399 v13566;v0\
      6284 v09720 v10347 v13573;v06347 v09638 v10380 v13472;v06368 v09713 v10366 v13526;v0624\
      2 v09652 v10300 v13491;v06389 v09692 v10392 v13585;v04834 v07209 v07209 v11965;v04770 v0\
      7149 v07149 v11948;v04802 v07123 v07182 v11970;v04840 v07202 v07202 v11976;v05679 v0770\
      7 v10044 v13127;v05574 v07672 v09939 v13115"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v\
      01917/m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v0121\
      7/m256 v02165/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m2\
      90;v01351/m260 v02607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v\
      02882/m295;v02260/m263 v03000/m296;v02128/m264 v02903/m296;v08313/m5852 v10030/m5866 v10\
      399/m5885 v13566/m5906;v08253/m5852 v09995/m5866 v10366/m5885 v13526/m5906;v08301/m5852 \
      v09890/m5866 v10380/m5885 v13472/m5906;v08325/m5852 v10037/m5866 v10347/m5886 v13573/m59\
      06;v08260/m5853 v09841/m5866 v10392/m5886 v13585/m5906;v08320/m5852 v09932/m5866 v10300/\
      m5885 v13491/m5907;v06396/m5855 v12566/m5870 v07861/m5889 v12985/m5910;v06249/m5855 v125\
      49/m5870 v07835/m5889 v12966/m5910;v06354/m5855 v12528/m5870 v07743/m5889 v12855/m5910;v\
      06375/m5855 v12573/m5870 v07775/m5889 v12941/m5910;v06291/m5855 v12538/m5872 v07854/m589\
      0 v12991/m5911;v06389/m5855 v12559/m5871 v07815/m5890 v12901/m5911;v06382/m5858 v09706/m\
      5876 v10399/m5893 v13566/m5914;v06284/m5858 v09720/m5877 v10347/m5892 v13573/m5915;v0634\
      7/m5858 v09638/m5876 v10380/m5893 v13472/m5914;v06368/m5858 v09713/m5876 v10366/m5893 v1\
      3526/m5914;v06242/m5858 v09652/m5877 v10300/m5893 v13491/m5915;v06389/m5858 v09692/m587\
      7 v10392/m5892 v13585/m5914;v04834/m2737 v07209/m5880 v07209/m2746 v11965/m5918;v04770/m\
      2737 v07149/m5880 v07149/m2746 v11948/m5918;v04802/m2737 v07123/m5880 v07182/m5902 v1197\
      0/m5919;v04840/m2737 v07202/m5881 v07202/m5902 v11976/m5920;v05679/m5864 v07707/m5883 v1\
      0044/m5904 v13127/m5923;v05574/m5864 v07672/m5883 v09939/m5904 v13115/m5923"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows016From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v02642;v02718;v02587;v02752;v02739;v02676;v0264\
      4;v02623;v02568;v02678;v02699;v02665;v02702;v02775;v02610;v02757;v02699;v02754;v01855;v0\
      1839;v01874;v01892;v02711;v02635"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373/m14;\
    v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v00659/m25;v0063\
    8/m24;v02642/m276;v02718/m276;v02587/m276;v02752/m276;v02739/m276;v02676/m277;v02644/m278;v026\
    23/m278;v02568/m278;v02678/m278;v02699/m278;v02665/m278;v02702/m392;v02775/m391;v02610/m391;v0\
    2757/m392;v02699/m391;v02754/m391;v01855/m281;v01839/m281;v01874/m281;v01892/m281;v02711/m870;\
    v02635/m870"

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
      28 v03021;v02086 v02861;v02128 v02958;v02049 v02861;v08253 v09995 v10366 v13526;v08227 v\
      09981 v10354 v13519;v08246 v09876 v10359 v13465;v08267 v10002 v10319 v13538;v08234 v0982\
      7 v10359 v13552;v08260 v09918 v10288 v13484;v06249 v12549 v07835 v12966;v06207 v12545 v0\
      7822 v12960;v06228 v12521 v07730 v12849;v06235 v12559 v07762 v12935;v06214 v12521 v0782\
      8 v12972;v06242 v12556 v07794 v12894;v06284 v09720 v10347 v13573;v06256 v09706 v10307 v1\
      3566;v06270 v09652 v10340 v13491;v06277 v09725 v10319 v13538;v06214 v09638 v10281 v13472\
      \x3bv06291 v09678 v10326 v13578;v04770 v07149 v07149 v11948;v04751 v07129 v07129 v11943;\
      v04757 v07103 v07135 v11953;v04776 v07142 v07142 v11959;v05574 v07672 v09939 v13115;v055\
      39 v07648 v09904 v13105"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v08253/m5852 v09995/m5866 v10366/m5885 v13526/m5906;v08227/m58\
      52 v09981/m5866 v10354/m5885 v13519/m5906;v08246/m5852 v09876/m5866 v10359/m5885 v13465/\
      m5906;v08267/m5852 v10002/m5866 v10319/m5886 v13538/m5906;v08234/m5852 v09827/m5866 v103\
      59/m5886 v13552/m5906;v08260/m5852 v09918/m5866 v10288/m5885 v13484/m5907;v06249/m5855 v\
      12549/m5870 v07835/m5889 v12966/m5910;v06207/m5855 v12545/m5873 v07822/m5889 v12960/m591\
      0;v06228/m5855 v12521/m5870 v07730/m5889 v12849/m5910;v06235/m5855 v12559/m5870 v07762/m\
      5889 v12935/m5910;v06214/m5855 v12521/m5873 v07828/m5890 v12972/m5911;v06242/m5855 v1255\
      6/m5872 v07794/m5890 v12894/m5911;v06284/m5858 v09720/m5877 v10347/m5892 v13573/m5915;v0\
      6256/m5858 v09706/m5877 v10307/m5892 v13566/m5915;v06270/m5858 v09652/m5876 v10340/m589\
      2 v13491/m5914;v06277/m5858 v09725/m5877 v10319/m5892 v13538/m5914;v06214/m5858 v09638/m\
      5877 v10281/m5892 v13472/m5915;v06291/m5858 v09678/m5877 v10326/m5892 v13578/m5915;v0477\
      0/m2737 v07149/m5880 v07149/m2746 v11948/m5918;v04751/m2737 v07129/m5880 v07129/m2746 v1\
      1943/m5918;v04757/m2737 v07103/m5880 v07135/m5902 v11953/m5919;v04776/m2737 v07142/m588\
      1 v07142/m5902 v11959/m5920;v05574/m5864 v07672/m5883 v09939/m5904 v13115/m5923;v05539/m\
      5864 v07648/m5883 v09904/m5904 v13105/m5923"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows016From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218;v013\
    88 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;v02165 v02903;\
    v02181 v02979;v02065 v02882;v08284 v10016 v10406 v13592;v08239 v09988 v10366 v13559;v08279 v09\
    883 v10392 v13512;v08291 v10023 v10333 v13592;v08239 v09834 v10380 v13611;v08284 v09925 v1030\
    0 v13512;v06326 v12582 v07854 v12991;v06221 v12549 v07828 v12972;v06305 v12538 v07736 v12861;v\
    06312 v12578 v07768 v12947;v06263 v12528 v07848 v13011;v06319 v12559 v07808 v12915;v06319 v097\
    25 v10333 v13538;v06263 v09713 v10314 v13526;v06305 v09659 v10326 v13484;v06312 v09739 v10319 \
    v13533;v06221 v09645 v10281 v13465;v06326 v09685 v10340 v13545;v04822 v07182 v07182 v11970;v04\
    764 v07135 v07135 v11953;v04795 v07109 v07162 v11988;v04828 v07175 v07175 v12001;v05637 v0770\
    0 v09974 v13082;v05553 v07654 v09911 v13068"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m283;v0\
    1217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v02641/m291;\
    v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v02065/m263 v03034/m29\
    6;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m296;v08284/m5852 v10016/\
    m5866 v10406/m5885 v13592/m5906;v08239/m5852 v09988/m5866 v10366/m5886 v13559/m5906;v08279/m58\
    52 v09883/m5866 v10392/m5885 v13512/m5906;v08291/m5852 v10023/m5866 v10333/m5886 v13592/m5907;\
    v08239/m5853 v09834/m5866 v10380/m5886 v13611/m5907;v08284/m5853 v09925/m5866 v10300/m5886 v13\
    512/m5907;v06326/m5855 v12582/m5873 v07854/m5889 v12991/m5910;v06221/m5855 v12549/m5873 v07828\
    /m5889 v12972/m5910;v06305/m5855 v12538/m5871 v07736/m5889 v12861/m5910;v06312/m5855 v12578/m5\
    873 v07768/m5889 v12947/m5910;v06263/m5855 v12528/m5873 v07848/m5889 v13011/m5910;v06319/m585\
    5 v12559/m5872 v07808/m5890 v12915/m5911;v06319/m5858 v09725/m5876 v10333/m5893 v13538/m5915;v\
    06263/m5858 v09713/m5877 v10314/m5893 v13526/m5915;v06305/m5858 v09659/m5876 v10326/m5893 v134\
    84/m5914;v06312/m5858 v09739/m5877 v10319/m5893 v13533/m5915;v06221/m5858 v09645/m5877 v10281/\
    m5893 v13465/m5915;v06326/m5858 v09685/m5877 v10340/m5893 v13545/m5915;v04822/m2737 v07182/m58\
    80 v07182/m2746 v11970/m5918;v04764/m2737 v07135/m5880 v07135/m2746 v11953/m5918;v04795/m2737 \
    v07109/m5880 v07162/m2746 v11988/m5918;v04828/m2737 v07175/m5880 v07175/m2746 v12001/m5918;v05\
    637/m5864 v07700/m5883 v09974/m5904 v13082/m5923;v05553/m5864 v07654/m5883 v09911/m5904 v13068\
    /m5923"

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
      3000 v03480;v02958 v03422;v09904 v13105 v11170 v13933;v09813 v13068 v11089 v13901;v0986\
      2 v13041 v11128 v13846;v09939 v13115 v11183 v13946;v09918 v13075 v11189 v13958;v09932 v1\
      3111 v11176 v13939;v09666 v12929 v10684 v13769;v09624 v12887 v10635 v13729;v09631 v1284\
      3 v10453 v13642;v09699 v12941 v10600 v13776;v09678 v12947 v10698 v13795;v09692 v12935 v1\
      0558 v13741;v12545 v12960 v14678 v14858;v12521 v12972 v14659 v14862;v12521 v12849 v1465\
      9 v14759;v12549 v12966 v14659 v14862;v12556 v12894 v14681 v14837;v12559 v12935 v14670 v1\
      4805;v06137 v08761 v08761 v12062;v06081 v08670 v08670 v12030;v06143 v08768 v08782 v12072\
      \x3bv06156 v08796 v08796 v12079;v09706 v10719 v13566 v14006;v09638 v10649 v13472 v13978"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v09904/m5854 v13105/\
      m5867 v11170/m5887 v13933/m5908;v09813/m5854 v13068/m5867 v11089/m5887 v13901/m5908;v098\
      62/m5854 v13041/m5867 v11128/m5888 v13846/m5909;v09939/m5854 v13115/m5867 v11183/m5887 v\
      13946/m5908;v09918/m5854 v13075/m5869 v11189/m5888 v13958/m5909;v09932/m5854 v13111/m586\
      9 v11176/m5888 v13939/m5909;v09666/m5856 v12929/m5874 v10684/m5891 v13769/m5912;v09624/m\
      5856 v12887/m5874 v10635/m5891 v13729/m5912;v09631/m5857 v12843/m5874 v10453/m5891 v1364\
      2/m5912;v09699/m5856 v12941/m5874 v10600/m5891 v13776/m5912;v09678/m5856 v12947/m5874 v1\
      0698/m5891 v13795/m5912;v09692/m5856 v12935/m5874 v10558/m5891 v13741/m5913;v12545/m585\
      9 v12960/m5878 v14678/m5901 v14858/m5916;v12521/m5859 v12972/m5878 v14659/m5894 v14862/m\
      5916;v12521/m5862 v12849/m5878 v14659/m5901 v14759/m5916;v12549/m5862 v12966/m5878 v1465\
      9/m5900 v14862/m5917;v12556/m5859 v12894/m5878 v14681/m5896 v14837/m5916;v12559/m5862 v1\
      2935/m5878 v14670/m5896 v14805/m5916;v06137/m5863 v08761/m5882 v08761/m5903 v12062/m5921\
      \x3bv06081/m5863 v08670/m5882 v08670/m5903 v12030/m5921;v06143/m5863 v08768/m5882 v08782\
      /m5903 v12072/m5921;v06156/m5863 v08796/m5882 v08796/m5903 v12079/m5921;v09706/m5865 v10\
      719/m5884 v13566/m5905 v14006/m5924;v09638/m5865 v10649/m5884 v13472/m5905 v13978/m5924"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows016From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v09813 v13068 v11089 v13901;v09799 v13055 v11076 v13895;v09806 v13034 v11082 v13839;v09848 v\
    13082 v11102 v13914;v09827 v13089 v11108 v13926;v09841 v13075 v11095 v13907;v09624 v12887 v106\
    35 v13729;v09612 v12874 v10621 v13722;v09619 v12836 v10439 v13635;v09659 v12901 v10586 v13741;\
    v09638 v12908 v10649 v13762;v09652 v12894 v10544 v13736;v12521 v12972 v14659 v14862;v12516 v13\
    004 v14649 v14869;v12535 v12861 v14675 v14766;v12538 v12991 v14666 v14876;v12521 v12908 v1465\
    9 v14844;v12538 v12947 v14666 v14812;v06081 v08670 v08670 v12030;v06069 v08656 v08656 v12019;v\
    06087 v08677 v08691 v12042;v06100 v08705 v08705 v12056;v09638 v10649 v13472 v13978;v09612 v106\
    21 v13458 v13965"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v09813/m5854 v13068/m5867 v11089/m5887 v13901/m5908;v09799/m5854 v\
    13055/m5867 v11076/m5887 v13895/m5908;v09806/m5854 v13034/m5867 v11082/m5888 v13839/m5909;v098\
    48/m5854 v13082/m5867 v11102/m5887 v13914/m5908;v09827/m5854 v13089/m5869 v11108/m5888 v13926/\
    m5909;v09841/m5854 v13075/m5867 v11095/m5888 v13907/m5909;v09624/m5856 v12887/m5874 v10635/m58\
    91 v13729/m5912;v09612/m5856 v12874/m5874 v10621/m5891 v13722/m5912;v09619/m5856 v12836/m5874 \
    v10439/m5891 v13635/m5912;v09659/m5856 v12901/m5874 v10586/m5891 v13741/m5912;v09638/m5856 v12\
    908/m5874 v10649/m5891 v13762/m5912;v09652/m5856 v12894/m5874 v10544/m5891 v13736/m5912;v12521\
    /m5859 v12972/m5878 v14659/m5894 v14862/m5916;v12516/m5859 v13004/m5878 v14649/m5894 v14869/m5\
    916;v12535/m5859 v12861/m5878 v14675/m5897 v14766/m5916;v12538/m5860 v12991/m5878 v14666/m589\
    8 v14876/m5916;v12521/m5860 v12908/m5878 v14659/m5898 v14844/m5916;v12538/m5859 v12947/m5878 v\
    14666/m5894 v14812/m5916;v06081/m5863 v08670/m5882 v08670/m5903 v12030/m5921;v06069/m5863 v086\
    56/m5882 v08656/m5903 v12019/m5921;v06087/m5863 v08677/m5882 v08691/m5903 v12042/m5921;v06100/\
    m5863 v08705/m5882 v08705/m5903 v12056/m5921;v09638/m5865 v10649/m5884 v13472/m5905 v13978/m59\
    24;v09612/m5865 v10621/m5884 v13458/m5905 v13965/m5924"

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
    02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;v09911 v130\
    68 v11128 v13846;v09820 v13062 v11082 v13839;v09869 v13034 v11122 v13833;v09974 v13082 v11149 \
    v13867;v09953 v13094 v11163 v13888;v09967 v13075 v11142 v13860;v09673 v12887 v10663 v13675;v09\
    631 v12881 v10628 v13668;v09624 v12836 v10446 v13628;v09685 v12901 v10593 v13694;v09692 v1291\
    5 v10677 v13715;v09678 v12894 v10551 v13687;v12549 v12972 v14659 v14759;v12528 v13011 v14654 v\
    14773;v12538 v12861 v14666 v14741;v12582 v12991 v14675 v14766;v12559 v12915 v14670 v14745;v125\
    78 v12947 v14666 v14752;v06112 v08719 v08719 v12030;v06075 v08663 v08663 v12025;v06118 v08726 \
    v08740 v12049;v06131 v08754 v08754 v12056;v09713 v10712 v13526 v13978;v09645 v10642 v13465 v13\
    972"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v09911/m5854 v13068/m5868 v11128/m5887 v13846/m5908;v09820/m5854 v\
      13062/m5867 v11082/m5887 v13839/m5908;v09869/m5854 v13034/m5868 v11122/m5887 v13833/m590\
      8;v09974/m5854 v13082/m5868 v11149/m5887 v13867/m5908;v09953/m5854 v13094/m5869 v11163/m\
      5887 v13888/m5908;v09967/m5854 v13075/m5868 v11142/m5887 v13860/m5908;v09673/m5856 v1288\
      7/m5875 v10663/m5891 v13675/m5912;v09631/m5856 v12881/m5874 v10628/m5891 v13668/m5912;v0\
      9624/m5857 v12836/m5875 v10446/m5891 v13628/m5912;v09685/m5857 v12901/m5875 v10593/m589\
      1 v13694/m5912;v09692/m5857 v12915/m5875 v10677/m5891 v13715/m5912;v09678/m5857 v12894/m\
      5875 v10551/m5891 v13687/m5912;v12549/m5859 v12972/m5879 v14659/m5895 v14759/m5917;v1252\
      8/m5859 v13011/m5878 v14654/m5895 v14773/m5917;v12538/m5861 v12861/m5879 v14666/m5899 v1\
      4741/m5916;v12582/m5859 v12991/m5879 v14675/m5899 v14766/m5917;v12559/m5860 v12915/m587\
      8 v14670/m5899 v14745/m5917;v12578/m5859 v12947/m5879 v14666/m5896 v14752/m5917;v06112/m\
      5863 v08719/m5882 v08719/m5903 v12030/m5922;v06075/m5863 v08663/m5882 v08663/m5903 v1202\
      5/m5921;v06118/m5863 v08726/m5882 v08740/m5903 v12049/m5922;v06131/m5863 v08754/m5882 v0\
      8754/m5903 v12056/m5922;v09713/m5865 v10712/m5884 v13526/m5905 v13978/m5925;v09645/m586\
      5 v10642/m5884 v13465/m5905 v13972/m5924"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock026.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows024From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v0\
      3197;v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v09925 v1312\
      1 v11189 v13958;v09834 v13098 v11108 v13926;v09883 v13051 v11163 v13888;v10023 v13131 v1\
      1236 v14018;v09988 v13098 v11250 v14045;v10016 v13121 v11223 v13999;v09685 v12954 v1069\
      1 v13788;v09645 v12922 v10642 v13755;v09659 v12868 v10460 v13649;v09739 v12998 v10607 v1\
      3781;v09713 v13017 v10712 v13814;v09725 v12979 v10565 v13748;v12559 v12979 v14670 v14805\
      \x3bv12528 v13017 v14654 v14819;v12538 v12868 v14666 v14752;v12578 v12998 v14666 v14812;\
      v12549 v12922 v14659 v14794;v12582 v12954 v14675 v14801;v06150 v08775 v08775 v12067;v060\
      94 v08684 v08684 v12036;v06175 v08810 v08845 v12089;v06195 v08859 v08859 v12096;v09692 v\
      10677 v13585 v14012;v09631 v10628 v13505 v13985"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v09925/m5854 v1312\
    1/m5867 v11189/m5887 v13958/m5908;v09834/m5854 v13098/m5867 v11108/m5887 v13926/m5908;v09883/m\
    5854 v13051/m5869 v11163/m5888 v13888/m5909;v10023/m5854 v13131/m5869 v11236/m5887 v14018/m590\
    8;v09988/m5854 v13098/m5869 v11250/m5887 v14045/m5908;v10016/m5854 v13121/m5869 v11223/m5888 v\
    13999/m5909;v09685/m5856 v12954/m5874 v10691/m5891 v13788/m5912;v09645/m5856 v12922/m5874 v106\
    42/m5891 v13755/m5912;v09659/m5857 v12868/m5874 v10460/m5891 v13649/m5913;v09739/m5856 v12998/\
    m5874 v10607/m5891 v13781/m5913;v09713/m5856 v13017/m5874 v10712/m5891 v13814/m5913;v09725/m58\
    57 v12979/m5874 v10565/m5891 v13748/m5913;v12559/m5859 v12979/m5878 v14670/m5981 v14805/m5917;\
    v12528/m5860 v13017/m5878 v14654/m5980 v14819/m5917;v12538/m5862 v12868/m5878 v14666/m5981 v14\
    752/m5916;v12578/m5860 v12998/m5878 v14666/m5900 v14812/m5917;v12549/m5860 v12922/m5878 v14659\
    /m5980 v14794/m5917;v12582/m5860 v12954/m5878 v14675/m5981 v14801/m5916;v06150/m5863 v08775/m5\
    882 v08775/m5903 v12067/m5921;v06094/m5863 v08684/m5882 v08684/m5903 v12036/m5921;v06175/m586\
    3 v08810/m5882 v08845/m5903 v12089/m5921;v06195/m5863 v08859/m5882 v08859/m5903 v12096/m5921;v\
    09692/m5940 v10677/m5884 v13585/m5905 v14012/m5924;v09631/m5865 v10628/m5884 v13505/m5905 v139\
    85/m5924"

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
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v10276 v11196 v14678 v1485\
      8;v10293 v11216 v14659 v14862;v10293 v11135 v14659 v14759;v10281 v11209 v14659 v14862;v1\
      0288 v11095 v14670 v14805;v10300 v11176 v14681 v14837;v10373 v14649 v11243 v14869;v1029\
      3 v14659 v11216 v14862;v10387 v14654 v11156 v14773;v10359 v14654 v11108 v14819;v10326 v1\
      4666 v11236 v14876;v10392 v14670 v11189 v14851;v07781 v10530 v11170 v13933;v07801 v1057\
      2 v11183 v13946;v07723 v10425 v11128 v13846;v07755 v10537 v11089 v13901;v07794 v10544 v1\
      1176 v13939;v07815 v10558 v11189 v13958;v07275 v10044 v10044 v13127;v07257 v09939 v0993\
      9 v13115;v07233 v09848 v09974 v13082;v07286 v10023 v10023 v13131;v07841 v10719 v11230 v1\
      4006;v07801 v10572 v11183 v13946"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v10276/m5926 v11196/m5944 v14678/m5974 v1\
    4858/m5992;v10293/m5926 v11216/m5944 v14659/m5967 v14862/m5992;v10293/m5927 v11135/m5944 v1465\
    9/m5968 v14759/m5993;v10281/m5926 v11209/m5944 v14659/m5973 v14862/m5993;v10288/m5926 v11095/m\
    5944 v14670/m5972 v14805/m5993;v10300/m5927 v11176/m5944 v14681/m5972 v14837/m5993;v10373/m593\
    0 v14649/m5952 v11243/m5977 v14869/m5996;v10293/m5930 v14659/m5947 v11216/m5977 v14862/m5996;v\
    10387/m5930 v14654/m5947 v11156/m5977 v14773/m5997;v10359/m5930 v14654/m5952 v11108/m5977 v148\
    19/m5997;v10326/m5930 v14666/m5950 v11236/m5977 v14876/m5996;v10392/m5930 v14670/m5952 v11189/\
    m5977 v14851/m5997;v07781/m5934 v10530/m5958 v11170/m5982 v13933/m6000;v07801/m5934 v10572/m59\
    58 v11183/m5982 v13946/m6000;v07723/m5934 v10425/m5958 v11128/m5983 v13846/m6001;v07755/m5934 \
    v10537/m5958 v11089/m5982 v13901/m6000;v07794/m5934 v10544/m5958 v11176/m5983 v13939/m6001;v07\
    815/m5934 v10558/m5958 v11189/m5983 v13958/m6001;v07275/m5937 v10044/m5961 v10044/m5986 v13127\
    /m6005;v07257/m5937 v09939/m5961 v09939/m5986 v13115/m6005;v07233/m5937 v09848/m5961 v09974/m5\
    986 v13082/m6005;v07286/m5937 v10023/m5961 v10023/m5986 v13131/m6005;v07841/m5941 v10719/m596\
    4 v11230/m5989 v14006/m6007;v07801/m5941 v10572/m5964 v11183/m5989 v13946/m6007"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows024From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v10293 v11216 v14659 v14862;v10373 v11243 v14649 v\
    14869;v10387 v11156 v14654 v14773;v10326 v11236 v14666 v14876;v10359 v11108 v14654 v14819;v103\
    92 v11189 v14670 v14851;v10293 v14659 v11216 v14862;v10276 v14678 v11196 v14858;v10293 v14659 \
    v11135 v14759;v10288 v14670 v11095 v14805;v10281 v14659 v11209 v14862;v10300 v14681 v11176 v14\
    837;v07801 v10572 v11183 v13946;v07841 v10719 v11230 v14006;v07736 v10467 v11149 v13867;v0776\
    8 v10614 v11102 v13914;v07828 v10649 v11209 v13978;v07854 v10698 v11236 v14018;v07257 v09939 v\
    09939 v13115;v07246 v09904 v09904 v13105;v07226 v09813 v09911 v13068;v07269 v09925 v09925 v131\
    21;v07801 v10572 v11183 v13946;v07781 v10530 v11170 v13933"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v10293/m5926 v11216/m5944 v14659/m5967 v14862/m5992;v10373/m592\
    6 v11243/m5944 v14649/m5969 v14869/m5992;v10387/m5926 v11156/m5944 v14654/m5968 v14773/m5993;v\
    10326/m5926 v11236/m5944 v14666/m5969 v14876/m5992;v10359/m5926 v11108/m5944 v14654/m5971 v148\
    19/m5993;v10392/m5926 v11189/m5944 v14670/m5969 v14851/m5993;v10293/m5930 v14659/m5947 v11216/\
    m5977 v14862/m5996;v10276/m5930 v14678/m5947 v11196/m5977 v14858/m5996;v10293/m5931 v14659/m59\
    48 v11135/m5977 v14759/m5997;v10288/m5930 v14670/m5953 v11095/m5977 v14805/m5997;v10281/m5930 \
    v14659/m5954 v11209/m5977 v14862/m5997;v10300/m5931 v14681/m5949 v11176/m5977 v14837/m5997;v07\
    801/m5934 v10572/m5958 v11183/m5982 v13946/m6000;v07841/m5934 v10719/m5958 v11230/m5982 v14006\
    /m6000;v07736/m5934 v10467/m5958 v11149/m5983 v13867/m6001;v07768/m5934 v10614/m5958 v11102/m5\
    982 v13914/m6000;v07828/m5934 v10649/m5958 v11209/m5983 v13978/m6001;v07854/m5934 v10698/m595\
    8 v11236/m5983 v14018/m6001;v07257/m5937 v09939/m5961 v09939/m5986 v13115/m6005;v07246/m5937 v\
    09904/m5961 v09904/m5986 v13105/m6005;v07226/m5937 v09813/m5961 v09911/m5986 v13068/m6005;v072\
    69/m5937 v09925/m5961 v09925/m5986 v13121/m6005;v07801/m5941 v10572/m5964 v11183/m5989 v13946/\
    m6007;v07781/m5941 v10530/m5964 v11170/m5989 v13933/m6007"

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
      6 v03582;v03126 v03561;v03176 v03582;v10281 v11203 v14659 v14759;v10340 v11223 v14675 v1\
      4766;v10326 v11142 v14666 v14741;v10314 v11209 v14654 v14773;v10319 v11095 v14666 v14752\
      \x3bv10333 v11176 v14670 v14745;v10380 v14659 v11250 v14844;v10300 v14681 v11223 v14837;\
      v10392 v14670 v11163 v14745;v10366 v14659 v11108 v14794;v10333 v14670 v11236 v14851;v104\
      06 v14681 v11189 v14833;v07788 v10481 v11128 v13846;v07808 v10523 v11149 v13867;v07723 v\
      10418 v11122 v13833;v07755 v10488 v11082 v13839;v07794 v10495 v11142 v13860;v07815 v1050\
      9 v11163 v13888;v07281 v10037 v10037 v13115;v07263 v09932 v09932 v13111;v07233 v09841 v0\
      9967 v13075;v07286 v10016 v10016 v13121;v07848 v10712 v11209 v13978;v07808 v10565 v1117\
      6 v13939"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v03616/\
    m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176/m368 v0358\
    2/m407;v10281/m5927 v11203/m5944 v14659/m5974 v14759/m5992;v10340/m5927 v11223/m5945 v14675/m5\
    974 v14766/m5992;v10326/m5927 v11142/m5944 v14666/m5970 v14741/m5992;v10314/m5926 v11209/m594\
    5 v14654/m5974 v14773/m5992;v10319/m5927 v11095/m5945 v14666/m5972 v14752/m5992;v10333/m5927 v\
    11176/m5945 v14670/m5974 v14745/m5992;v10380/m5930 v14659/m5952 v11250/m5977 v14844/m5996;v103\
    00/m5930 v14681/m5953 v11223/m5977 v14837/m5996;v10392/m5931 v14670/m5948 v11163/m5977 v14745/\
    m5997;v10366/m5930 v14659/m5953 v11108/m5978 v14794/m5997;v10333/m5930 v14670/m5950 v11236/m59\
    78 v14851/m5996;v10406/m5930 v14681/m5950 v11189/m5978 v14833/m5996;v07788/m5934 v10481/m5958 \
    v11128/m5982 v13846/m6000;v07808/m5935 v10523/m5958 v11149/m5982 v13867/m6000;v07723/m5935 v10\
    418/m5958 v11122/m5982 v13833/m6000;v07755/m5935 v10488/m5958 v11082/m5982 v13839/m6000;v07794\
    /m5935 v10495/m5958 v11142/m5982 v13860/m6000;v07815/m5935 v10509/m5958 v11163/m5982 v13888/m6\
    000;v07281/m5937 v10037/m5961 v10037/m5986 v13115/m6004;v07263/m5937 v09932/m5961 v09932/m598\
    6 v13111/m6005;v07233/m5938 v09841/m5961 v09967/m5986 v13075/m6005;v07286/m5938 v10016/m5961 v\
    10016/m5986 v13121/m6004;v07848/m5941 v10712/m5964 v11209/m5989 v13978/m6007;v07808/m5941 v105\
    65/m5964 v11176/m5989 v13939/m6007"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows024From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v03176 v03\
    582;v03126 v03561;v10300 v11223 v14681 v14837;v10380 v11250 v14659 v14844;v10392 v11163 v1467\
    0 v14745;v10333 v11236 v14670 v14851;v10366 v11108 v14659 v14794;v10406 v11189 v14681 v14833;v\
    10340 v14675 v11223 v14766;v10281 v14659 v11203 v14759;v10326 v14666 v11142 v14741;v10319 v146\
    66 v11095 v14752;v10314 v14654 v11209 v14773;v10333 v14670 v11176 v14745;v07808 v10565 v11176 \
    v13939;v07848 v10712 v11209 v13978;v07736 v10460 v11142 v13860;v07768 v10607 v11095 v13907;v07\
    828 v10642 v11203 v13972;v07854 v10691 v11223 v13999;v07263 v09897 v09897 v13047;v07252 v0986\
    2 v09862 v13041;v07226 v09806 v09869 v13034;v07269 v09883 v09883 v13051;v07808 v10523 v11149 v\
    13867;v07788 v10481 v11128 v13846"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v\
      03616/m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v1030\
      0/m5926 v11223/m5944 v14681/m5973 v14837/m5992;v10380/m5926 v11250/m5944 v14659/m5969 v1\
      4844/m5992;v10392/m5927 v11163/m5944 v14670/m5970 v14745/m5993;v10333/m5926 v11236/m594\
      5 v14670/m5973 v14851/m5992;v10366/m5926 v11108/m5945 v14659/m5971 v14794/m5993;v10406/m\
      5926 v11189/m5945 v14681/m5970 v14833/m5992;v10340/m5931 v14675/m5952 v11223/m5978 v1476\
      6/m5996;v10281/m5931 v14659/m5955 v11203/m5977 v14759/m5996;v10326/m5931 v14666/m5951 v1\
      1142/m5977 v14741/m5996;v10319/m5931 v14666/m5955 v11095/m5978 v14752/m5996;v10314/m593\
      0 v14654/m5954 v11209/m5978 v14773/m5996;v10333/m5931 v14670/m5955 v11176/m5978 v14745/m\
      5996;v07808/m5934 v10565/m5958 v11176/m5982 v13939/m6000;v07848/m5934 v10712/m5958 v1120\
      9/m5982 v13978/m6000;v07736/m5935 v10460/m5958 v11142/m5983 v13860/m6001;v07768/m5935 v1\
      0607/m5958 v11095/m5982 v13907/m6000;v07828/m5935 v10642/m5958 v11203/m5982 v13972/m6000\
      \x3bv07854/m5935 v10691/m5958 v11223/m5982 v13999/m6000;v07263/m5938 v09897/m5961 v09897\
      /m5986 v13047/m6005;v07252/m5937 v09862/m5961 v09862/m5986 v13041/m6005;v07226/m5938 v09\
      806/m5961 v09869/m5986 v13034/m6005;v07269/m5938 v09883/m5961 v09883/m5986 v13051/m6005;\
      v07808/m5942 v10523/m5964 v11149/m5989 v13867/m6007;v07788/m5941 v10481/m5964 v11128/m59\
      89 v13846/m6007"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03536 v03718;v03548 v03665;v03561 v03730;v035\
      82 v03746;v13458 v13965 v14826 v15069;v13498 v13992 v14787 v15076;v13479 v13853 v14734 v\
      15050;v13472 v13978 v14844 v15095;v13484 v13907 v14851 v15088;v13491 v13939 v14837 v1508\
      3;v13599 v14780 v14038 v15102;v13498 v14787 v13992 v15076;v13505 v14727 v13881 v15057;v1\
      3552 v14819 v13926 v15109;v13578 v14812 v14018 v15114;v13585 v14805 v13958 v15088;v1287\
      4 v13722 v14826 v15069;v12908 v13762 v14844 v15095;v12836 v13635 v14734 v15050;v12887 v1\
      3729 v14787 v15076;v12894 v13736 v14837 v15083;v12901 v13741 v14851 v15088;v12434 v1273\
      5 v12735 v13344;v12395 v12703 v12703 v13325;v12365 v12639 v12728 v13350;v12417 v12742 v1\
      2742 v13357;v13004 v13821 v14869 v15121;v12908 v13762 v14844 v15095"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 \
      v03665/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v13458/m5928 v13965/m5946 v1\
      4826/m5975 v15069/m5994;v13498/m5928 v13992/m5946 v14787/m5975 v15076/m5994;v13479/m592\
      9 v13853/m5946 v14734/m5975 v15050/m5994;v13472/m5928 v13978/m5946 v14844/m5975 v15095/m\
      5994;v13484/m5928 v13907/m5946 v14851/m5975 v15088/m5994;v13491/m5928 v13939/m5946 v1483\
      7/m5975 v15083/m5994;v13599/m5932 v14780/m5956 v14038/m5979 v15102/m5998;v13498/m5932 v1\
      4787/m5956 v13992/m5979 v15076/m5998;v13505/m5933 v14727/m5956 v13881/m5979 v15057/m5998\
      \x3bv13552/m5933 v14819/m5956 v13926/m5979 v15109/m5998;v13578/m5932 v14812/m5956 v14018\
      /m5979 v15114/m5998;v13585/m5933 v14805/m5956 v13958/m5979 v15088/m5999;v12874/m5936 v13\
      722/m5960 v14826/m5985 v15069/m6003;v12908/m5936 v13762/m5960 v14844/m5985 v15095/m6003;\
      v12836/m5936 v13635/m5960 v14734/m5985 v15050/m6003;v12887/m5936 v13729/m5960 v14787/m59\
      85 v15076/m6003;v12894/m5936 v13736/m5960 v14837/m5985 v15083/m6003;v12901/m5936 v13741/\
      m5960 v14851/m5985 v15088/m6003;v12434/m5939 v12735/m5962 v12735/m5987 v13344/m6006;v123\
      95/m5939 v12703/m5963 v12703/m5988 v13325/m6006;v12365/m5939 v12639/m5963 v12728/m5988 v\
      13350/m6006;v12417/m5939 v12742/m5962 v12742/m5987 v13357/m6006;v13004/m5943 v13821/m596\
      6 v14869/m5991 v15121/m6009;v12908/m5943 v13762/m5966 v14844/m5991 v15095/m6009"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows024From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v13498 v\
    13992 v14787 v15076;v13599 v14038 v14780 v15102;v13505 v13881 v14727 v15057;v13578 v14018 v148\
    12 v15114;v13552 v13926 v14819 v15109;v13585 v13958 v14805 v15088;v13498 v14787 v13992 v15076;\
    v13458 v14826 v13965 v15069;v13479 v14734 v13853 v15050;v13484 v14851 v13907 v15088;v13472 v14\
    844 v13978 v15095;v13491 v14837 v13939 v15083;v12908 v13762 v14844 v15095;v13004 v13821 v1486\
    9 v15121;v12861 v13656 v14766 v15064;v12947 v13795 v14812 v15114;v12972 v13762 v14862 v15095;v\
    12991 v13795 v14876 v15114;v12395 v12703 v12703 v13325;v12372 v12671 v12671 v13319;v12341 v126\
    00 v12678 v13331;v12383 v12689 v12689 v13338;v12908 v13762 v14844 v15095;v12874 v13722 v14826 \
    v15069"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m372 v037\
    46/m411;v03561/m372 v03730/m411;v13498/m5928 v13992/m5946 v14787/m5975 v15076/m5994;v13599/m59\
    28 v14038/m5946 v14780/m5975 v15102/m5994;v13505/m5929 v13881/m5946 v14727/m5975 v15057/m5994;\
    v13578/m5928 v14018/m5946 v14812/m5975 v15114/m5994;v13552/m5929 v13926/m5946 v14819/m5975 v15\
    109/m5994;v13585/m5929 v13958/m5946 v14805/m5975 v15088/m5995;v13498/m5932 v14787/m5956 v13992\
    /m5979 v15076/m5998;v13458/m5932 v14826/m5956 v13965/m5979 v15069/m5998;v13479/m5932 v14734/m5\
    956 v13853/m5979 v15050/m5998;v13484/m5932 v14851/m5956 v13907/m5979 v15088/m5998;v13472/m593\
    2 v14844/m5956 v13978/m5979 v15095/m5998;v13491/m5932 v14837/m5956 v13939/m5979 v15083/m5998;v\
    12908/m5936 v13762/m5960 v14844/m5985 v15095/m6003;v13004/m5936 v13821/m5960 v14869/m5985 v151\
    21/m6003;v12861/m5936 v13656/m5960 v14766/m5985 v15064/m6003;v12947/m5936 v13795/m5960 v14812/\
    m5985 v15114/m6003;v12972/m5936 v13762/m5959 v14862/m5985 v15095/m6002;v12991/m5936 v13795/m59\
    59 v14876/m5985 v15114/m6002;v12395/m5939 v12703/m5963 v12703/m5988 v13325/m6006;v12372/m5939 \
    v12671/m5963 v12671/m5988 v13319/m6006;v12341/m5939 v12600/m5963 v12678/m5988 v13331/m6006;v12\
    383/m5939 v12689/m5963 v12689/m5988 v13338/m6006;v12908/m5943 v13762/m5966 v14844/m5991 v15095\
    /m6009;v12874/m5943 v13722/m5966 v14826/m5991 v15069/m6009"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v13505 v13985 v14702 \
    v14920;v13606 v14031 v14695 v14927;v13498 v13874 v14688 v14913;v13585 v14012 v14713 v14948;v13\
    545 v13920 v14713 v14941;v13578 v13952 v14709 v14934;v13606 v14695 v14031 v14927;v13505 v1470\
    2 v13985 v14920;v13498 v14688 v13874 v14913;v13545 v14713 v13920 v14941;v13585 v14713 v14012 v\
    14948;v13578 v14709 v13952 v14934;v12922 v13755 v14794 v14995;v13017 v13814 v14819 v15009;v128\
    68 v13649 v14752 v14974;v12954 v13788 v14801 v15002;v12979 v13748 v14805 v14981;v12998 v13781 \
    v14812 v14988;v12428 v12621 v12621 v13170;v12389 v12614 v12614 v13164;v12359 v12628 v12632 v13\
    176;v12412 v12639 v12639 v13183;v13017 v13814 v14819 v15009;v12922 v13755 v14794 v14995"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m374 v03\
    686/m410;v13505/m5928 v13985/m5946 v14702/m5975 v14920/m5994;v13606/m5929 v14031/m5946 v14695/\
    m5975 v14927/m5994;v13498/m5929 v13874/m5946 v14688/m5975 v14913/m5994;v13585/m5928 v14012/m59\
    46 v14713/m5975 v14948/m5994;v13545/m5929 v13920/m5946 v14713/m5976 v14941/m5994;v13578/m5929 \
    v13952/m5946 v14709/m5975 v14934/m5994;v13606/m5932 v14695/m5956 v14031/m5979 v14927/m5998;v13\
    505/m5932 v14702/m5956 v13985/m5979 v14920/m5998;v13498/m5933 v14688/m5956 v13874/m5979 v14913\
    /m5998;v13545/m5933 v14713/m5957 v13920/m5979 v14941/m5998;v13585/m5932 v14713/m5956 v14012/m5\
    979 v14948/m5998;v13578/m5933 v14709/m5957 v13952/m5979 v14934/m5998;v12922/m5936 v13755/m596\
    0 v14794/m5984 v14995/m6002;v13017/m5936 v13814/m5959 v14819/m5984 v15009/m6002;v12868/m5936 v\
    13649/m5959 v14752/m5985 v14974/m6002;v12954/m5936 v13788/m5960 v14801/m5985 v15002/m6002;v129\
    79/m5936 v13748/m5959 v14805/m5984 v14981/m6002;v12998/m5936 v13781/m5959 v14812/m5984 v14988/\
    m6002;v12428/m5939 v12621/m5962 v12621/m5987 v13170/m6006;v12389/m5939 v12614/m5962 v12614/m59\
    87 v13164/m6006;v12359/m5939 v12628/m5962 v12632/m5987 v13176/m6006;v12412/m5939 v12639/m5962 \
    v12639/m5987 v13183/m6006;v13017/m5943 v13814/m5965 v14819/m5990 v15009/m6008;v12922/m5943 v13\
    755/m5966 v14794/m5990 v14995/m6008"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows032From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v13465 v13972 v14794 v14995;v\
      13545 v13999 v14801 v15002;v13484 v13860 v14752 v14974;v13526 v13978 v14819 v15009;v1353\
      3 v13907 v14812 v14988;v13538 v13939 v14805 v14981;v13611 v14794 v14045 v15033;v13512 v1\
      4833 v13999 v15026;v13512 v14745 v13888 v15021;v13559 v14844 v13926 v15033;v13592 v1485\
      1 v14018 v15040;v13592 v14837 v13958 v15026;v12881 v13668 v14702 v14920;v12915 v13715 v1\
      4713 v14948;v12836 v13628 v14688 v14913;v12887 v13675 v14695 v14927;v12894 v13687 v1470\
      9 v14934;v12901 v13694 v14713 v14941;v12440 v12717 v12717 v13300;v12401 v12696 v12696 v1\
      3294;v12365 v12632 v12724 v13306;v12417 v12728 v12728 v13313;v13011 v13814 v14773 v15009\
      \x3bv12915 v13748 v14745 v14981"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v13465/m5928 v\
    13972/m5946 v14794/m5976 v14995/m5995;v13545/m5928 v13999/m6013 v14801/m5975 v15002/m5995;v134\
    84/m5929 v13860/m5946 v14752/m5975 v14974/m5995;v13526/m5928 v13978/m6013 v14819/m5976 v15009/\
    m5995;v13533/m5929 v13907/m6013 v14812/m5976 v14988/m5995;v13538/m5928 v13939/m6013 v14805/m59\
    76 v14981/m5995;v13611/m5932 v14794/m5956 v14045/m5979 v15033/m5998;v13512/m5932 v14833/m5957 \
    v13999/m5979 v15026/m5998;v13512/m5933 v14745/m5956 v13888/m5979 v15021/m5998;v13559/m5933 v14\
    844/m5957 v13926/m6014 v15033/m5999;v13592/m5932 v14851/m5957 v14018/m6014 v15040/m5998;v13592\
    /m5933 v14837/m5957 v13958/m6014 v15026/m5999;v12881/m5936 v13668/m5960 v14702/m5985 v14920/m6\
    003;v12915/m6010 v13715/m5960 v14713/m5985 v14948/m6003;v12836/m6010 v13628/m5960 v14688/m598\
    5 v14913/m6003;v12887/m6010 v13675/m5960 v14695/m5985 v14927/m6003;v12894/m6010 v13687/m5960 v\
    14709/m5985 v14934/m6003;v12901/m6010 v13694/m5960 v14713/m5984 v14941/m6003;v12440/m5939 v127\
    17/m5962 v12717/m5987 v13300/m6006;v12401/m5939 v12696/m5963 v12696/m5988 v13294/m6006;v12365/\
    m6011 v12632/m5963 v12724/m5987 v13306/m6006;v12417/m6011 v12728/m5962 v12728/m5987 v13313/m60\
    06;v13011/m5943 v13814/m5966 v14773/m5990 v15009/m6009;v12915/m5943 v13748/m5966 v14745/m5990 \
    v14981/m6009"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v13512 v13999 v14833 v15026;v13611 v14045 v1479\
    4 v15033;v13512 v13888 v14745 v15021;v13592 v14018 v14851 v15040;v13559 v13926 v14844 v15033;v\
    13592 v13958 v14837 v15026;v13545 v14801 v13999 v15002;v13465 v14794 v13972 v14995;v13484 v147\
    52 v13860 v14974;v13533 v14812 v13907 v14988;v13526 v14819 v13978 v15009;v13538 v14805 v13939 \
    v14981;v12915 v13748 v14745 v14981;v13011 v13814 v14773 v15009;v12861 v13649 v14741 v14974;v12\
    947 v13781 v14752 v14988;v12972 v13755 v14759 v14995;v12991 v13788 v14766 v15002;v12401 v1266\
    4 v12664 v13214;v12378 v12650 v12650 v13208;v12341 v12593 v12657 v13220;v12383 v12664 v12664 v\
    13227;v12915 v13715 v14713 v14948;v12881 v13668 v14702 v14920"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v13512/m5928 v13999/m5946 v14833\
      /m5975 v15026/m5994;v13611/m5928 v14045/m5946 v14794/m5975 v15033/m5994;v13512/m5929 v13\
      888/m5946 v14745/m5975 v15021/m5994;v13592/m5928 v14018/m6013 v14851/m5976 v15040/m5994;\
      v13559/m5929 v13926/m6013 v14844/m5976 v15033/m5995;v13592/m5929 v13958/m6013 v14837/m59\
      76 v15026/m5995;v13545/m5932 v14801/m5957 v13999/m6014 v15002/m5999;v13465/m5932 v14794/\
      m5957 v13972/m5979 v14995/m5999;v13484/m5933 v14752/m5956 v13860/m5979 v14974/m5999;v135\
      33/m5932 v14812/m5957 v13907/m6014 v14988/m5999;v13526/m5932 v14819/m5957 v13978/m6014 v\
      15009/m5999;v13538/m5932 v14805/m5957 v13939/m6014 v14981/m5999;v12915/m5936 v13748/m596\
      0 v14745/m5984 v14981/m6003;v13011/m5936 v13814/m5960 v14773/m5984 v15009/m6003;v12861/m\
      6010 v13649/m5960 v14741/m5985 v14974/m6003;v12947/m6010 v13781/m5960 v14752/m5984 v1498\
      8/m6003;v12972/m6010 v13755/m5959 v14759/m5984 v14995/m6003;v12991/m6010 v13788/m5959 v1\
      4766/m5984 v15002/m6003;v12401/m6011 v12664/m5962 v12664/m5987 v13214/m6006;v12378/m593\
      9 v12650/m5963 v12650/m5988 v13208/m6006;v12341/m6011 v12593/m5963 v12657/m5988 v13220/m\
      6006;v12383/m6011 v12664/m5963 v12664/m5988 v13227/m6006;v12915/m6012 v13715/m5966 v1471\
      3/m5991 v14948/m6009;v12881/m5943 v13668/m5966 v14702/m5991 v14920/m6009"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block026.Rows032From000

open EN.Certificate.ReplayGluingRows.Block026



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v31376 v31731 v33556 v33712 v33556 v33712 v36409 v36447 v409\
    71 v45116 v41576 v45234 v41576 v45234 v42931 v45763;v31381 v31737 v33562 v33718 v33562 v33718 \
    v36411 v36449 v40956 v45117 v41549 v45235 v41549 v45235 v42917 v45764;v31378 v31734 v33559 v33\
    715 v33522 v33678 v36391 v36429 v40963 v45110 v41569 v45227 v41560 v45177 v42924 v45742;v3137\
    7 v31732 v33557 v33713 v33558 v33714 v36410 v36448 v40974 v45121 v41570 v45238 v41579 v45240 v\
    42934 v45765;v31379 v31735 v33560 v33716 v33532 v33688 v36398 v36436 v40975 v45119 v41581 v452\
    37 v41580 v45219 v42935 v45759;v31380 v31736 v33561 v33717 v33549 v33705 v36405 v36443 v40973 \
    v45118 v41577 v45236 v41578 v45210 v42933 v45752;v37043 v37288 v37121 v37422 v41135 v41236 v42\
    130 v42208 v37310 v41582 v37436 v41631 v41249 v45420 v42217 v46213;v37047 v37292 v37123 v3742\
    6 v41137 v41238 v42131 v42210 v37292 v41584 v37426 v41633 v41238 v45421 v42210 v46214;v37049 v\
    37291 v37113 v37425 v41138 v41237 v42098 v42209 v37258 v41566 v37403 v41615 v41231 v45410 v421\
    54 v46202;v37038 v37289 v37105 v37423 v41139 v41242 v42120 v42211 v37277 v41556 v37414 v41605 \
    v41251 v45430 v42184 v46223;v37048 v37294 v37124 v37428 v41127 v41221 v42127 v42203 v37303 v41\
    585 v37431 v41634 v41252 v45425 v42219 v46221;v37050 v37293 v37119 v37427 v41128 v41212 v4211\
    3 v42190 v37285 v41580 v37420 v41629 v41250 v45424 v42175 v46219;v28543 v29214 v30008 v30124 v\
    33343 v33490 v36271 v36336 v40971 v41576 v41209 v41707 v45116 v45234 v45793 v45873;v28551 v292\
    23 v30013 v30129 v33352 v33496 v36275 v36338 v40974 v41579 v41218 v41712 v45121 v45240 v45798 \
    v45874;v28534 v29204 v29990 v30118 v33337 v33445 v36268 v36322 v40963 v41560 v41199 v41701 v45\
    110 v45177 v45776 v45829;v28544 v29215 v30000 v30125 v33345 v33492 v36272 v36337 v40956 v4154\
    9 v41188 v41694 v45117 v45235 v45783 v45875;v28549 v29221 v30012 v30127 v33346 v33466 v36273 v\
    36327 v40973 v41578 v41217 v41711 v45118 v45210 v45797 v45849;v28550 v29222 v30014 v30128 v333\
    48 v33483 v36274 v36332 v40975 v41580 v41215 v41709 v45119 v45219 v45788 v45840;v32070 v32244 \
    v32244 v32450 v32627 v37089 v39168 v40952 v32627 v39168 v37089 v40952 v32889 v39493 v39493 v44\
    382;v32059 v32248 v32248 v32453 v32616 v37070 v39155 v40947 v32616 v39155 v37070 v40947 v3288\
    0 v39480 v39480 v44377;v32073 v32246 v32247 v32452 v32628 v37060 v39171 v40941 v32629 v39169 v\
    37084 v40951 v32890 v39494 v39496 v44385;v32074 v32249 v32249 v32454 v32631 v37082 v39173 v409\
    50 v32631 v39173 v37082 v40950 v32892 v39498 v39498 v44386;v32597 v33206 v33419 v33719 v37248 \
    v37391 v41261 v41352 v41125 v42126 v41907 v42258 v41261 v42222 v46393 v46507;v32604 v33210 v33\
    423 v33723 v37238 v37377 v41256 v41347 v41129 v42128 v41912 v42264 v41241 v42212 v46392 v46506"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v31376/m6015 v31731/m6025 v33556/m6031 v33712/m6038 v33\
      556/m6044 v33712/m6055 v36409/m6061 v36447/m6073 v40971/m6084 v45116/m6092 v41576/m6104 \
      v45234/m6117 v41576/m6125 v45234/m6136 v42931/m6142 v45763/m6155;v31381/m6015 v31737/m60\
      25 v33562/m6031 v33718/m6038 v33562/m6044 v33718/m6055 v36411/m6061 v36449/m6073 v40956/\
      m6084 v45117/m6092 v41549/m6104 v45235/m6117 v41549/m6125 v45235/m6136 v42917/m6142 v457\
      64/m6155;v31378/m6016 v31734/m6026 v33559/m6031 v33715/m6038 v33522/m6044 v33678/m6055 v\
      36391/m6063 v36429/m6075 v40963/m6084 v45110/m6093 v41569/m6104 v45227/m6117 v41560/m612\
      5 v45177/m6136 v42924/m6144 v45742/m6157;v31377/m6015 v31732/m6025 v33557/m6031 v33713/m\
      6038 v33558/m6044 v33714/m6055 v36410/m6062 v36448/m6074 v40974/m6083 v45121/m6092 v4157\
      0/m6105 v45238/m6117 v41579/m6125 v45240/m6136 v42934/m6143 v45765/m6156;v31379/m6016 v3\
      1735/m6026 v33560/m6031 v33716/m6038 v33532/m6044 v33688/m6055 v36398/m6063 v36436/m607\
      5 v40975/m6084 v45119/m6093 v41581/m6104 v45237/m6117 v41580/m6125 v45219/m6136 v42935/m\
      6144 v45759/m6157;v31380/m6016 v31736/m6026 v33561/m6031 v33717/m6038 v33549/m6044 v3370\
      5/m6055 v36405/m6064 v36443/m6076 v40973/m6083 v45118/m6093 v41577/m6104 v45236/m6117 v4\
      1578/m6125 v45210/m6136 v42933/m6145 v45752/m6158;v37043/m6017 v37288/m6027 v37121/m603\
      2 v37422/m6039 v41135/m6045 v41236/m6056 v42130/m6065 v42208/m6077 v37310/m6085 v41582/m\
      6097 v37436/m6106 v41631/m6118 v41249/m6127 v45420/m6137 v42217/m6146 v46213/m6159;v3704\
      7/m6017 v37292/m6027 v37123/m6033 v37426/m6039 v41137/m6045 v41238/m6056 v42131/m6066 v4\
      2210/m6077 v37292/m6085 v41584/m6097 v37426/m6106 v41633/m6118 v41238/m6127 v45421/m613\
      8 v42210/m6146 v46214/m6159;v37049/m6017 v37291/m6027 v37113/m6033 v37425/m6039 v41138/m\
      6045 v41237/m6056 v42098/m6066 v42209/m6077 v37258/m6085 v41566/m6098 v37403/m6106 v4161\
      5/m6119 v41231/m6127 v45410/m6138 v42154/m6146 v46202/m6160;v37038/m6017 v37289/m6027 v3\
      7105/m6033 v37423/m6039 v41139/m6045 v41242/m6056 v42120/m6066 v42211/m6077 v37277/m608\
      5 v41556/m6098 v37414/m6107 v41605/m6119 v41251/m6127 v45430/m6137 v42184/m6146 v46223/m\
      6159;v37048/m6017 v37294/m6027 v37124/m6032 v37428/m6039 v41127/m6045 v41221/m6056 v4212\
      7/m6065 v42203/m6077 v37303/m6085 v41585/m6097 v37431/m6106 v41634/m6118 v41252/m6127 v4\
      5425/m6137 v42219/m6146 v46221/m6159;v37050/m6017 v37293/m6027 v37119/m6033 v37427/m603\
      9 v41128/m6046 v41212/m6056 v42113/m6066 v42190/m6077 v37285/m6085 v41580/m6098 v37420/m\
      6106 v41629/m6119 v41250/m6127 v45424/m6137 v42175/m6146 v46219/m6159;v28543/m6021 v2921\
      4/m6028 v30008/m6035 v30124/m6041 v33343/m6050 v33490/m6057 v36271/m6069 v36336/m6078 v4\
      0971/m6087 v41576/m6100 v41209/m6108 v41707/m6120 v45116/m6132 v45234/m6139 v45793/m614\
      9 v45873/m6161;v28551/m6021 v29223/m6028 v30013/m6035 v30129/m6041 v33352/m6050 v33496/m\
      6057 v36275/m6069 v36338/m6078 v40974/m6086 v41579/m6100 v41218/m6108 v41712/m6120 v4512\
      1/m6132 v45240/m6139 v45798/m6149 v45874/m6161;v28534/m6021 v29204/m6028 v29990/m6035 v3\
      0118/m6041 v33337/m6050 v33445/m6057 v36268/m6069 v36322/m6078 v40963/m6087 v41560/m610\
      0 v41199/m6108 v41701/m6120 v45110/m6133 v45177/m6139 v45776/m6149 v45829/m6161;v28544/m\
      6021 v29215/m6028 v30000/m6035 v30125/m6041 v33345/m6050 v33492/m6057 v36272/m6070 v3633\
      7/m6079 v40956/m6087 v41549/m6100 v41188/m6108 v41694/m6120 v45117/m6132 v45235/m6139 v4\
      5783/m6150 v45875/m6162;v28549/m6021 v29221/m6028 v30012/m6035 v30127/m6041 v33346/m605\
      0 v33466/m6057 v36273/m6069 v36327/m6078 v40973/m6086 v41578/m6100 v41217/m6108 v41711/m\
      6120 v45118/m6131 v45210/m6139 v45797/m6149 v45849/m6161;v28550/m6021 v29222/m6028 v3001\
      4/m6035 v30128/m6041 v33348/m6050 v33483/m6057 v36274/m6070 v36332/m6079 v40975/m6087 v4\
      1580/m6100 v41215/m6108 v41709/m6120 v45119/m6133 v45219/m6139 v45788/m6148 v45840/m6162\
      \x3bv32070/m6022 v32244/m6029 v32244/m6036 v32450/m6042 v32627/m6051 v37089/m6058 v39168\
      /m6071 v40952/m6080 v32627/m6088 v39168/m6101 v37089/m6109 v40952/m6121 v32889/m6134 v39\
      493/m6140 v39493/m6151 v44382/m6163;v32059/m6022 v32248/m6029 v32248/m6036 v32453/m6042 \
      v32616/m6051 v37070/m6059 v39155/m6071 v40947/m6081 v32616/m6088 v39155/m6101 v37070/m61\
      10 v40947/m6122 v32880/m6134 v39480/m6140 v39480/m6151 v44377/m6163;v32073/m6022 v32246/\
      m6029 v32247/m6036 v32452/m6042 v32628/m6051 v37060/m6058 v39171/m6071 v40941/m6080 v326\
      29/m6088 v39169/m6101 v37084/m6110 v40951/m6122 v32890/m6134 v39494/m6140 v39496/m6151 v\
      44385/m6163;v32074/m6022 v32249/m6029 v32249/m6036 v32454/m6042 v32631/m6051 v37082/m605\
      8 v39173/m6071 v40950/m6080 v32631/m6088 v39173/m6101 v37082/m6109 v40950/m6121 v32892/m\
      6134 v39498/m6140 v39498/m6151 v44386/m6163;v32597/m6024 v33206/m6030 v33419/m6037 v3371\
      9/m6043 v37248/m6054 v37391/m6060 v41261/m6072 v41352/m6082 v41125/m6091 v42126/m6103 v4\
      1907/m6112 v42258/m6123 v41261/m6135 v42222/m6141 v46393/m6153 v46507/m6165;v32604/m602\
      4 v33210/m6030 v33423/m6037 v33723/m6043 v37238/m6053 v37377/m6060 v41256/m6072 v41347/m\
      6082 v41129/m6091 v42128/m6103 v41912/m6111 v42264/m6123 v41241/m6135 v42212/m6141 v4639\
      2/m6153 v46506/m6165"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v31406 v31768 v33583 v33739 v33583 v33739 v36415 v36453 v40\
    954 v45122 v41546 v45241 v41546 v45241 v42915 v45767;v31397 v31759 v33577 v33733 v33528 v3368\
    4 v36393 v36431 v40955 v45111 v41548 v45228 v41547 v45178 v42916 v45743;v31390 v31747 v33568 v\
    33724 v33573 v33729 v36414 v36452 v40959 v45125 v41553 v45244 v41555 v45246 v42920 v45768;v314\
    02 v31764 v33580 v33736 v33538 v33694 v36400 v36438 v40960 v45123 v41557 v45243 v41556 v45220 \
    v42921 v45760;v31405 v31767 v33582 v33738 v33555 v33711 v36408 v36446 v40958 v45119 v41552 v45\
    242 v41554 v45211 v42919 v45753;v37047 v37292 v37123 v37426 v41137 v41238 v42131 v42210 v3729\
    2 v41584 v37426 v41633 v41238 v45421 v42210 v46214;v37043 v37310 v37121 v37436 v41135 v41249 v\
    42130 v42217 v37288 v41582 v37422 v41631 v41236 v45420 v42208 v46213;v37045 v37307 v37109 v374\
    34 v41136 v41244 v42096 v42214 v37254 v41564 v37399 v41613 v41229 v45409 v42152 v46201;v37041 \
    v37298 v37101 v37427 v41140 v41253 v42119 v42218 v37273 v41554 v37410 v41603 v41240 v45427 v42\
    182 v46218;v37044 v37312 v37122 v37438 v41129 v41223 v42128 v42205 v37290 v41583 v37424 v4163\
    2 v41241 v45429 v42212 v46224;v37046 v37311 v37116 v37437 v41130 v41214 v42112 v42192 v37281 v\
    41578 v37417 v41627 v41239 v45426 v42173 v46217;v28551 v29223 v30013 v30129 v33352 v33496 v362\
    75 v36338 v40974 v41579 v41218 v41712 v45121 v45240 v45798 v45874;v28587 v29268 v30022 v30144 \
    v33373 v33517 v36281 v36342 v40986 v41586 v41263 v41727 v45126 v45261 v45809 v45877;v28542 v29\
    213 v29997 v30123 v33342 v33451 v36270 v36324 v40968 v41565 v41208 v41706 v45115 v45183 v4577\
    9 v45830;v28559 v29232 v30006 v30134 v33366 v33507 v36280 v36341 v40959 v41555 v41197 v41699 v\
    45125 v45246 v45789 v45878;v28584 v29265 v30021 v30141 v33352 v33472 v36275 v36329 v40981 v415\
    83 v41262 v41726 v45121 v45216 v45798 v45850;v28586 v29267 v30023 v30143 v33366 v33489 v36280 \
    v36335 v40989 v41585 v41257 v41721 v45125 v45225 v45789 v45841;v32059 v32248 v32248 v32453 v32\
    616 v37070 v39155 v40947 v32616 v39155 v37070 v40947 v32880 v39480 v39480 v44377;v32057 v3226\
    2 v32262 v32463 v32614 v37061 v39153 v40942 v32614 v39153 v37061 v40942 v32878 v39478 v39478 v\
    44376;v32062 v32257 v32260 v32461 v32617 v37056 v39158 v40939 v32618 v39156 v37063 v40943 v328\
    81 v39481 v39483 v44380;v32064 v32263 v32263 v32464 v32620 v37066 v39160 v40945 v32620 v39160 \
    v37066 v40945 v32883 v39485 v39485 v44381;v32604 v33210 v33423 v33723 v37238 v37377 v41256 v41\
    347 v41129 v42128 v41912 v42264 v41241 v42212 v46392 v46506;v32639 v33224 v33437 v33737 v3723\
    0 v37373 v41254 v41345 v41135 v42130 v41919 v42272 v41236 v42208 v46388 v46504"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v31406/m6015 v31768/m6025 v33583/m6031 v33739/m6038 v3\
      3583/m6044 v33739/m6055 v36415/m6061 v36453/m6073 v40954/m6084 v45122/m6092 v41546/m610\
      4 v45241/m6117 v41546/m6125 v45241/m6136 v42915/m6142 v45767/m6155;v31397/m6016 v31759/m\
      6026 v33577/m6031 v33733/m6038 v33528/m6044 v33684/m6055 v36393/m6063 v36431/m6075 v4095\
      5/m6084 v45111/m6093 v41548/m6104 v45228/m6117 v41547/m6125 v45178/m6136 v42916/m6144 v4\
      5743/m6157;v31390/m6015 v31747/m6025 v33568/m6031 v33724/m6038 v33573/m6044 v33729/m605\
      5 v36414/m6062 v36452/m6074 v40959/m6083 v45125/m6092 v41553/m6104 v45244/m6117 v41555/m\
      6125 v45246/m6136 v42920/m6143 v45768/m6156;v31402/m6016 v31764/m6026 v33580/m6031 v3373\
      6/m6038 v33538/m6044 v33694/m6055 v36400/m6063 v36438/m6075 v40960/m6084 v45123/m6093 v4\
      1557/m6104 v45243/m6117 v41556/m6125 v45220/m6136 v42921/m6144 v45760/m6157;v31405/m601\
      6 v31767/m6026 v33582/m6031 v33738/m6038 v33555/m6044 v33711/m6055 v36408/m6064 v36446/m\
      6076 v40958/m6083 v45119/m6095 v41552/m6104 v45242/m6117 v41554/m6125 v45211/m6136 v4291\
      9/m6145 v45753/m6158;v37047/m6017 v37292/m6027 v37123/m6033 v37426/m6039 v41137/m6045 v4\
      1238/m6056 v42131/m6066 v42210/m6077 v37292/m6085 v41584/m6097 v37426/m6106 v41633/m611\
      8 v41238/m6127 v45421/m6138 v42210/m6146 v46214/m6159;v37043/m6019 v37310/m6027 v37121/m\
      6033 v37436/m6039 v41135/m6047 v41249/m6056 v42130/m6066 v42217/m6077 v37288/m6085 v4158\
      2/m6098 v37422/m6106 v41631/m6119 v41236/m6127 v45420/m6138 v42208/m6146 v46213/m6160;v3\
      7045/m6019 v37307/m6027 v37109/m6033 v37434/m6039 v41136/m6047 v41244/m6056 v42096/m606\
      6 v42214/m6077 v37254/m6085 v41564/m6098 v37399/m6106 v41613/m6119 v41229/m6127 v45409/m\
      6138 v42152/m6146 v46201/m6160;v37041/m6020 v37298/m6027 v37101/m6033 v37427/m6040 v4114\
      0/m6047 v41253/m6056 v42119/m6066 v42218/m6077 v37273/m6085 v41554/m6098 v37410/m6107 v4\
      1603/m6119 v41240/m6127 v45427/m6138 v42182/m6146 v46218/m6160;v37044/m6019 v37312/m602\
      7 v37122/m6033 v37438/m6039 v41129/m6045 v41223/m6056 v42128/m6065 v42205/m6077 v37290/m\
      6085 v41583/m6098 v37424/m6106 v41632/m6119 v41241/m6127 v45429/m6138 v42212/m6146 v4622\
      4/m6160;v37046/m6019 v37311/m6027 v37116/m6033 v37437/m6039 v41130/m6046 v41214/m6056 v4\
      2112/m6066 v42192/m6077 v37281/m6085 v41578/m6098 v37417/m6106 v41627/m6119 v41239/m612\
      7 v45426/m6138 v42173/m6146 v46217/m6160;v28551/m6021 v29223/m6028 v30013/m6035 v30129/m\
      6041 v33352/m6050 v33496/m6057 v36275/m6069 v36338/m6078 v40974/m6086 v41579/m6100 v4121\
      8/m6108 v41712/m6120 v45121/m6132 v45240/m6139 v45798/m6149 v45874/m6161;v28587/m6021 v2\
      9268/m6028 v30022/m6035 v30144/m6041 v33373/m6050 v33517/m6057 v36281/m6069 v36342/m607\
      8 v40986/m6086 v41586/m6100 v41263/m6108 v41727/m6120 v45126/m6130 v45261/m6139 v45809/m\
      6149 v45877/m6161;v28542/m6021 v29213/m6028 v29997/m6035 v30123/m6041 v33342/m6050 v3345\
      1/m6057 v36270/m6069 v36324/m6078 v40968/m6087 v41565/m6100 v41208/m6108 v41706/m6120 v4\
      5115/m6131 v45183/m6139 v45779/m6149 v45830/m6161;v28559/m6021 v29232/m6028 v30006/m603\
      5 v30134/m6041 v33366/m6050 v33507/m6057 v36280/m6070 v36341/m6079 v40959/m6086 v41555/m\
      6100 v41197/m6108 v41699/m6120 v45125/m6132 v45246/m6139 v45789/m6150 v45878/m6162;v2858\
      4/m6021 v29265/m6028 v30021/m6035 v30141/m6041 v33352/m6049 v33472/m6057 v36275/m6067 v3\
      6329/m6078 v40981/m6086 v41583/m6100 v41262/m6108 v41726/m6120 v45121/m6129 v45216/m613\
      9 v45798/m6147 v45850/m6161;v28586/m6021 v29267/m6028 v30023/m6035 v30143/m6041 v33366/m\
      6049 v33489/m6057 v36280/m6068 v36335/m6079 v40989/m6086 v41585/m6099 v41257/m6108 v4172\
      1/m6120 v45125/m6129 v45225/m6139 v45789/m6148 v45841/m6162;v32059/m6022 v32248/m6029 v3\
      2248/m6036 v32453/m6042 v32616/m6051 v37070/m6059 v39155/m6071 v40947/m6081 v32616/m608\
      8 v39155/m6101 v37070/m6110 v40947/m6122 v32880/m6134 v39480/m6140 v39480/m6151 v44377/m\
      6163;v32057/m6022 v32262/m6029 v32262/m6036 v32463/m6042 v32614/m6051 v37061/m6059 v3915\
      3/m6071 v40942/m6081 v32614/m6088 v39153/m6101 v37061/m6110 v40942/m6122 v32878/m6134 v3\
      9478/m6140 v39478/m6151 v44376/m6163;v32062/m6022 v32257/m6029 v32260/m6036 v32461/m604\
      2 v32617/m6051 v37056/m6059 v39158/m6071 v40939/m6081 v32618/m6088 v39156/m6101 v37063/m\
      6110 v40943/m6122 v32881/m6134 v39481/m6140 v39483/m6151 v44380/m6163;v32064/m6022 v3226\
      3/m6029 v32263/m6036 v32464/m6042 v32620/m6051 v37066/m6059 v39160/m6071 v40945/m6081 v3\
      2620/m6088 v39160/m6101 v37066/m6110 v40945/m6122 v32883/m6134 v39485/m6140 v39485/m615\
      1 v44381/m6163;v32604/m6024 v33210/m6030 v33423/m6037 v33723/m6043 v37238/m6053 v37377/m\
      6060 v41256/m6072 v41347/m6082 v41129/m6091 v42128/m6103 v41912/m6111 v42264/m6123 v4124\
      1/m6135 v42212/m6141 v46392/m6153 v46506/m6165;v32639/m6024 v33224/m6030 v33437/m6037 v3\
      3737/m6043 v37230/m6053 v37373/m6060 v41254/m6072 v41345/m6082 v41135/m6089 v42130/m610\
      2 v41919/m6113 v42272/m6124 v41236/m6135 v42208/m6141 v46388/m6153 v46504/m6165"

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

end EN.Certificate.ReplayGluingRows.Block026.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block026 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block026



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block026.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block026.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block026.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block026.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block026.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block026.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block026.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block026.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block026
end
end
