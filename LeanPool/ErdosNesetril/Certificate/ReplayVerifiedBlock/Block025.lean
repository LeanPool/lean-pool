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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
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
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P010
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P012
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P004
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block024Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock025.B0003

/-! Check gluing witnesses and assemble the verified table for block 025. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock025.B0000 -/
section
/- ENReplay.Batches.GluingBlock025.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows000From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v01309;v01309;v01388;v01388\
      \x3bv00471;v01409;v00495;v01430;v00490;v01330;v00514;v01351;v01388;v01694;v01710;v01710;\
      v01726;v01738;v01738;v02513;v02526;v02526;v02539;v02539"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v01309/m267;v01309/m268;v01388/m267;v01388/m268;v00471/m19;v01409/m4828;v00495\
      /m16;v01430/m4828;v00490/m19;v01330/m4828;v00514/m19;v01351/m4829;v01388/m4828;v01694/m3\
      75;v01710/m375;v01710/m376;v01726/m375;v01738/m375;v01738/m376;v02513/m272;v02526/m271;v\
      02526/m272;v02539/m822;v02539/m4832"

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
    3;v00489;v00610;v00575;v00540;v00658;v00634;v01272;v01293;v01330;v01351;v00495;v01430;v00471;v\
    01409;v00514;v01351;v00490;v01330;v01388;v01710;v01694;v01710;v01738;v01726;v01738;v02526;v025\
    13;v02539;v02526;v02539"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m\
      1;v00215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v\
      00017/m1;v00161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v0\
      0470/m20;v00513/m21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v0\
      1272/m267;v01293/m267;v01330/m267;v01351/m267;v00495/m16;v01430/m4828;v00471/m20;v01409/\
      m4829;v00514/m20;v01351/m4828;v00490/m20;v01330/m4829;v01388/m4829;v01710/m375;v01694/m3\
      77;v01710/m380;v01738/m377;v01726/m377;v01738/m379;v02526/m271;v02513/m821;v02539/m273;v\
      02526/m275;v02539/m821"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows000From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v01324;v01324;v01403;v01403;v00475;v01419;v00506;v01437;\
    v00493;v01340;v00517;v01361;v01398;v01705;v01721;v01721;v01733;v01745;v01745;v02516;v02535;v02\
    527;v02542;v02546"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/m8;v0\
    0190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;v00200/m12;\
    v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;v00490/m21;v00514\
    /m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v01324/m267;v01324/m268;v01403/m26\
    7;v01403/m268;v00475/m19;v01419/m4828;v00506/m16;v01437/m4828;v00493/m19;v01340/m4828;v00517/m\
    19;v01361/m4829;v01398/m4828;v01705/m375;v01721/m375;v01721/m376;v01733/m381;v01745/m383;v0174\
    5/m4830;v02516/m272;v02535/m271;v02527/m274;v02542/m272;v02546/m4832"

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
    01578 v01807;v01599 v01819;v04079 v04330 v05553 v06716;v04079 v04330 v05511 v06675;v04109 v043\
    54 v05637 v06754;v04109 v04354 v05623 v06747;v01282 v01701;v04209 v04360 v07594 v07841;v01300 \
    v01717;v04216 v04366 v07601 v07848;v01340 v01733;v04229 v04336 v07607 v07801;v01361 v01745;v04\
    234 v04342 v07612 v07808;v04238 v04354 v07581 v07768;v04318 v04448 v07781 v08107;v04324 v0445\
    3 v07788 v08113;v04324 v04453 v07723 v08078;v04336 v04458 v07801 v08118;v04342 v04462 v07808 v\
    08123;v04342 v04462 v07794 v08094;v05409 v07564 v07594 v10307;v05416 v07570 v07570 v10314;v054\
    42 v07588 v07607 v10347;v05435 v07581 v07616 v10333;v05428 v07577 v07581 v10319"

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
      819/m76;v04079/m4263 v04330/m4272 v05553/m4278 v06716/m4283;v04079/m4834 v04330/m4850 v0\
      5511/m4278 v06675/m4882;v04109/m4263 v04354/m4272 v05637/m4278 v06754/m4283;v04109/m483\
      4 v04354/m4850 v05623/m4278 v06747/m4882;v01282/m55 v01701/m71;v04209/m4837 v04360/m485\
      3 v07594/m4872 v07841/m4883;v01300/m55 v01717/m71;v04216/m4837 v04366/m4853 v07601/m487\
      2 v07848/m4883;v01340/m55 v01733/m71;v04229/m4837 v04336/m4853 v07607/m4872 v07801/m4883\
      \x3bv01361/m55 v01745/m71;v04234/m4837 v04342/m4855 v07612/m4872 v07808/m4884;v04238/m48\
      37 v04354/m4853 v07581/m4874 v07768/m4883;v04318/m4841 v04448/m4859 v07781/m4876 v08107/\
      m4885;v04324/m4841 v04453/m4859 v07788/m4876 v08113/m4885;v04324/m4842 v04453/m4861 v077\
      23/m4876 v08078/m4886;v04336/m4841 v04458/m4859 v07801/m4876 v08118/m4885;v04342/m4841 v\
      04462/m4859 v07808/m4876 v08123/m4885;v04342/m4842 v04462/m4861 v07794/m4876 v08094/m488\
      9;v05409/m4847 v07564/m4868 v07594/m4878 v10307/m4891;v05416/m4847 v07570/m4868 v07570/m\
      4878 v10314/m4891;v05442/m4847 v07588/m4868 v07607/m4878 v10347/m4891;v05435/m4847 v0758\
      1/m4868 v07616/m4878 v10333/m4891;v05428/m4847 v07577/m4868 v07581/m4880 v10319/m4891"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows000From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v01287;v01304;v01345;v01366;v00506;v01437;v00475;v0\
      1419;v00517;v01361;v00493;v01340;v01398;v01721;v01705;v01721;v01745;v01733;v01745;v02535\
      \x3bv02516;v02542;v02527;v02546"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v01287/m267;v01304/m267;v0134\
      5/m267;v01366/m267;v00506/m16;v01437/m4828;v00475/m20;v01419/m4829;v00517/m21;v01361/m48\
      28;v00493/m20;v01340/m4829;v01398/m4829;v01721/m375;v01705/m377;v01721/m380;v01745/m381;\
      v01733/m383;v01745/m4831;v02535/m271;v02516/m273;v02542/m273;v02527/m275;v02546/m4833"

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
    v01807;v04068 v04318 v05539 v06710;v04074 v04324 v05497 v06668;v04086 v04336 v05574 v06729;v04\
    092 v04342 v05560 v06722;v01300 v01717;v04216 v04366 v07601 v07848;v01282 v01701;v04209 v0436\
    0 v07594 v07841;v01361 v01745;v04234 v04342 v07612 v07808;v01340 v01733;v04229 v04336 v07607 v\
    07801;v04238 v04354 v07581 v07768;v04324 v04453 v07788 v08113;v04318 v04448 v07781 v08107;v043\
    24 v04453 v07723 v08078;v04342 v04462 v07808 v08123;v04336 v04458 v07801 v08118;v04342 v04462 \
    v07794 v08094;v05416 v07570 v07570 v10314;v05409 v07594 v07564 v10307;v05435 v07616 v07581 v10\
    333;v05442 v07607 v07588 v10347;v05428 v07581 v07577 v10319"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m\
      6;v00802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m6\
      5;v00904/m47 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;\
      v00749/m49 v01272/m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;\
      v00892/m51 v01462/m69;v00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;\
      v01351/m56 v01738/m73;v01330/m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;\
      v01462/m58 v01759/m78;v01599/m58 v01819/m78;v01578/m58 v01807/m78;v04068/m4263 v04318/m4\
      272 v05539/m4278 v06710/m4283;v04074/m4263 v04324/m4849 v05497/m4278 v06668/m4882;v04086\
      /m4263 v04336/m4272 v05574/m4278 v06729/m4283;v04092/m4263 v04342/m4849 v05560/m4278 v06\
      722/m4882;v01300/m55 v01717/m71;v04216/m4837 v04366/m4853 v07601/m4872 v07848/m4883;v012\
      82/m56 v01701/m73;v04209/m4838 v04360/m4855 v07594/m4873 v07841/m4884;v01361/m56 v01745/\
      m73;v04234/m4838 v04342/m4853 v07612/m4873 v07808/m4883;v01340/m56 v01733/m73;v04229/m48\
      38 v04336/m4855 v07607/m4873 v07801/m4884;v04238/m4838 v04354/m4855 v07581/m4875 v07768/\
      m4884;v04324/m4841 v04453/m4859 v07788/m4876 v08113/m4885;v04318/m4843 v04448/m4862 v077\
      81/m4877 v08107/m4887;v04324/m4846 v04453/m4866 v07723/m4877 v08078/m4888;v04342/m4843 v\
      04462/m4862 v07808/m4877 v08123/m4887;v04336/m4843 v04458/m4862 v07801/m4877 v08118/m488\
      7;v04342/m4845 v04462/m4864 v07794/m4877 v08094/m4890;v05416/m4847 v07570/m4868 v07570/m\
      4878 v10314/m4891;v05409/m4848 v07594/m4868 v07564/m4878 v10307/m4892;v05435/m4848 v0761\
      6/m4868 v07581/m4878 v10333/m4892;v05442/m4848 v07607/m4868 v07588/m4878 v10347/m4892;v0\
      5428/m4848 v07581/m4870 v07577/m4878 v10319/m4892"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows000From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541\
      \x3bv00957 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;\
      v00839 v01351;v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v013\
      09 v01710;v01388 v01738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v\
      01819;v01636 v01819;v04079 v04324 v05546 v06668;v04079 v04324 v05504 v06662;v04109 v0434\
      2 v05609 v06696;v04109 v04342 v05595 v06689;v01319 v01717;v04222 v04366 v07570 v07828;v0\
      1319 v01717;v04222 v04366 v07570 v07828;v01398 v01745;v04238 v04342 v07581 v07794;v0139\
      8 v01745;v04238 v04342 v07581 v07794;v04251 v04354 v07577 v07762;v04330 v04453 v07755 v0\
      8078;v04330 v04453 v07755 v08078;v04330 v04453 v07717 v08073;v04354 v04462 v07768 v08094\
      \x3bv04354 v04462 v07768 v08094;v04354 v04462 v07762 v08090;v05421 v07570 v07601 v10281;\
      v05421 v07601 v07570 v10281;v05459 v07616 v07612 v10300;v05459 v07612 v07616 v10300;v054\
      54 v07581 v07581 v10288"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m\
      64;v00839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m\
      66;v00969/m46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67\
      \x3bv00839/m50 v01351/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/\
      m70;v00969/m53 v01599/m70;v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/\
      m74;v01388/m56 v01738/m75;v01557/m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/\
      m79;v01636/m57 v01819/m79;v01636/m58 v01819/m80;v04079/m4835 v04324/m4272 v05546/m4278 v\
      06668/m4283;v04079/m4836 v04324/m4852 v05504/m4278 v06662/m4283;v04109/m4835 v04342/m427\
      3 v05609/m4278 v06696/m4283;v04109/m4836 v04342/m4851 v05595/m4278 v06689/m4283;v01319/m\
      55 v01717/m72;v04222/m4837 v04366/m4854 v07570/m4872 v07828/m4883;v01319/m56 v01717/m75;\
      v04222/m4838 v04366/m4858 v07570/m4873 v07828/m4884;v01398/m55 v01745/m74;v04238/m4839 v\
      04342/m4854 v07581/m4872 v07794/m4883;v01398/m56 v01745/m75;v04238/m4840 v04342/m4857 v0\
      7581/m4873 v07794/m4884;v04251/m4837 v04354/m4856 v07577/m4872 v07762/m4883;v04330/m484\
      1 v04453/m4860 v07755/m4876 v08078/m4885;v04330/m4843 v04453/m4865 v07755/m4877 v08078/m\
      4887;v04330/m4844 v04453/m4867 v07717/m4876 v08073/m4885;v04354/m4841 v04462/m4863 v0776\
      8/m4876 v08094/m4885;v04354/m4843 v04462/m4865 v07768/m4877 v08094/m4887;v04354/m4844 v0\
      4462/m4867 v07762/m4876 v08090/m4885;v05421/m4847 v07570/m4869 v07601/m4878 v10281/m4891\
      \x3bv05421/m4848 v07601/m4868 v07570/m4879 v10281/m4892;v05459/m4848 v07616/m4869 v07612\
      /m4879 v10300/m4892;v05459/m4847 v07612/m4869 v07616/m4879 v10300/m4891;v05454/m4847 v07\
      581/m4871 v07581/m4881 v10288/m4891"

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
      0544;v00638;v00659;v01310;v01310;v01389;v01389;v00482;v01415;v00496;v01433;v00503;v01336\
      \x3bv00521;v01354;v01394;v01698;v01713;v01713;v01730;v01741;v01741;v02516;v02527;v02535;\
      v02546;v02542"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v01310/m267;v01310/m268;v01389/m267;v01389/m268;v00482/m16;v01415/m4828;v00496/\
    m17;v01433/m4829;v00503/m19;v01336/m4828;v00521/m22;v01354/m4829;v01394/m4828;v01698/m375;v017\
    13/m377;v01713/m378;v01730/m375;v01741/m383;v01741/m4830;v02516/m271;v02527/m821;v02535/m272;v\
    02546/m822;v02542/m271"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows008From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v011\
      20 v02049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v\
      02620;v01864 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v0256\
      5;v01351 v02662;v02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v0\
      7017 v07570 v09765 v10314;v07017 v07570 v09747 v10281;v07024 v07581 v09774 v10333;v0702\
      4 v07581 v09770 v10326;v01275 v02630;v05012 v05644 v09758 v10030;v01333 v02706;v05037 v0\
      5658 v09785 v10037;v01296 v02575;v04994 v05518 v09747 v09890;v01354 v02669;v05026 v0556\
      0 v09781 v09932;v05030 v05623 v09770 v09967;v07407 v07822 v10929 v11196;v07413 v07828 v1\
      0939 v11209;v07413 v07828 v10933 v11203;v07420 v07730 v10933 v11135;v07425 v07794 v1094\
      9 v11176;v07425 v07794 v10946 v11142;v05409 v07564 v09534 v12796;v05442 v07588 v09567 v1\
      2806;v05416 v07570 v09513 v12759;v05428 v07577 v09560 v12802;v05435 v07581 v09548 v12766"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v07017/m4292 v07570/m4302 v09765/m4319 v10314/m4339;v07017/m4893 v07\
    570/m4910 v09747/m4319 v10281/m4338;v07024/m4292 v07581/m4302 v09774/m4319 v10333/m4338;v07024\
    /m4893 v07581/m4910 v09770/m4932 v10326/m4338;v01275/m143 v02630/m180;v05012/m4898 v05644/m491\
    4 v09758/m4935 v10030/m4954;v01333/m143 v02706/m180;v05037/m4898 v05658/m4914 v09785/m4935 v10\
    037/m4954;v01296/m143 v02575/m180;v04994/m4898 v05518/m4914 v09747/m4935 v09890/m4954;v01354/m\
    143 v02669/m180;v05026/m4898 v05560/m4914 v09781/m4934 v09932/m4954;v05030/m4898 v05623/m4914 \
    v09770/m4933 v09967/m4954;v07407/m4900 v07822/m4917 v10929/m4939 v11196/m4956;v07413/m4900 v07\
    828/m4917 v10939/m4939 v11209/m4956;v07413/m4901 v07828/m4918 v10933/m4939 v11203/m4956;v07420\
    /m4900 v07730/m4917 v10933/m4943 v11135/m4956;v07425/m4900 v07794/m4917 v10949/m4939 v11176/m4\
    956;v07425/m4901 v07794/m4918 v10946/m4939 v11142/m4957;v05409/m4906 v07564/m4927 v09534/m495\
    0 v12796/m4964;v05442/m4906 v07588/m4927 v09567/m4950 v12806/m4964;v05416/m4907 v07570/m4928 v\
    09513/m4950 v12759/m4965;v05428/m4906 v07577/m4927 v09560/m4950 v12802/m4964;v05435/m4906 v075\
    81/m4928 v09548/m4950 v12766/m4963"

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
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v012\
    73;v01294;v01331;v01352;v00496;v01433;v00480;v01412;v00519;v01357;v00496;v01333;v01391;v01713;\
    v01695;v01711;v01741;v01727;v01739;v02527;v02514;v02542;v02530;v02540"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052/m0;v\
    00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m14;v00490/m\
    17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m24;v00635/m24;v01\
    273/m267;v01294/m267;v01331/m267;v01352/m267;v00496/m17;v01433/m4829;v00480/m20;v01412/m4829;v\
    00519/m20;v01357/m4828;v00496/m20;v01333/m4829;v01391/m4829;v01713/m377;v01695/m379;v01711/m38\
    0;v01741/m377;v01727/m379;v01739/m379;v02527/m821;v02514/m821;v02542/m823;v02530/m273;v02540/m\
    821"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows008From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v0\
      2165;v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717\
      \x3bv01975 v02586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;\
      v02107 v03034;v02239 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v07037 v07594 v097\
      58 v10307;v07044 v07601 v09747 v10281;v07050 v07607 v09785 v10347;v07057 v07612 v09781 v\
      10340;v01333 v02706;v05037 v05658 v09785 v10037;v01412 v02779;v05062 v05679 v09792 v1004\
      4;v01357 v02614;v05008 v05532 v09754 v09897;v01433 v02711;v05037 v05574 v09785 v09939;v0\
      5055 v05637 v09774 v09974;v07413 v07828 v10939 v11209;v07438 v07841 v10956 v11230;v0744\
      5 v07848 v10939 v11209;v07425 v07736 v10949 v11149;v07451 v07801 v10962 v11183;v07457 v0\
      7808 v10949 v11149;v05442 v07588 v09567 v12806;v05478 v07623 v09600 v12818;v05435 v0761\
      6 v09527 v12773;v05471 v07588 v09607 v12806;v05485 v07616 v09560 v12773"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v07037\
    /m4292 v07594/m4302 v09758/m4931 v10307/m4339;v07044/m4292 v07601/m4302 v09747/m4931 v10281/m4\
    339;v07050/m4292 v07607/m4302 v09785/m4931 v10347/m4339;v07057/m4292 v07612/m4302 v09781/m493\
    2 v10340/m4339;v01333/m143 v02706/m180;v05037/m4898 v05658/m4914 v09785/m4935 v10037/m4954;v01\
    412/m143 v02779/m180;v05062/m4898 v05679/m4914 v09792/m4933 v10044/m4954;v01357/m144 v02614/m1\
    80;v05008/m4898 v05532/m4914 v09754/m4933 v09897/m4954;v01433/m143 v02711/m179;v05037/m4897 v0\
    5574/m4914 v09785/m4934 v09939/m4954;v05055/m4897 v05637/m4914 v09774/m4933 v09974/m4954;v0741\
    3/m4900 v07828/m4917 v10939/m4939 v11209/m4956;v07438/m4900 v07841/m4917 v10956/m4939 v11230/m\
    4956;v07445/m4900 v07848/m4917 v10939/m4940 v11209/m4957;v07425/m4902 v07736/m4917 v10949/m494\
    1 v11149/m4956;v07451/m4900 v07801/m4917 v10962/m4939 v11183/m4956;v07457/m4900 v07808/m4918 v\
    10949/m4942 v11149/m4957;v05442/m4906 v07588/m4927 v09567/m4950 v12806/m4964;v05478/m4907 v076\
    23/m4927 v09600/m4949 v12818/m4964;v05435/m4907 v07616/m4928 v09527/m4949 v12773/m4965;v05471/\
    m4907 v07588/m4925 v09607/m4950 v12806/m4962;v05485/m4907 v07616/m4926 v09560/m4949 v12773/m49\
    63"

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
    65 v02903;v02065 v02882;v02181 v02979;v07064 v07616 v09774 v10333;v07064 v07616 v09754 v10300;\
    v07084 v07616 v09796 v10406;v07084 v07616 v09774 v10392;v01312 v02651;v05019 v05651 v09765 v09\
    995;v01391 v02761;v05055 v05672 v09774 v10002;v01315 v02596;v05001 v05525 v09747 v09876;v0139\
    4 v02690;v05030 v05567 v09770 v09918;v05051 v05630 v09781 v09953;v07432 v07835 v10939 v11216;v\
    07462 v07854 v10967 v11236;v07462 v07854 v10949 v11223;v07432 v07743 v10939 v11156;v07462 v078\
    15 v10967 v11189;v07462 v07815 v10949 v11163;v05421 v07570 v09541 v12759;v05459 v07616 v09593 \
    v12773;v05421 v07601 v09520 v12753;v05454 v07581 v09586 v12766;v05459 v07612 v09553 v12785"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v07064/m4292 v07616/m4302 v0\
    9774/m4931 v10333/m4339;v07064/m4893 v07616/m4910 v09754/m4932 v10300/m4339;v07084/m4292 v0761\
    6/m4911 v09796/m4932 v10406/m4339;v07084/m4893 v07616/m4912 v09774/m4932 v10392/m4338;v01312/m\
    143 v02651/m180;v05019/m4898 v05651/m4914 v09765/m4936 v09995/m4954;v01391/m143 v02761/m180;v0\
    5055/m4898 v05672/m4914 v09774/m4936 v10002/m4954;v01315/m144 v02596/m180;v05001/m4898 v05525/\
    m4914 v09747/m4936 v09876/m4954;v01394/m144 v02690/m179;v05030/m4897 v05567/m4914 v09770/m493\
    4 v09918/m4954;v05051/m4898 v05630/m4914 v09781/m4933 v09953/m4954;v07432/m4900 v07835/m4917 v\
    10939/m4943 v11216/m4956;v07462/m4900 v07854/m4917 v10967/m4939 v11236/m4956;v07462/m4901 v078\
    54/m4918 v10949/m4944 v11223/m4957;v07432/m4902 v07743/m4917 v10939/m4945 v11156/m4956;v07462/\
    m4902 v07815/m4917 v10967/m4941 v11189/m4956;v07462/m4903 v07815/m4918 v10949/m4946 v11163/m49\
    57;v05421/m4906 v07570/m4927 v09541/m4950 v12759/m4964;v05459/m4907 v07616/m4927 v09593/m4950 \
    v12773/m4964;v05421/m4907 v07601/m4927 v09520/m4950 v12753/m4964;v05454/m4907 v07581/m4925 v09\
    586/m4950 v12766/m4964;v05459/m4906 v07612/m4927 v09553/m4949 v12785/m4964"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock025.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows008From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v07226 v07755 v09911 v10537;v07226 v07755 v09869 v10488;v07233 v07768 \
    v09974 v10614;v07233 v07768 v09967 v10607;v02555 v03099;v06333 v06766 v10373 v10705;v02571 v03\
    136;v06347 v06779 v10380 v10712;v02568 v03157;v06228 v06682 v10293 v10516;v02610 v03186;v0627\
    0 v06722 v10340 v10565;v06305 v06747 v10326 v10607;v07711 v08067 v11115 v11525;v07723 v08078 v\
    11128 v11538;v07723 v08078 v11122 v11532;v07730 v08085 v11135 v11545;v07736 v08094 v11149 v115\
    56;v07736 v08094 v11142 v11551;v09508 v10354 v12746 v13519;v09513 v10366 v12759 v13526;v09513 \
    v10366 v12780 v13559;v09527 v10319 v12773 v13538;v09527 v10319 v12766 v13533"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v07226/m4293 v07755/m4303 v09911/m4320 v10537/m434\
    0;v07226/m4894 v07755/m4913 v09869/m4320 v10488/m4340;v07233/m4293 v07768/m4303 v09974/m4320 v\
    10614/m4340;v07233/m4894 v07768/m4913 v09967/m4320 v10607/m4340;v02555/m146 v03099/m181;v06333\
    /m4899 v06766/m4915 v10373/m4937 v10705/m4955;v02571/m145 v03136/m181;v06347/m4899 v06779/m491\
    5 v10380/m4937 v10712/m4955;v02568/m146 v03157/m181;v06228/m4899 v06682/m4915 v10293/m4937 v10\
    516/m4955;v02610/m146 v03186/m181;v06270/m4899 v06722/m4915 v10340/m4938 v10565/m4955;v06305/m\
    4899 v06747/m4915 v10326/m4937 v10607/m4955;v07711/m4904 v08067/m4919 v11115/m4947 v11525/m495\
    8;v07723/m4904 v08078/m4919 v11128/m4947 v11538/m4958;v07723/m4905 v08078/m4920 v11122/m4947 v\
    11532/m4958;v07730/m4904 v08085/m4919 v11135/m4947 v11545/m4958;v07736/m4904 v08094/m4919 v111\
    49/m4947 v11556/m4958;v07736/m4905 v08094/m4920 v11142/m4947 v11551/m4958;v09508/m4908 v10354/\
    m4929 v12746/m4951 v13519/m4966;v09513/m4908 v10366/m4929 v12759/m4951 v13526/m4966;v09513/m49\
    09 v10366/m4930 v12780/m4953 v13559/m4966;v09527/m4909 v10319/m4930 v12773/m4951 v13538/m4966;\
    v09527/m4908 v10319/m4929 v12766/m4951 v13533/m4966"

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
      \x3bv02958 v03422;v03000 v03480;v07246 v07781 v09904 v10530;v07252 v07788 v09862 v10481;\
      v07257 v07801 v09939 v10572;v07263 v07808 v09932 v10565;v02571 v03136;v06347 v06779 v103\
      80 v10712;v02626 v03225;v06382 v06793 v10399 v10719;v02665 v03191;v06242 v06696 v10300 v\
      10523;v02702 v03241;v06284 v06729 v10347 v10572;v06319 v06754 v10333 v10614;v07723 v0807\
      8 v11128 v11538;v07781 v08107 v11170 v11577;v07788 v08113 v11128 v11538;v07794 v08094 v1\
      1176 v11556;v07801 v08118 v11183 v11583;v07808 v08123 v11176 v11556;v09513 v10366 v1275\
      9 v13526;v09534 v10399 v12796 v13566;v09548 v10406 v12766 v13592;v09567 v10347 v12806 v1\
      3573;v09560 v10333 v12802 v13538"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v00329/m1\
    0;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m173;v02436/m1\
    38 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v03000/m178;v02565/\
    m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696/m145 v03234/m181;v0281\
    9/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m186;v02958/m149 v03422/m188;v03\
    000/m149 v03480/m186;v07246/m4293 v07781/m4303 v09904/m4320 v10530/m4340;v07252/m4293 v07788/m\
    4303 v09862/m4320 v10481/m4340;v07257/m4293 v07801/m4303 v09939/m4320 v10572/m4340;v07263/m429\
    3 v07808/m4303 v09932/m4320 v10565/m4340;v02571/m145 v03136/m181;v06347/m4899 v06779/m4915 v10\
    380/m4937 v10712/m4955;v02626/m145 v03225/m181;v06382/m4899 v06793/m4915 v10399/m4937 v10719/m\
    4955;v02665/m146 v03191/m183;v06242/m4899 v06696/m4915 v10300/m4937 v10523/m4955;v02702/m145 v\
    03241/m181;v06284/m4899 v06729/m4915 v10347/m4938 v10572/m4955;v06319/m4899 v06754/m4915 v1033\
    3/m4937 v10614/m4955;v07723/m4904 v08078/m4919 v11128/m4947 v11538/m4958;v07781/m4904 v08107/m\
    4919 v11170/m4947 v11577/m4958;v07788/m4904 v08113/m4919 v11128/m4948 v11538/m4959;v07794/m490\
    4 v08094/m4923 v11176/m4947 v11556/m4960;v07801/m4904 v08118/m4919 v11183/m4947 v11583/m4958;v\
    07808/m4904 v08123/m4919 v11176/m4948 v11556/m4961;v09513/m4908 v10366/m4929 v12759/m4951 v135\
    26/m4966;v09534/m4908 v10399/m4929 v12796/m4951 v13566/m4966;v09548/m4908 v10406/m4929 v12766/\
    m4953 v13592/m4966;v09567/m4908 v10347/m4930 v12806/m4951 v13573/m4966;v09560/m4908 v10333/m49\
    29 v12802/m4953 v13538/m4967"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows008From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v01917 v02\
    607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v03126;v0267\
    5 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409;v02979 v03422;v\
    07226 v07723 v09813 v10425;v07226 v07723 v09806 v10418;v07233 v07736 v09848 v10467;v07233 v077\
    36 v09841 v10460;v02592 v03117;v06340 v06773 v10359 v10642;v02647 v03136;v06368 v06779 v10366 \
    v10649;v02678 v03170;v06235 v06689 v10288 v10495;v02757 v03186;v06277 v06722 v10319 v10544;v06\
    312 v06747 v10319 v10586;v07717 v08073 v11082 v11487;v07755 v08078 v11089 v11494;v07755 v0807\
    8 v11082 v11487;v07762 v08090 v11095 v11505;v07768 v08094 v11102 v11512;v07768 v08094 v11095 v\
    11505;v09520 v10359 v12753 v13465;v09541 v10380 v12759 v13472;v09553 v10392 v12785 v13512;v095\
    93 v10340 v12773 v13491;v09586 v10326 v12766 v13484"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v02586/m1\
    73;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m178;v02436/m\
    140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v03110/m181;v02641\
    /m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v02840/m149 v03356/m186;v029\
    45/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m187;v02979/m150 v03422/m187;v0\
    7226/m4895 v07723/m4303 v09813/m4320 v10425/m4340;v07226/m4896 v07723/m4913 v09806/m4320 v1041\
    8/m4340;v07233/m4895 v07736/m4303 v09848/m4320 v10467/m4340;v07233/m4896 v07736/m4913 v09841/m\
    4320 v10460/m4340;v02592/m145 v03117/m181;v06340/m4899 v06773/m4915 v10359/m4937 v10642/m4955;\
    v02647/m145 v03136/m182;v06368/m4899 v06779/m4916 v10366/m4937 v10649/m4955;v02678/m146 v03170\
    /m182;v06235/m4899 v06689/m4915 v10288/m4937 v10495/m4955;v02757/m145 v03186/m182;v06277/m489\
    9 v06722/m4916 v10319/m4938 v10544/m4955;v06312/m4899 v06747/m4916 v10319/m4937 v10586/m4955;v\
    07717/m4904 v08073/m4919 v11082/m4947 v11487/m4958;v07755/m4904 v08078/m4921 v11089/m4947 v114\
    94/m4958;v07755/m4905 v08078/m4922 v11082/m4948 v11487/m4959;v07762/m4904 v08090/m4921 v11095/\
    m4947 v11505/m4958;v07768/m4904 v08094/m4921 v11102/m4947 v11512/m4958;v07768/m4905 v08094/m49\
    22 v11095/m4948 v11505/m4959;v09520/m4908 v10359/m4929 v12753/m4951 v13465/m4966;v09541/m4908 \
    v10380/m4929 v12759/m4952 v13472/m4966;v09553/m4909 v10392/m4929 v12785/m4953 v13512/m4966;v09\
    593/m4908 v10340/m4930 v12773/m4952 v13491/m4966;v09586/m4908 v10326/m4929 v12766/m4952 v13484\
    /m4966"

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
      2;v07269 v07815 v09925 v10558;v07269 v07815 v09883 v10509;v07286 v07854 v10023 v10698;v0\
      7286 v07854 v10016 v10691;v02589 v03207;v06354 v06786 v10387 v10670;v02681 v03253;v0638\
      9 v06799 v10392 v10677;v02644 v03212;v06249 v06703 v10293 v10502;v02754 v03257;v06291 v0\
      6735 v10326 v10551;v06326 v06760 v10340 v10593;v07743 v08101 v11156 v11563;v07815 v0812\
      7 v11189 v11588;v07815 v08127 v11163 v11570;v07835 v08101 v11216 v11563;v07854 v08127 v1\
      1236 v11588;v07854 v08127 v11223 v11570;v09520 v10359 v12789 v13552;v09553 v10392 v1281\
      2 v13585;v09541 v10380 v12789 v13611;v09586 v10326 v12822 v13578;v09593 v10340 v12812 v1\
      3545"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v07269/m4293 v07815/m430\
    3 v09925/m4320 v10558/m4340;v07269/m4894 v07815/m4913 v09883/m4320 v10509/m4340;v07286/m4293 v\
    07854/m4303 v10023/m4320 v10698/m4340;v07286/m4894 v07854/m4913 v10016/m4320 v10691/m4340;v025\
    89/m146 v03207/m181;v06354/m4899 v06786/m4915 v10387/m4937 v10670/m4955;v02681/m145 v03253/m18\
    1;v06389/m4899 v06799/m4915 v10392/m4938 v10677/m4955;v02644/m146 v03212/m183;v06249/m4899 v06\
    703/m4915 v10293/m4938 v10502/m4955;v02754/m146 v03257/m183;v06291/m4899 v06735/m4915 v10326/m\
    4938 v10551/m4955;v06326/m4899 v06760/m4915 v10340/m4937 v10593/m4955;v07743/m4904 v08101/m491\
    9 v11156/m4947 v11563/m4958;v07815/m4904 v08127/m4919 v11189/m4947 v11588/m4958;v07815/m4905 v\
    08127/m4920 v11163/m4948 v11570/m4959;v07835/m4904 v08101/m4923 v11216/m4947 v11563/m4960;v078\
    54/m4904 v08127/m4923 v11236/m4947 v11588/m4960;v07854/m4905 v08127/m4924 v11223/m4948 v11570/\
    m4961;v09520/m4909 v10359/m4930 v12789/m4951 v13552/m4966;v09553/m4908 v10392/m4930 v12812/m49\
    51 v13585/m4966;v09541/m4909 v10380/m4930 v12789/m4953 v13611/m4967;v09586/m4909 v10326/m4930 \
    v12822/m4953 v13578/m4967;v09593/m4909 v10340/m4929 v12812/m4953 v13545/m4967"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows016From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v01315;v01312;v01394;v01391;v00480;v01412;v004\
    96;v01433;v00496;v01333;v00519;v01357;v01391;v01695;v01713;v01711;v01727;v01741;v01739;v02514;\
    v02527;v02530;v02542;v02540"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v01315/m267;v01312/m268;v01394/m267;v01391/m268;v00480/m19;v01412/m482\
    8;v00496/m16;v01433/m4828;v00496/m19;v01333/m4828;v00519/m19;v01357/m4829;v01391/m4828;v01695/\
    m376;v01713/m375;v01711/m376;v01727/m376;v01741/m375;v01739/m376;v02514/m271;v02527/m271;v0253\
    0/m272;v02542/m822;v02540/m4832"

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
      \x3bv02239 v03055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v05001 v06221 \
      v07432 v09099;v05019 v06263 v07432 v09099;v05030 v06305 v07462 v09135;v05055 v06319 v074\
      62 v09135;v01412 v02779;v05062 v05679 v09792 v10044;v01333 v02706;v05037 v05658 v09785 v\
      10037;v01433 v02711;v05037 v05574 v09785 v09939;v01357 v02614;v05008 v05532 v09754 v0989\
      7;v05055 v05637 v09774 v09974;v07438 v07841 v10956 v11230;v07413 v07828 v10939 v11209;v0\
      7445 v07848 v10939 v11209;v07451 v07801 v10962 v11183;v07425 v07736 v10949 v11149;v0745\
      7 v07808 v10949 v11149;v05478 v09600 v07623 v12818;v05442 v09567 v07588 v12806;v05471 v0\
      9607 v07588 v12806;v05435 v09527 v07616 v12773;v05485 v09560 v07616 v12773"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v05001/m4354 v06221/m4371 v07432/m4385 v09099/m4396;v05019\
    /m4354 v06263/m4371 v07432/m4996 v09099/m5021;v05030/m4355 v06305/m4371 v07462/m4687 v09135/m4\
    688;v05055/m4354 v06319/m4371 v07462/m4997 v09135/m5022;v01412/m259 v02779/m291;v05062/m4969 v\
    05679/m4981 v09792/m4999 v10044/m5024;v01333/m259 v02706/m291;v05037/m4969 v05658/m4981 v09785\
    /m5001 v10037/m5024;v01433/m259 v02711/m290;v05037/m4968 v05574/m4981 v09785/m5000 v09939/m502\
    4;v01357/m260 v02614/m291;v05008/m4969 v05532/m4981 v09754/m4999 v09897/m5024;v05055/m4968 v05\
    637/m4981 v09774/m4999 v09974/m5024;v07438/m4971 v07841/m4984 v10956/m5005 v11230/m5026;v07413\
    /m4971 v07828/m4984 v10939/m5005 v11209/m5026;v07445/m4971 v07848/m4984 v10939/m5006 v11209/m5\
    027;v07451/m4971 v07801/m4984 v10962/m5005 v11183/m5026;v07425/m4973 v07736/m4984 v10949/m500\
    7 v11149/m5026;v07457/m4971 v07808/m4985 v10949/m5008 v11149/m5027;v05478/m4978 v09600/m4991 v\
    07623/m5017 v12818/m5032;v05442/m4977 v09567/m4992 v07588/m5017 v12806/m5034;v05471/m4978 v096\
    07/m4992 v07588/m5015 v12806/m5032;v05435/m4978 v09527/m4991 v07616/m5018 v12773/m5035;v05485/\
    m4978 v09560/m4991 v07616/m5016 v12773/m5033"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows016From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v01278;v01296;v01336;v01357;v00496;v01433;v0048\
      2;v01415;v00521;v01354;v00503;v01336;v01394;v01713;v01698;v01713;v01741;v01730;v01741;v0\
      2527;v02516;v02546;v02535;v02542"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373/m14;\
    v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v00659/m25;v0063\
    8/m24;v01278/m267;v01296/m268;v01336/m267;v01357/m267;v00496/m16;v01433/m4828;v00482/m17;v0141\
    5/m4829;v00521/m21;v01354/m4828;v00503/m20;v01336/m4829;v01394/m4829;v01713/m375;v01698/m377;v\
    01713/m380;v01741/m381;v01730/m377;v01741/m4831;v02527/m271;v02516/m821;v02546/m823;v02535/m27\
    5;v02542/m821"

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
      28 v03021;v02086 v02861;v02128 v02958;v02049 v02861;v04990 v06207 v07407 v09088;v04994 v\
      06214 v07420 v09094;v04994 v06228 v07413 v09111;v05008 v06242 v07425 v09118;v01333 v0270\
      6;v05037 v05658 v09785 v10037;v01275 v02630;v05012 v05644 v09758 v10030;v01354 v02669;v0\
      5026 v05560 v09781 v09932;v01296 v02575;v04994 v05518 v09747 v09890;v05030 v05623 v0977\
      0 v09967;v07413 v07828 v10939 v11209;v07407 v07822 v10929 v11196;v07413 v07828 v10933 v1\
      1203;v07425 v07794 v10949 v11176;v07420 v07730 v10933 v11135;v07425 v07794 v10946 v11142\
      \x3bv05442 v09567 v07588 v12806;v05409 v09534 v07564 v12796;v05428 v09560 v07577 v12802;\
      v05416 v09513 v07570 v12759;v05435 v09548 v07581 v12766"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v04990/m4355 v06207/m4371 v07407/m4385 v09088/m4396;v04994/m43\
      54 v06214/m4371 v07420/m4385 v09094/m4396;v04994/m4355 v06228/m4371 v07413/m4687 v09111/\
      m4688;v05008/m4355 v06242/m4371 v07425/m4687 v09118/m4688;v01333/m259 v02706/m291;v05037\
      /m4969 v05658/m4981 v09785/m5001 v10037/m5024;v01275/m259 v02630/m291;v05012/m4969 v0564\
      4/m4981 v09758/m5001 v10030/m5024;v01354/m259 v02669/m291;v05026/m4969 v05560/m4981 v097\
      81/m5000 v09932/m5024;v01296/m259 v02575/m291;v04994/m4969 v05518/m4981 v09747/m5001 v09\
      890/m5024;v05030/m4969 v05623/m4981 v09770/m4999 v09967/m5024;v07413/m4971 v07828/m4984 \
      v10939/m5005 v11209/m5026;v07407/m4971 v07822/m4984 v10929/m5005 v11196/m5026;v07413/m49\
      72 v07828/m4985 v10933/m5005 v11203/m5026;v07425/m4971 v07794/m4984 v10949/m5005 v11176/\
      m5026;v07420/m4971 v07730/m4984 v10933/m5009 v11135/m5026;v07425/m4972 v07794/m4985 v109\
      46/m5005 v11142/m5027;v05442/m4977 v09567/m4992 v07588/m5017 v12806/m5034;v05409/m4977 v\
      09534/m4992 v07564/m5017 v12796/m5034;v05428/m4977 v09560/m4992 v07577/m5017 v12802/m503\
      2;v05416/m4978 v09513/m4992 v07570/m5018 v12759/m5035;v05435/m4977 v09548/m4992 v07581/m\
      5018 v12766/m5033"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows016From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218;v013\
    88 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;v02165 v02903;\
    v02181 v02979;v02065 v02882;v05001 v06249 v07413 v09111;v05030 v06291 v07425 v09118;v05019 v06\
    354 v07445 v09167;v05055 v06389 v07457 v09173;v01391 v02761;v05055 v05672 v09774 v10002;v0131\
    2 v02651;v05019 v05651 v09765 v09995;v01394 v02690;v05030 v05567 v09770 v09918;v01315 v02596;v\
    05001 v05525 v09747 v09876;v05051 v05630 v09781 v09953;v07462 v07854 v10967 v11236;v07432 v078\
    35 v10939 v11216;v07462 v07854 v10949 v11223;v07462 v07815 v10967 v11189;v07432 v07743 v10939 \
    v11156;v07462 v07815 v10949 v11163;v05459 v09593 v07616 v12773;v05421 v09541 v07570 v12759;v05\
    454 v09586 v07581 v12766;v05421 v09520 v07601 v12753;v05459 v09553 v07612 v12785"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m2\
      83;v01217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v\
      02641/m291;v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v0206\
      5/m263 v03034/m296;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m2\
      96;v05001/m4355 v06249/m4371 v07413/m4385 v09111/m4396;v05030/m4354 v06291/m4371 v07425/\
      m4996 v09118/m5021;v05019/m4355 v06354/m4371 v07445/m4385 v09167/m4396;v05055/m4355 v063\
      89/m4371 v07457/m4385 v09173/m4396;v01391/m259 v02761/m291;v05055/m4969 v05672/m4981 v09\
      774/m5002 v10002/m5024;v01312/m259 v02651/m291;v05019/m4969 v05651/m4981 v09765/m5002 v0\
      9995/m5024;v01394/m260 v02690/m290;v05030/m4968 v05567/m4981 v09770/m5000 v09918/m5024;v\
      01315/m260 v02596/m291;v05001/m4969 v05525/m4981 v09747/m5002 v09876/m5024;v05051/m4969 \
      v05630/m4981 v09781/m4999 v09953/m5024;v07462/m4971 v07854/m4984 v10967/m5005 v11236/m50\
      26;v07432/m4971 v07835/m4984 v10939/m5009 v11216/m5026;v07462/m4972 v07854/m4985 v10949/\
      m5010 v11223/m5027;v07462/m4973 v07815/m4984 v10967/m5007 v11189/m5026;v07432/m4973 v077\
      43/m4984 v10939/m5011 v11156/m5026;v07462/m4974 v07815/m4985 v10949/m5012 v11163/m5027;v\
      05459/m4978 v09593/m4992 v07616/m5017 v12773/m5034;v05421/m4977 v09541/m4992 v07570/m501\
      7 v12759/m5034;v05454/m4978 v09586/m4992 v07581/m5015 v12766/m5034;v05421/m4978 v09520/m\
      4992 v07601/m5017 v12753/m5034;v05459/m4977 v09553/m4991 v07612/m5017 v12785/m5033"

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
      3000 v03480;v02958 v03422;v05511 v06675 v08357 v09230;v05553 v06716 v08357 v09230;v0562\
      3 v06747 v08431 v09291;v05637 v06754 v08431 v09291;v02626 v03225;v06382 v06793 v10399 v1\
      0719;v02571 v03136;v06347 v06779 v10380 v10712;v02702 v03241;v06284 v06729 v10347 v10572\
      \x3bv02665 v03191;v06242 v06696 v10300 v10523;v06319 v06754 v10333 v10614;v07781 v08107 \
      v11170 v11577;v07723 v08078 v11128 v11538;v07788 v08113 v11128 v11538;v07801 v08118 v111\
      83 v11583;v07794 v08094 v11176 v11556;v07808 v08123 v11176 v11556;v09534 v12796 v10399 v\
      13566;v09513 v12759 v10366 v13526;v09567 v12806 v10347 v13573;v09548 v12766 v10406 v1359\
      2;v09560 v12802 v10333 v13538"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v05511/m4356 v06675/\
      m4372 v08357/m4386 v09230/m4397;v05553/m4356 v06716/m4372 v08357/m4998 v09230/m5023;v056\
      23/m4356 v06747/m4372 v08431/m4386 v09291/m4397;v05637/m4356 v06754/m4372 v08431/m4998 v\
      09291/m5023;v02626/m261 v03225/m292;v06382/m4970 v06793/m4982 v10399/m5003 v10719/m5025;\
      v02571/m261 v03136/m292;v06347/m4970 v06779/m4982 v10380/m5003 v10712/m5025;v02702/m261 \
      v03241/m292;v06284/m4970 v06729/m4982 v10347/m5004 v10572/m5025;v02665/m262 v03191/m294;\
      v06242/m4970 v06696/m4982 v10300/m5003 v10523/m5025;v06319/m4970 v06754/m4982 v10333/m50\
      03 v10614/m5025;v07781/m4975 v08107/m4986 v11170/m5013 v11577/m5028;v07723/m4975 v08078/\
      m4986 v11128/m5013 v11538/m5028;v07788/m4975 v08113/m4986 v11128/m5014 v11538/m5029;v078\
      01/m4975 v08118/m4986 v11183/m5013 v11583/m5028;v07794/m4975 v08094/m4990 v11176/m5013 v\
      11556/m5030;v07808/m4975 v08123/m4986 v11176/m5014 v11556/m5031;v09534/m4979 v12796/m499\
      3 v10399/m5019 v13566/m5036;v09513/m4979 v12759/m4993 v10366/m5019 v13526/m5036;v09567/m\
      4979 v12806/m4993 v10347/m5020 v13573/m5036;v09548/m4979 v12766/m4995 v10406/m5019 v1359\
      2/m5036;v09560/m4979 v12802/m4995 v10333/m5019 v13538/m5037"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows016From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v05490 v06655 v08337 v09217;v05497 v06668 v08344 v09224;v05518 v06682 v08371 v09258;v05532 v\
    06696 v08385 v09265;v02571 v03136;v06347 v06779 v10380 v10712;v02555 v03099;v06333 v06766 v103\
    73 v10705;v02610 v03186;v06270 v06722 v10340 v10565;v02568 v03157;v06228 v06682 v10293 v10516;\
    v06305 v06747 v10326 v10607;v07723 v08078 v11128 v11538;v07711 v08067 v11115 v11525;v07723 v08\
    078 v11122 v11532;v07736 v08094 v11149 v11556;v07730 v08085 v11135 v11545;v07736 v08094 v1114\
    2 v11551;v09513 v12759 v10366 v13526;v09508 v12746 v10354 v13519;v09527 v12773 v10319 v13538;v\
    09513 v12780 v10366 v13559;v09527 v12766 v10319 v13533"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v05490/m4356 v06655/m4372 v08337/m4386 v09217/m4397;v05497/m4356 v\
    06668/m4372 v08344/m4386 v09224/m4397;v05518/m4356 v06682/m4372 v08371/m4386 v09258/m4397;v055\
    32/m4356 v06696/m4372 v08385/m4386 v09265/m4397;v02571/m261 v03136/m292;v06347/m4970 v06779/m4\
    982 v10380/m5003 v10712/m5025;v02555/m262 v03099/m292;v06333/m4970 v06766/m4982 v10373/m5003 v\
    10705/m5025;v02610/m262 v03186/m292;v06270/m4970 v06722/m4982 v10340/m5004 v10565/m5025;v02568\
    /m262 v03157/m292;v06228/m4970 v06682/m4982 v10293/m5003 v10516/m5025;v06305/m4970 v06747/m498\
    2 v10326/m5003 v10607/m5025;v07723/m4975 v08078/m4986 v11128/m5013 v11538/m5028;v07711/m4975 v\
    08067/m4986 v11115/m5013 v11525/m5028;v07723/m4976 v08078/m4988 v11122/m5013 v11532/m5028;v077\
    36/m4975 v08094/m4986 v11149/m5013 v11556/m5028;v07730/m4975 v08085/m4986 v11135/m5013 v11545/\
    m5028;v07736/m4976 v08094/m4988 v11142/m5013 v11551/m5028;v09513/m4979 v12759/m4993 v10366/m50\
    19 v13526/m5036;v09508/m4979 v12746/m4993 v10354/m5019 v13519/m5036;v09527/m4980 v12773/m4993 \
    v10319/m5020 v13538/m5036;v09513/m4980 v12780/m4995 v10366/m5020 v13559/m5036;v09527/m4979 v12\
    766/m4993 v10319/m5019 v13533/m5036"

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
    02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;v05504 v066\
    62 v08350 v09184;v05546 v06668 v08350 v09184;v05595 v06689 v08411 v09210;v05609 v06696 v08411 \
    v09210;v02647 v03136;v06368 v06779 v10366 v10649;v02592 v03117;v06340 v06773 v10359 v10642;v02\
    757 v03186;v06277 v06722 v10319 v10544;v02678 v03170;v06235 v06689 v10288 v10495;v06312 v0674\
    7 v10319 v10586;v07755 v08078 v11089 v11494;v07717 v08073 v11082 v11487;v07755 v08078 v11082 v\
    11487;v07768 v08094 v11102 v11512;v07762 v08090 v11095 v11505;v07768 v08094 v11095 v11505;v095\
    41 v12759 v10380 v13472;v09520 v12753 v10359 v13465;v09593 v12773 v10340 v13491;v09553 v12785 \
    v10392 v13512;v09586 v12766 v10326 v13484"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v05504/m4356 v06662/m4372 v08350/m4386 v09184/m4397;v05546/m4356 v\
      06668/m4373 v08350/m4998 v09184/m5023;v05595/m4356 v06689/m4373 v08411/m4386 v09210/m439\
      7;v05609/m4356 v06696/m4373 v08411/m4998 v09210/m5023;v02647/m261 v03136/m293;v06368/m49\
      70 v06779/m4983 v10366/m5003 v10649/m5025;v02592/m261 v03117/m292;v06340/m4970 v06773/m4\
      982 v10359/m5003 v10642/m5025;v02757/m261 v03186/m293;v06277/m4970 v06722/m4983 v10319/m\
      5004 v10544/m5025;v02678/m262 v03170/m293;v06235/m4970 v06689/m4982 v10288/m5003 v10495/\
      m5025;v06312/m4970 v06747/m4983 v10319/m5003 v10586/m5025;v07755/m4975 v08078/m4987 v110\
      89/m5013 v11494/m5028;v07717/m4975 v08073/m4986 v11082/m5013 v11487/m5028;v07755/m4976 v\
      08078/m4989 v11082/m5014 v11487/m5029;v07768/m4975 v08094/m4987 v11102/m5013 v11512/m502\
      8;v07762/m4975 v08090/m4987 v11095/m5013 v11505/m5028;v07768/m4976 v08094/m4989 v11095/m\
      5014 v11505/m5029;v09541/m4979 v12759/m4994 v10380/m5019 v13472/m5036;v09520/m4979 v1275\
      3/m4993 v10359/m5019 v13465/m5036;v09593/m4979 v12773/m4994 v10340/m5020 v13491/m5036;v0\
      9553/m4980 v12785/m4995 v10392/m5019 v13512/m5036;v09586/m4979 v12766/m4994 v10326/m501\
      9 v13484/m5036"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock025.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows024From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v0\
      3197;v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v05525 v0670\
      3 v08364 v09244;v05567 v06735 v08378 v09251;v05651 v06786 v08445 v09331;v05672 v06799 v0\
      8458 v09338;v02681 v03253;v06389 v06799 v10392 v10677;v02589 v03207;v06354 v06786 v1038\
      7 v10670;v02754 v03257;v06291 v06735 v10326 v10551;v02644 v03212;v06249 v06703 v10293 v1\
      0502;v06326 v06760 v10340 v10593;v07815 v08127 v11189 v11588;v07743 v08101 v11156 v11563\
      \x3bv07815 v08127 v11163 v11570;v07854 v08127 v11236 v11588;v07835 v08101 v11216 v11563;\
      v07854 v08127 v11223 v11570;v09553 v12812 v10392 v13585;v09520 v12789 v10359 v13552;v095\
      86 v12822 v10326 v13578;v09541 v12789 v10380 v13611;v09593 v12812 v10340 v13545"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v05525/m4356 v0670\
    3/m4372 v08364/m4386 v09244/m4397;v05567/m4356 v06735/m4372 v08378/m4998 v09251/m5023;v05651/m\
    4356 v06786/m4372 v08445/m4386 v09331/m4397;v05672/m4356 v06799/m4372 v08458/m4386 v09338/m439\
    7;v02681/m261 v03253/m292;v06389/m4970 v06799/m4982 v10392/m5004 v10677/m5025;v02589/m262 v032\
    07/m292;v06354/m4970 v06786/m4982 v10387/m5003 v10670/m5025;v02754/m262 v03257/m294;v06291/m49\
    70 v06735/m4982 v10326/m5004 v10551/m5025;v02644/m262 v03212/m294;v06249/m4970 v06703/m4982 v1\
    0293/m5004 v10502/m5025;v06326/m4970 v06760/m4982 v10340/m5003 v10593/m5025;v07815/m4975 v0812\
    7/m4986 v11189/m5013 v11588/m5028;v07743/m4975 v08101/m4986 v11156/m5013 v11563/m5028;v07815/m\
    4976 v08127/m4988 v11163/m5014 v11570/m5029;v07854/m4975 v08127/m4990 v11236/m5013 v11588/m503\
    0;v07835/m4975 v08101/m4990 v11216/m5013 v11563/m5030;v07854/m4976 v08127/m5055 v11223/m5014 v\
    11570/m5031;v09553/m4979 v12812/m4993 v10392/m5020 v13585/m5036;v09520/m4980 v12789/m4993 v103\
    59/m5020 v13552/m5036;v09586/m4980 v12822/m4995 v10326/m5020 v13578/m5037;v09541/m4980 v12789/\
    m4995 v10380/m5020 v13611/m5037;v09593/m4980 v12812/m4995 v10340/m5019 v13545/m5037"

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
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v09747 v10281 v10939 v1120\
      9;v09765 v10314 v10939 v11209;v09770 v10326 v10967 v11236;v09774 v10333 v10967 v11236;v0\
      1695 v03221;v07438 v08465 v10956 v11065;v01727 v03237;v07451 v08472 v10962 v11071;v0171\
      3 v03132;v07413 v08371 v10939 v11033;v01741 v03182;v07425 v08385 v10949 v11040;v07462 v0\
      8431 v10967 v11058;v10929 v11196 v11761 v11822;v10933 v11203 v11764 v11827;v10939 v1120\
      9 v11764 v11827;v10933 v11135 v11764 v11809;v10946 v11142 v11769 v11815;v10949 v11176 v1\
      1769 v11815;v07594 v10307 v10399 v13566;v07607 v10347 v10347 v13573;v07570 v10314 v1036\
      6 v13526;v07581 v10319 v10333 v13538;v07616 v10333 v10406 v13592"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v031\
      26/m399;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m\
      365 v03561/m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v09747/m3229 v10281/m441\
      8 v10939/m3238 v11209/m4442;v09765/m3229 v10314/m5054 v10939/m5068 v11209/m5104;v09770/m\
      3229 v10326/m4418 v10967/m3238 v11236/m4442;v09774/m3229 v10333/m4418 v10967/m5068 v1123\
      6/m5104;v01695/m357 v03221/m398;v07438/m5038 v08465/m5056 v10956/m5074 v11065/m5106;v017\
      27/m357 v03237/m398;v07451/m5038 v08472/m5056 v10962/m5074 v11071/m5106;v01713/m358 v031\
      32/m399;v07413/m5038 v08371/m5056 v10939/m5075 v11033/m5107;v01741/m358 v03182/m401;v074\
      25/m5039 v08385/m5057 v10949/m5077 v11040/m5109;v07462/m5038 v08431/m5056 v10967/m5075 v\
      11058/m5107;v10929/m3454 v11196/m5060 v11761/m3456 v11822/m5112;v10933/m3452 v11203/m506\
      0 v11764/m3456 v11827/m5112;v10939/m3452 v11209/m5060 v11764/m3457 v11827/m5114;v10933/m\
      3454 v11135/m5060 v11764/m5090 v11809/m5113;v10946/m3454 v11142/m5061 v11769/m5080 v1181\
      5/m5116;v10949/m3452 v11176/m5060 v11769/m5081 v11815/m5117;v07594/m5048 v10307/m5064 v1\
      0399/m5101 v13566/m5127;v07607/m5049 v10347/m5064 v10347/m5100 v13573/m5128;v07570/m504\
      8 v10314/m5065 v10366/m5101 v13526/m5127;v07581/m5049 v10319/m5064 v10333/m5101 v13538/m\
      5128;v07616/m5048 v10333/m5064 v10406/m5101 v13592/m5127"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows024From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v09744 v10276 v10929 v11196;v09747 v10281 v10933 v\
    11203;v09747 v10293 v10939 v11216;v09754 v10300 v10949 v11223;v01727 v03237;v07451 v08472 v109\
    62 v11071;v01695 v03221;v07438 v08465 v10956 v11065;v01741 v03182;v07425 v08385 v10949 v11040;\
    v01713 v03132;v07413 v08371 v10939 v11033;v07462 v08431 v10967 v11058;v10933 v11203 v11764 v11\
    827;v10929 v11196 v11761 v11822;v10939 v11209 v11764 v11827;v10946 v11142 v11769 v11815;v1093\
    3 v11135 v11764 v11809;v10949 v11176 v11769 v11815;v07607 v10347 v10347 v13573;v07594 v10399 v\
    10307 v13566;v07581 v10333 v10319 v13538;v07570 v10366 v10314 v13526;v07616 v10406 v10333 v135\
    92"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v09744/m3229 v10276/m5054 v10929/m3238 v11196/m4442;v09747/m323\
    0 v10281/m5054 v10933/m3238 v11203/m4442;v09747/m3231 v10293/m4418 v10939/m3240 v11216/m4442;v\
    09754/m3229 v10300/m4418 v10949/m3240 v11223/m4442;v01727/m357 v03237/m398;v07451/m5038 v08472\
    /m5056 v10962/m5074 v11071/m5106;v01695/m359 v03221/m400;v07438/m5039 v08465/m5057 v10956/m507\
    6 v11065/m5108;v01741/m360 v03182/m399;v07425/m5038 v08385/m5056 v10949/m5075 v11040/m5107;v01\
    713/m360 v03132/m401;v07413/m5039 v08371/m5057 v10939/m5077 v11033/m5109;v07462/m5039 v08431/m\
    5057 v10967/m5077 v11058/m5109;v10933/m3452 v11203/m5060 v11764/m3456 v11827/m5112;v10929/m345\
    5 v11196/m5061 v11761/m3458 v11822/m5115;v10939/m3453 v11209/m5061 v11764/m5085 v11827/m5119;v\
    10946/m5044 v11142/m5060 v11769/m5082 v11815/m5113;v10933/m3455 v11135/m5061 v11764/m5091 v118\
    09/m5116;v10949/m3453 v11176/m5061 v11769/m5084 v11815/m5120;v07607/m5049 v10347/m5064 v10347/\
    m5100 v13573/m5128;v07594/m5049 v10399/m5065 v10307/m5100 v13566/m5128;v07581/m5048 v10333/m50\
    65 v10319/m5100 v13538/m5127;v07570/m5049 v10366/m5065 v10314/m5101 v13526/m5128;v07616/m5049 \
    v10406/m5065 v10333/m5100 v13592/m5128"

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
      6 v03582;v03126 v03561;v03176 v03582;v09754 v10300 v10949 v11176;v09774 v10333 v10949 v1\
      1176;v09774 v10392 v10967 v11189;v09796 v10406 v10967 v11189;v01711 v03129;v07445 v0844\
      5 v10939 v11033;v01739 v03179;v07457 v08458 v10949 v11040;v01713 v03113;v07413 v08364 v1\
      0933 v11015;v01741 v03166;v07425 v08378 v10946 v11021;v07462 v08424 v10949 v11026;v1093\
      9 v11216 v11764 v11809;v10949 v11223 v11769 v11815;v10967 v11236 v11769 v11815;v10939 v1\
      1156 v11764 v11799;v10949 v11163 v11769 v11804;v10967 v11189 v11769 v11804;v07601 v1028\
      1 v10380 v13472;v07612 v10300 v10340 v13491;v07570 v10281 v10359 v13465;v07581 v10288 v1\
      0326 v13484;v07616 v10300 v10392 v13512"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v03616/\
    m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176/m368 v0358\
    2/m407;v09754/m3230 v10300/m5054 v10949/m3238 v11176/m4442;v09774/m3230 v10333/m5054 v10949/m5\
    068 v11176/m5104;v09774/m3231 v10392/m4418 v10967/m3239 v11189/m4442;v09796/m3229 v10406/m505\
    4 v10967/m5069 v11189/m5104;v01711/m357 v03129/m398;v07445/m5038 v08445/m5056 v10939/m5074 v11\
    033/m5106;v01739/m1298 v03179/m398;v07457/m5040 v08458/m5056 v10949/m5074 v11040/m5106;v01713/\
    m362 v03113/m398;v07413/m5040 v08364/m5056 v10933/m5074 v11015/m5106;v01741/m362 v03166/m398;v\
    07425/m5041 v08378/m5057 v10946/m5074 v11021/m5106;v07462/m5040 v08424/m5056 v10949/m5072 v110\
    26/m5106;v10939/m3454 v11216/m5060 v11764/m3462 v11809/m5112;v10949/m3455 v11223/m5061 v11769/\
    m3458 v11815/m5112;v10967/m3454 v11236/m5060 v11769/m5083 v11815/m5114;v10939/m5044 v11156/m50\
    60 v11764/m5092 v11799/m5112;v10949/m5045 v11163/m5061 v11769/m5087 v11804/m5112;v10967/m5044 \
    v11189/m5060 v11769/m5088 v11804/m5114;v07601/m5048 v10281/m5064 v10380/m5101 v13472/m5127;v07\
    612/m5049 v10300/m5065 v10340/m5100 v13491/m5127;v07570/m5050 v10281/m5065 v10359/m5101 v13465\
    /m5127;v07581/m5051 v10288/m5065 v10326/m5101 v13484/m5127;v07616/m5050 v10300/m5064 v10392/m5\
    101 v13512/m5127"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows024From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v03176 v03\
    582;v03126 v03561;v09747 v10293 v10933 v11135;v09770 v10326 v10946 v11142;v09765 v10387 v1093\
    9 v11156;v09774 v10392 v10949 v11163;v01739 v03179;v07457 v08458 v10949 v11040;v01711 v03129;v\
    07445 v08445 v10939 v11033;v01741 v03166;v07425 v08378 v10946 v11021;v01713 v03113;v07413 v083\
    64 v10933 v11015;v07462 v08424 v10949 v11026;v10949 v11223 v11769 v11815;v10939 v11216 v11764 \
    v11809;v10967 v11236 v11769 v11815;v10949 v11163 v11769 v11804;v10939 v11156 v11764 v11799;v10\
    967 v11189 v11769 v11804;v07612 v10340 v10300 v13491;v07601 v10380 v10281 v13472;v07581 v1032\
    6 v10288 v13484;v07570 v10359 v10281 v13465;v07616 v10392 v10300 v13512"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v09747/m3232 v10\
    293/m5054 v10933/m3240 v11135/m4442;v09770/m3230 v10326/m5054 v10946/m5068 v11142/m4442;v09765\
    /m3231 v10387/m5054 v10939/m5070 v11156/m4442;v09774/m3232 v10392/m5054 v10949/m5070 v11163/m4\
    442;v01739/m357 v03179/m400;v07457/m5038 v08458/m5057 v10949/m5076 v11040/m5108;v01711/m359 v0\
    3129/m400;v07445/m5039 v08445/m5057 v10939/m5076 v11033/m5108;v01741/m2175 v03166/m400;v07425/\
    m5040 v08378/m5056 v10946/m5075 v11021/m5108;v01713/m2175 v03113/m400;v07413/m5041 v08364/m505\
    7 v10933/m5076 v11015/m5108;v07462/m5041 v08424/m5057 v10949/m5073 v11026/m5108;v10949/m3454 v\
    11223/m5060 v11769/m3456 v11815/m5115;v10939/m3455 v11216/m5061 v11764/m3463 v11809/m5115;v109\
    67/m3455 v11236/m5061 v11769/m5085 v11815/m5118;v10949/m5044 v11163/m5060 v11769/m5086 v11804/\
    m5115;v10939/m5045 v11156/m5061 v11764/m5093 v11799/m5115;v10967/m5045 v11189/m5061 v11769/m50\
    89 v11804/m5118;v07612/m5051 v10340/m5064 v10300/m5101 v13491/m5128;v07601/m5049 v10380/m5065 \
    v10281/m5100 v13472/m5128;v07581/m5050 v10326/m5065 v10288/m5101 v13484/m5128;v07570/m5051 v10\
    359/m5065 v10281/m5101 v13465/m5128;v07616/m5051 v10392/m5065 v10300/m5100 v13512/m5128"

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
      82 v03746;v09869 v10488 v11008 v11434;v09911 v10537 v11008 v11434;v09967 v10607 v11058 v\
      11461;v09974 v10614 v11058 v11461;v03090 v03604;v09154 v09345 v11243 v11468;v03148 v0362\
      0;v09161 v09352 v11250 v11475;v03127 v03617;v09111 v09258 v11216 v11441;v03177 v03633;v0\
      9118 v09265 v11223 v11448;v09135 v09291 v11236 v11461;v11115 v11525 v11787 v11882;v1112\
      2 v11532 v11793 v11888;v11128 v11538 v11793 v11888;v11135 v11545 v11809 v11894;v11142 v1\
      1551 v11815 v11899;v11149 v11556 v11815 v11899;v12746 v13519 v13618 v14634;v12780 v1355\
      9 v13559 v14639;v12759 v13526 v13559 v14639;v12766 v13533 v13592 v14644;v12773 v13538 v1\
      3592 v14644"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 v0366\
    5/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v09869/m4407 v10488/m4419 v11008/m4432 \
    v11434/m4443;v09911/m4407 v10537/m4419 v11008/m5071 v11434/m5105;v09967/m4407 v10607/m4419 v11\
    058/m4432 v11461/m4443;v09974/m4407 v10614/m4419 v11058/m5071 v11461/m5105;v03090/m1300 v03604\
    /m1310;v09154/m5042 v09345/m5058 v11243/m5078 v11468/m5110;v03148/m1300 v03620/m1308;v09161/m5\
    042 v09352/m5058 v11250/m5078 v11475/m5110;v03127/m1300 v03617/m1310;v09111/m5042 v09258/m505\
    8 v11216/m5078 v11441/m5110;v03177/m1300 v03633/m1310;v09118/m5043 v09265/m5059 v11223/m5079 v\
    11448/m5111;v09135/m5042 v09291/m5058 v11236/m5078 v11461/m5110;v11115/m5046 v11525/m5062 v117\
    87/m5094 v11882/m5121;v11122/m5046 v11532/m5062 v11793/m5094 v11888/m5121;v11128/m5046 v11538/\
    m5062 v11793/m5095 v11888/m5122;v11135/m5046 v11545/m5062 v11809/m5094 v11894/m5121;v11142/m50\
    46 v11551/m5062 v11815/m5094 v11899/m5121;v11149/m5046 v11556/m5062 v11815/m5095 v11899/m5122;\
    v12746/m5052 v13519/m5067 v13618/m5103 v14634/m5133;v12780/m5052 v13559/m5067 v13559/m5103 v14\
    639/m5129;v12759/m5052 v13526/m5067 v13559/m5102 v14639/m5133;v12766/m5052 v13533/m5066 v13592\
    /m5103 v14644/m5132;v12773/m5052 v13538/m5067 v13592/m5102 v14644/m5131"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows024From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v09855 v\
    10474 v10995 v11421;v09862 v10481 v11002 v11428;v09890 v10516 v11033 v11441;v09897 v10523 v110\
    40 v11448;v03148 v03620;v09161 v09352 v11250 v11475;v03090 v03604;v09154 v09345 v11243 v11468;\
    v03177 v03633;v09118 v09265 v11223 v11448;v03127 v03617;v09111 v09258 v11216 v11441;v09135 v09\
    291 v11236 v11461;v11122 v11532 v11793 v11888;v11115 v11525 v11787 v11882;v11128 v11538 v1179\
    3 v11888;v11142 v11551 v11815 v11899;v11135 v11545 v11809 v11894;v11149 v11556 v11815 v11899;v\
    12780 v13559 v13559 v14639;v12746 v13618 v13519 v14634;v12766 v13592 v13533 v14644;v12759 v135\
    59 v13526 v14639;v12773 v13592 v13538 v14644"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m372 v037\
    46/m411;v03561/m372 v03730/m411;v09855/m4407 v10474/m4419 v10995/m4432 v11421/m4443;v09862/m44\
    07 v10481/m4419 v11002/m4432 v11428/m4443;v09890/m4407 v10516/m4419 v11033/m4432 v11441/m4443;\
    v09897/m4407 v10523/m4419 v11040/m4432 v11448/m4443;v03148/m1300 v03620/m1308;v09161/m5042 v09\
    352/m5058 v11250/m5078 v11475/m5110;v03090/m1301 v03604/m1311;v09154/m5043 v09345/m5059 v11243\
    /m5079 v11468/m5111;v03177/m1301 v03633/m1311;v09118/m5042 v09265/m5058 v11223/m5078 v11448/m5\
    110;v03127/m1301 v03617/m1311;v09111/m5043 v09258/m5059 v11216/m5079 v11441/m5111;v09135/m504\
    3 v09291/m5059 v11236/m5079 v11461/m5111;v11122/m5046 v11532/m5062 v11793/m5094 v11888/m5121;v\
    11115/m5047 v11525/m5063 v11787/m5096 v11882/m5123;v11128/m5047 v11538/m5063 v11793/m5099 v118\
    88/m5126;v11142/m5047 v11551/m5063 v11815/m5096 v11899/m5123;v11135/m5047 v11545/m5063 v11809/\
    m5096 v11894/m5123;v11149/m5047 v11556/m5063 v11815/m5098 v11899/m5125;v12780/m5052 v13559/m50\
    67 v13559/m5103 v14639/m5129;v12746/m5053 v13618/m5066 v13519/m5103 v14634/m5130;v12766/m5053 \
    v13592/m5067 v13533/m5103 v14644/m5134;v12759/m5053 v13559/m5066 v13526/m5103 v14639/m5135;v12\
    773/m5053 v13592/m5066 v13538/m5103 v14644/m5130"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v09806 v10418 v1\
      0976 v11281;v09813 v10425 v10976 v11281;v09841 v10460 v10989 v11294;v09848 v10467 v1098\
      9 v11294;v03198 v03567;v09147 v09311 v11108 v11333;v03198 v03567;v09147 v09311 v11108 v1\
      1333;v03247 v03588;v09105 v09237 v11095 v11320;v03247 v03588;v09105 v09237 v11095 v11320\
      \x3bv09130 v09278 v11102 v11327;v11082 v11487 v11776 v11847;v11082 v11487 v11776 v11847;\
      v11089 v11494 v11776 v11847;v11095 v11505 v11782 v11853;v11095 v11505 v11782 v11853;v111\
      02 v11512 v11782 v11853;v12789 v13552 v13611 v14615;v12789 v13611 v13552 v14615;v12812 v\
      13585 v13545 v14627;v12812 v13545 v13585 v14627;v12822 v13578 v13578 v14622"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m374 v03\
    686/m410;v09806/m4407 v10418/m4419 v10976/m4432 v11281/m4443;v09813/m4407 v10425/m4419 v10976/\
    m5071 v11281/m5105;v09841/m4407 v10460/m4419 v10989/m4432 v11294/m4443;v09848/m4407 v10467/m44\
    19 v10989/m5071 v11294/m5105;v03198/m1300 v03567/m1308;v09147/m5042 v09311/m5058 v11108/m5078 \
    v11333/m5110;v03198/m1301 v03567/m1309;v09147/m5043 v09311/m5059 v11108/m5079 v11333/m5111;v03\
    247/m1300 v03588/m1308;v09105/m5042 v09237/m5058 v11095/m5078 v11320/m5110;v03247/m1301 v03588\
    /m1309;v09105/m5043 v09237/m5059 v11095/m5079 v11320/m5111;v09130/m5042 v09278/m5058 v11102/m5\
    078 v11327/m5110;v11082/m5046 v11487/m5062 v11776/m5094 v11847/m5121;v11082/m5047 v11487/m506\
    3 v11776/m5096 v11847/m5123;v11089/m5046 v11494/m5062 v11776/m5097 v11847/m5124;v11095/m5046 v\
    11505/m5062 v11782/m5094 v11853/m5121;v11095/m5047 v11505/m5063 v11782/m5096 v11853/m5123;v111\
    02/m5046 v11512/m5062 v11782/m5097 v11853/m5124;v12789/m5052 v13552/m5067 v13611/m5102 v14615/\
    m5129;v12789/m5053 v13611/m5066 v13552/m5103 v14615/m5130;v12812/m5052 v13585/m5067 v13545/m51\
    02 v14627/m5130;v12812/m5053 v13545/m5066 v13585/m5103 v14627/m5129;v12822/m5052 v13578/m5066 \
    v13578/m5102 v14622/m5129"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows032From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v09883 v10509 v11026 v11401;v\
      09925 v10558 v11026 v11401;v10016 v10691 v11058 v11414;v10023 v10698 v11058 v11414;v0311\
      1 v03562;v09167 v09331 v11156 v11381;v03164 v03583;v09173 v09338 v11163 v11388;v03127 v0\
      3564;v09111 v09244 v11135 v11360;v03177 v03585;v09118 v09251 v11142 v11367;v09135 v0928\
      4 v11149 v11374;v11156 v11563 v11799 v11869;v11163 v11570 v11804 v11875;v11189 v11588 v1\
      1804 v11875;v11216 v11563 v11809 v11869;v11223 v11570 v11815 v11875;v11236 v11588 v1181\
      5 v11875;v12753 v13465 v13611 v14615;v12785 v13512 v13545 v14627;v12759 v13472 v13552 v1\
      4615;v12766 v13484 v13578 v14622;v12773 v13491 v13585 v14627"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v09883/m4407 v\
    10509/m4419 v11026/m4432 v11401/m4443;v09925/m4407 v10558/m4419 v11026/m5071 v11401/m5105;v100\
    16/m4407 v10691/m4419 v11058/m4475 v11414/m4443;v10023/m4407 v10698/m4419 v11058/m5160 v11414/\
    m5105;v03111/m1300 v03562/m1310;v09167/m5042 v09331/m5058 v11156/m5078 v11381/m5110;v03164/m13\
    67 v03583/m1310;v09173/m5043 v09338/m5058 v11163/m5078 v11388/m5110;v03127/m1367 v03564/m1742;\
    v09111/m5145 v09244/m5058 v11135/m5078 v11360/m5110;v03177/m1367 v03585/m1742;v09118/m5146 v09\
    251/m5059 v11142/m5078 v11367/m5110;v09135/m5145 v09284/m5058 v11149/m5078 v11374/m5110;v11156\
    /m5046 v11563/m5062 v11799/m5094 v11869/m5121;v11163/m5047 v11570/m5063 v11804/m5096 v11875/m5\
    121;v11189/m5046 v11588/m5062 v11804/m5097 v11875/m5122;v11216/m5046 v11563/m5149 v11809/m516\
    2 v11869/m5167;v11223/m5047 v11570/m5150 v11815/m5162 v11875/m5167;v11236/m5046 v11588/m5149 v\
    11815/m5163 v11875/m5168;v12753/m5052 v13465/m5067 v13611/m5103 v14615/m5133;v12785/m5147 v135\
    12/m5067 v13545/m5103 v14627/m5171;v12759/m5147 v13472/m5067 v13552/m5102 v14615/m5171;v12766/\
    m5147 v13484/m5067 v13578/m5103 v14622/m5133;v12773/m5147 v13491/m5067 v13585/m5102 v14627/m51\
    33"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v09876 v10502 v11015 v11360;v09918 v10551 v1102\
    1 v11367;v09995 v10670 v11033 v11381;v10002 v10677 v11040 v11388;v03164 v03583;v09173 v09338 v\
    11163 v11388;v03111 v03562;v09167 v09331 v11156 v11381;v03177 v03585;v09118 v09251 v11142 v113\
    67;v03127 v03564;v09111 v09244 v11135 v11360;v09135 v09284 v11149 v11374;v11163 v11570 v11804 \
    v11875;v11156 v11563 v11799 v11869;v11189 v11588 v11804 v11875;v11223 v11570 v11815 v11875;v11\
    216 v11563 v11809 v11869;v11236 v11588 v11815 v11875;v12785 v13545 v13512 v14627;v12753 v1361\
    1 v13465 v14615;v12766 v13578 v13484 v14622;v12759 v13552 v13472 v14615;v12773 v13585 v13491 v\
    14627"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v09876/m4407 v10502/m4419 v11015\
      /m4432 v11360/m4443;v09918/m4407 v10551/m4419 v11021/m5071 v11367/m4443;v09995/m4407 v10\
      670/m4419 v11033/m4475 v11381/m4443;v10002/m4407 v10677/m4419 v11040/m4475 v11388/m4443;\
      v03164/m1300 v03583/m1311;v09173/m5042 v09338/m5059 v11163/m5079 v11388/m5111;v03111/m13\
      01 v03562/m1311;v09167/m5043 v09331/m5059 v11156/m5079 v11381/m5111;v03177/m1368 v03585/\
      m1743;v09118/m5145 v09251/m5058 v11142/m5079 v11367/m5111;v03127/m1368 v03564/m1743;v091\
      11/m5146 v09244/m5059 v11135/m5079 v11360/m5111;v09135/m5146 v09284/m5059 v11149/m5079 v\
      11374/m5111;v11163/m5046 v11570/m5062 v11804/m5094 v11875/m5123;v11156/m5047 v11563/m506\
      3 v11799/m5096 v11869/m5123;v11189/m5047 v11588/m5063 v11804/m5099 v11875/m5125;v11223/m\
      5046 v11570/m5149 v11815/m5164 v11875/m5169;v11216/m5047 v11563/m5150 v11809/m5164 v1186\
      9/m5169;v11236/m5047 v11588/m5150 v11815/m5165 v11875/m5170;v12785/m5052 v13545/m5067 v1\
      3512/m5103 v14627/m5135;v12753/m5053 v13611/m5067 v13465/m5103 v14615/m5134;v12766/m514\
      8 v13578/m5067 v13484/m5103 v14622/m5135;v12759/m5148 v13552/m5066 v13472/m5103 v14615/m\
      5135;v12773/m5148 v13585/m5066 v13491/m5103 v14627/m5134"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block025.Rows032From000

open EN.Certificate.ReplayGluingRows.Block025



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18277 v18709 v19198 v19726 v19198 v19726 v20882 v21026 v256\
    41 v26292 v26116 v27063 v26116 v27063 v30639 v31159;v18278 v18710 v19199 v19727 v19200 v19728 \
    v20883 v21027 v25642 v26284 v26107 v27053 v26117 v27064 v30633 v31152;v18280 v18713 v19205 v19\
    734 v19202 v19731 v20885 v21030 v25644 v26296 v26124 v27072 v26122 v27068 v30642 v31163;v1828\
    1 v18714 v19206 v19735 v19204 v19733 v20886 v21031 v25646 v26295 v26120 v27070 v26123 v27069 v\
    30641 v31162;v09751 v10285 v10944 v11215;v19040 v19130 v21091 v21128 v19218 v19286 v21181 v212\
    27 v27779 v27957 v33316 v33420 v27810 v28026 v33564 v33720;v09745 v10279 v10931 v11202;v19038 \
    v19128 v21090 v21127 v19216 v19284 v21179 v21225 v27778 v27956 v33315 v33419 v27809 v28025 v33\
    563 v33719;v09755 v10305 v10954 v11182;v19027 v19117 v21094 v21119 v19209 v19277 v21177 v2120\
    9 v27770 v27949 v33318 v33406 v27801 v28000 v33550 v33706;v09749 v10298 v10935 v11141;v19020 v\
    19110 v21092 v21112 v19202 v19270 v21170 v21202 v27763 v27941 v33317 v33398 v27794 v27983 v335\
    42 v33698;v19033 v19123 v21093 v21124 v19213 v19281 v21175 v21214 v27775 v27947 v33309 v33389 \
    v27806 v28007 v33533 v33689;v20207 v20465 v21169 v21277 v20658 v20712 v21388 v21436 v29711 v30\
    009 v33540 v34050 v29917 v30126 v34404 v34506;v20205 v20463 v21167 v21275 v20656 v20710 v2138\
    6 v21434 v29709 v30008 v33539 v34049 v29915 v30124 v34403 v34505;v20207 v20465 v21168 v21276 v\
    20658 v20712 v21387 v21435 v29710 v30000 v33520 v34028 v29916 v30125 v34393 v34499;v20209 v204\
    68 v21172 v21281 v20661 v20706 v21391 v21431 v29714 v30011 v33543 v34054 v29920 v30111 v34406 \
    v34492;v20208 v20467 v21170 v21279 v20659 v20699 v21389 v21425 v29712 v30002 v33542 v34053 v29\
    918 v30094 v34405 v34485;v20209 v20468 v21171 v21280 v20661 v20706 v21390 v21426 v29713 v3001\
    0 v33541 v34052 v29919 v30103 v34397 v34476;v27446 v28434 v27759 v29083 v29668 v34949 v35672 v\
    35882 v27765 v33307 v27954 v33414 v29738 v39135 v35721 v39902;v27444 v28433 v27757 v29082 v296\
    60 v34952 v35676 v35887 v27757 v33305 v27952 v33412 v29733 v39134 v35719 v39901;v27447 v28440 \
    v27762 v29090 v29666 v34956 v35673 v35893 v27761 v33310 v27946 v33405 v29736 v39138 v35696 v39\
    905;v27446 v28441 v27765 v29091 v29661 v34943 v35679 v35891 v27759 v33314 v27954 v33418 v2973\
    4 v39141 v35720 v39908;v27447 v28439 v27761 v29089 v29667 v34937 v35678 v35890 v27762 v33308 v\
    27946 v33388 v29737 v39136 v35704 v39903"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18277/m5177 v18709/m5190 v19198/m5203 v19726/m5223 v19\
      198/m5240 v19726/m5263 v20882/m5278 v21026/m5318 v25641/m5348 v26292/m5362 v26116/m5376 \
      v27063/m5388 v26116/m5397 v27063/m5410 v30639/m5419 v31159/m5438;v18278/m5177 v18710/m51\
      90 v19199/m5203 v19727/m5223 v19200/m5240 v19728/m5263 v20883/m5279 v21027/m5319 v25642/\
      m5347 v26284/m5362 v26107/m5376 v27053/m5388 v26117/m5397 v27064/m5410 v30633/m5420 v311\
      52/m5439;v18280/m5178 v18713/m5191 v19205/m5203 v19734/m5223 v19202/m5240 v19731/m5263 v\
      20885/m5280 v21030/m5320 v25644/m5348 v26296/m5363 v26124/m5376 v27072/m5388 v26122/m539\
      7 v27068/m5410 v30642/m5421 v31163/m5440;v18281/m5178 v18714/m5191 v19206/m5203 v19735/m\
      5223 v19204/m5240 v19733/m5263 v20886/m5281 v21031/m5321 v25646/m5347 v26295/m5363 v2612\
      0/m5376 v27070/m5388 v26123/m5397 v27069/m5410 v30641/m5422 v31162/m5441;v09751/m5136 v1\
      0285/m5141 v10944/m5151 v11215/m5172;v19040/m5179 v19130/m5192 v21091/m5205 v21128/m522\
      5 v19218/m5242 v19286/m5265 v21181/m5286 v21227/m5326 v27779/m5349 v27957/m5364 v33316/m\
      5377 v33420/m5389 v27810/m5398 v28026/m5411 v33564/m5423 v33720/m5442;v09745/m5138 v1027\
      9/m5141 v10931/m5153 v11202/m5172;v19038/m5179 v19128/m5192 v21090/m5205 v21127/m5225 v1\
      9216/m5242 v19284/m5265 v21179/m5286 v21225/m5326 v27778/m5350 v27956/m5364 v33315/m537\
      7 v33419/m5389 v27809/m5399 v28025/m5411 v33563/m5423 v33719/m5442;v09755/m5138 v10305/m\
      5142 v10954/m5151 v11182/m5172;v19027/m5179 v19117/m5192 v21094/m5206 v21119/m5226 v1920\
      9/m5242 v19277/m5265 v21177/m5288 v21209/m5326 v27770/m5349 v27949/m5365 v33318/m5377 v3\
      3406/m5389 v27801/m5398 v28000/m5411 v33550/m5423 v33706/m5442;v09749/m5139 v10298/m514\
      2 v10935/m5153 v11141/m5172;v19020/m5179 v19110/m5192 v21092/m5206 v21112/m5226 v19202/m\
      5242 v19270/m5265 v21170/m5286 v21202/m5326 v27763/m5349 v27941/m5365 v33317/m5377 v3339\
      8/m5389 v27794/m5398 v27983/m5411 v33542/m5423 v33698/m5442;v19033/m5179 v19123/m5192 v2\
      1093/m5206 v21124/m5226 v19213/m5242 v19281/m5265 v21175/m5286 v21214/m5326 v27775/m534\
      9 v27947/m5364 v33309/m5378 v33389/m5389 v27806/m5398 v28007/m5411 v33533/m5423 v33689/m\
      5442;v20207/m5180 v20465/m5193 v21169/m5211 v21277/m5227 v20658/m5244 v20712/m5267 v2138\
      8/m5290 v21436/m5328 v29711/m5351 v30009/m5366 v33540/m5379 v34050/m5390 v29917/m5400 v3\
      0126/m5412 v34404/m5424 v34506/m5443;v20205/m5180 v20463/m5193 v21167/m5211 v21275/m522\
      7 v20656/m5244 v20710/m5267 v21386/m5290 v21434/m5328 v29709/m5351 v30008/m5366 v33539/m\
      5379 v34049/m5390 v29915/m5400 v30124/m5412 v34403/m5424 v34505/m5443;v20207/m5181 v2046\
      5/m5194 v21168/m5211 v21276/m5227 v20658/m5246 v20712/m5269 v21387/m5291 v21435/m5329 v2\
      9710/m5351 v30000/m5366 v33520/m5379 v34028/m5390 v29916/m5400 v30125/m5412 v34393/m542\
      5 v34499/m5444;v20209/m5180 v20468/m5193 v21172/m5213 v21281/m5229 v20661/m5244 v20706/m\
      5267 v21391/m5290 v21431/m5328 v29714/m5351 v30011/m5366 v33543/m5379 v34054/m5390 v2992\
      0/m5400 v30111/m5412 v34406/m5424 v34492/m5443;v20208/m5180 v20467/m5193 v21170/m5213 v2\
      1279/m5229 v20659/m5244 v20699/m5267 v21389/m5290 v21425/m5328 v29712/m5351 v30002/m536\
      7 v33542/m5379 v34053/m5390 v29918/m5400 v30094/m5412 v34405/m5424 v34485/m5443;v20209/m\
      5181 v20468/m5194 v21171/m5213 v21280/m5229 v20661/m5246 v20706/m5269 v21390/m5291 v2142\
      6/m5331 v29713/m5351 v30010/m5366 v33541/m5379 v34052/m5390 v29919/m5400 v30103/m5412 v3\
      4397/m5427 v34476/m5444;v27446/m5186 v28434/m5200 v27759/m5219 v29083/m5237 v29668/m525\
      7 v34949/m5275 v35672/m5309 v35882/m5342 v27765/m5359 v33307/m5373 v27954/m5385 v33414/m\
      5395 v29738/m5407 v39135/m5417 v35721/m5435 v39902/m5452;v27444/m5186 v28433/m5200 v2775\
      7/m5219 v29082/m5237 v29660/m5257 v34952/m5275 v35676/m5309 v35887/m5342 v27757/m5359 v3\
      3305/m5373 v27952/m5385 v33412/m5395 v29733/m5407 v39134/m5417 v35719/m5435 v39901/m5452\
      \x3bv27447/m5187 v28440/m5200 v27762/m5219 v29090/m5237 v29666/m5257 v34956/m5275 v35673\
      /m5313 v35893/m5342 v27761/m5359 v33310/m5373 v27946/m5386 v33405/m5395 v29736/m5407 v39\
      138/m5417 v35696/m5435 v39905/m5452;v27446/m5187 v28441/m5200 v27765/m5219 v29091/m5237 \
      v29661/m5259 v34943/m5275 v35679/m5310 v35891/m5343 v27759/m5359 v33314/m5373 v27954/m53\
      86 v33418/m5395 v29734/m5407 v39141/m5417 v35720/m5436 v39908/m5453;v27447/m5186 v28439/\
      m5200 v27761/m5219 v29089/m5237 v29667/m5257 v34937/m5275 v35678/m5314 v35890/m5343 v277\
      62/m5359 v33308/m5373 v27946/m5385 v33388/m5395 v29737/m5407 v39136/m5417 v35704/m5436 v\
      39903/m5453"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18283 v18716 v19200 v19728 v19200 v19728 v20883 v21027 v25\
    648 v26283 v26108 v27054 v26108 v27054 v30632 v31151;v18285 v18719 v19211 v19741 v19203 v1973\
    2 v20886 v21031 v25650 v26288 v26132 v27081 v26113 v27058 v30637 v31157;v18286 v18720 v19211 v\
    19741 v19204 v19733 v20886 v21031 v25654 v26287 v26128 v27079 v26114 v27059 v30636 v31156;v097\
    68 v10317 v10944 v11215;v19044 v19134 v21096 v21130 v19218 v19286 v21181 v21227 v27765 v27954 \
    v33307 v33414 v27796 v28014 v33558 v33714;v09752 v10286 v10937 v11208;v19039 v19129 v21091 v21\
    128 v19217 v19285 v21180 v21226 v27763 v27953 v33306 v33413 v27794 v28013 v33557 v33713;v0977\
    9 v10338 v10954 v11182;v19028 v19118 v21098 v21120 v19209 v19277 v21177 v21209 v27761 v27946 v\
    33310 v33405 v27792 v27997 v33549 v33705;v09772 v10331 v10948 v11148;v19021 v19111 v21093 v211\
    13 v19203 v19271 v21171 v21203 v27760 v27938 v33309 v33397 v27791 v27980 v33541 v33697;v19034 \
    v19124 v21097 v21125 v19213 v19281 v21175 v21214 v27762 v27946 v33308 v33388 v27793 v28004 v33\
    532 v33688;v20213 v20472 v21174 v21283 v20658 v20712 v21388 v21436 v29702 v29991 v33531 v3404\
    0 v29907 v30120 v34394 v34500;v20206 v20464 v21169 v21277 v20657 v20711 v21387 v21435 v29700 v\
    29990 v33530 v34039 v29905 v30118 v34393 v34499;v20213 v20472 v21169 v21277 v20658 v20712 v213\
    87 v21435 v29701 v29989 v33519 v34027 v29906 v30119 v34392 v34498;v20215 v20475 v21176 v21286 \
    v20661 v20706 v21391 v21431 v29705 v29995 v33534 v34044 v29911 v30110 v34398 v34491;v20214 v20\
    474 v21175 v21285 v20660 v20700 v21390 v21426 v29703 v29994 v33533 v34043 v29909 v30093 v3439\
    7 v34484;v20215 v20475 v21175 v21285 v20661 v20706 v21390 v21426 v29704 v29993 v33532 v34042 v\
    29910 v30102 v34396 v34475;v27450 v28443 v27767 v29093 v29668 v34949 v35672 v35882 v27779 v333\
    16 v27957 v33420 v29717 v39125 v35712 v39894;v27445 v28435 v27758 v29084 v29663 v34953 v35677 \
    v35888 v27763 v33306 v27953 v33413 v29712 v39124 v35710 v39893;v27452 v28455 v27769 v29107 v29\
    666 v34956 v35673 v35893 v27770 v33318 v27949 v33406 v29715 v39128 v35694 v39897;v27455 v2845\
    6 v27772 v29108 v29664 v34944 v35680 v35892 v27775 v33322 v27959 v33424 v29713 v39131 v35711 v\
    39900;v27451 v28454 v27768 v29106 v29667 v34937 v35678 v35890 v27775 v33309 v27947 v33389 v297\
    16 v39126 v35701 v39895"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18283/m5177 v18716/m5190 v19200/m5204 v19728/m5224 v1\
      9200/m5241 v19728/m5264 v20883/m5284 v21027/m5324 v25648/m5348 v26283/m5362 v26108/m537\
      6 v27054/m5388 v26108/m5397 v27054/m5410 v30632/m5419 v31151/m5438;v18285/m5178 v18719/m\
      5191 v19211/m5203 v19741/m5223 v19203/m5241 v19732/m5264 v20886/m5282 v21031/m5322 v2565\
      0/m5348 v26288/m5363 v26132/m5376 v27081/m5388 v26113/m5397 v27058/m5410 v30637/m5421 v3\
      1157/m5440;v18286/m5178 v18720/m5191 v19211/m5204 v19741/m5224 v19204/m5241 v19733/m526\
      4 v20886/m5285 v21031/m5325 v25654/m5348 v26287/m5363 v26128/m5376 v27079/m5388 v26114/m\
      5397 v27059/m5410 v30636/m5421 v31156/m5440;v09768/m5136 v10317/m5141 v10944/m5152 v1121\
      5/m5173;v19044/m5179 v19134/m5192 v21096/m5205 v21130/m5225 v19218/m5243 v19286/m5266 v2\
      1181/m5287 v21227/m5327 v27765/m5350 v27954/m5364 v33307/m5377 v33414/m5389 v27796/m539\
      9 v28014/m5411 v33558/m5423 v33714/m5442;v09752/m5137 v10286/m5142 v10937/m5151 v11208/m\
      5172;v19039/m5179 v19129/m5192 v21091/m5206 v21128/m5226 v19217/m5242 v19285/m5265 v2118\
      0/m5286 v21226/m5326 v27763/m5350 v27953/m5364 v33306/m5377 v33413/m5389 v27794/m5399 v2\
      8013/m5411 v33557/m5423 v33713/m5442;v09779/m5137 v10338/m5142 v10954/m5152 v11182/m5173\
      \x3bv19028/m5179 v19118/m5192 v21098/m5206 v21120/m5226 v19209/m5243 v19277/m5266 v21177\
      /m5289 v21209/m5327 v27761/m5350 v27946/m5365 v33310/m5377 v33405/m5389 v27792/m5399 v27\
      997/m5411 v33549/m5423 v33705/m5442;v09772/m5139 v10331/m5142 v10948/m5154 v11148/m5172;\
      v19021/m5179 v19111/m5192 v21093/m5208 v21113/m5226 v19203/m5242 v19271/m5265 v21171/m52\
      86 v21203/m5326 v27760/m5350 v27938/m5365 v33309/m5377 v33397/m5389 v27791/m5399 v27980/\
      m5411 v33541/m5423 v33697/m5442;v19034/m5179 v19124/m5192 v21097/m5206 v21125/m5226 v192\
      13/m5243 v19281/m5266 v21175/m5287 v21214/m5327 v27762/m5350 v27946/m5364 v33308/m5377 v\
      33388/m5389 v27793/m5399 v28004/m5411 v33532/m5423 v33688/m5442;v20213/m5180 v20472/m519\
      3 v21174/m5211 v21283/m5227 v20658/m5245 v20712/m5268 v21388/m5292 v21436/m5330 v29702/m\
      5351 v29991/m5366 v33531/m5379 v34040/m5390 v29907/m5400 v30120/m5412 v34394/m5424 v3450\
      0/m5443;v20206/m5180 v20464/m5193 v21169/m5213 v21277/m5229 v20657/m5244 v20711/m5267 v2\
      1387/m5290 v21435/m5328 v29700/m5351 v29990/m5366 v33530/m5379 v34039/m5390 v29905/m540\
      0 v30118/m5412 v34393/m5424 v34499/m5443;v20213/m5181 v20472/m5194 v21169/m5214 v21277/m\
      5230 v20658/m5247 v20712/m5270 v21387/m5295 v21435/m5332 v29701/m5351 v29989/m5366 v3351\
      9/m5379 v34027/m5390 v29906/m5400 v30119/m5412 v34392/m5424 v34498/m5443;v20215/m5180 v2\
      0475/m5193 v21176/m5213 v21286/m5229 v20661/m5245 v20706/m5268 v21391/m5292 v21431/m533\
      0 v29705/m5351 v29995/m5366 v33534/m5379 v34044/m5390 v29911/m5400 v30110/m5412 v34398/m\
      5424 v34491/m5443;v20214/m5180 v20474/m5193 v21175/m5213 v21285/m5229 v20660/m5245 v2070\
      0/m5267 v21390/m5292 v21426/m5328 v29703/m5351 v29994/m5366 v33533/m5379 v34043/m5390 v2\
      9909/m5400 v30093/m5412 v34397/m5424 v34484/m5443;v20215/m5181 v20475/m5194 v21175/m521\
      4 v21285/m5230 v20661/m5247 v20706/m5270 v21390/m5294 v21426/m5332 v29704/m5351 v29993/m\
      5366 v33532/m5379 v34042/m5390 v29910/m5400 v30102/m5412 v34396/m5424 v34475/m5444;v2745\
      0/m5186 v28443/m5200 v27767/m5219 v29093/m5237 v29668/m5258 v34949/m5276 v35672/m5312 v3\
      5882/m5344 v27779/m5358 v33316/m5373 v27957/m5385 v33420/m5395 v29717/m5407 v39125/m541\
      7 v35712/m5435 v39894/m5452;v27445/m5186 v28435/m5200 v27758/m5219 v29084/m5237 v29663/m\
      5257 v34953/m5275 v35677/m5309 v35888/m5342 v27763/m5359 v33306/m5373 v27953/m5385 v3341\
      3/m5395 v29712/m5407 v39124/m5417 v35710/m5435 v39893/m5452;v27452/m5186 v28455/m5200 v2\
      7769/m5219 v29107/m5237 v29666/m5258 v34956/m5276 v35673/m5315 v35893/m5344 v27770/m535\
      8 v33318/m5373 v27949/m5386 v33406/m5395 v29715/m5407 v39128/m5417 v35694/m5435 v39897/m\
      5452;v27455/m5186 v28456/m5200 v27772/m5219 v29108/m5237 v29664/m5259 v34944/m5275 v3568\
      0/m5312 v35892/m5345 v27775/m5359 v33322/m5373 v27959/m5385 v33424/m5395 v29713/m5407 v3\
      9131/m5417 v35711/m5436 v39900/m5453;v27451/m5186 v28454/m5200 v27768/m5219 v29106/m523\
      7 v29667/m5258 v34937/m5276 v35678/m5316 v35890/m5345 v27775/m5358 v33309/m5374 v27947/m\
      5385 v33389/m5395 v29716/m5407 v39126/m5417 v35701/m5436 v39895/m5453"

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

end EN.Certificate.ReplayGluingRows.Block025.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block025 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block025



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block025.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block025.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block025.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block025.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block025.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block025.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block025.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block025.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block025
end
end
