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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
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
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block018Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock018.B0003

/-! Check gluing witnesses and assemble the verified table for block 018. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock018.B0000 -/
section
/- ENReplay.Batches.GluingBlock018.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows000From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v00114;v00802;v00057;v00200\
      \x3bv00141;v00765;v00138;v00823;v00256;v00839;v00411;v00941;v00348;v00904;v00348;v00904;\
      v00957;v00435;v00969;v00474;v01272;v00502;v01293;v01309"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v00114/m3;v00802/m239;v00057/m0;v00200/m12;v00141/m2;v00765/m239;v00138/m3;v00\
      823/m239;v00256/m13;v00839/m239;v00411/m14;v00941/m241;v00348/m14;v00904/m241;v00348/m15\
      \x3bv00904/m242;v00957/m241;v00435/m14;v00969/m241;v00474/m19;v01272/m345;v00502/m16;v01\
      293/m345;v01309/m345"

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
    3;v00489;v00610;v00575;v00540;v00658;v00634;v00141;v00765;v00031;v00167;v00119;v00749;v00141;v\
    00765;v00190;v00786;v00348;v00904;v00289;v00876;v00317;v00892;v00904;v00383;v00925;v00502;v012\
    93;v00474;v01272;v01309"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m\
      1;v00215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v\
      00017/m1;v00161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v0\
      0470/m20;v00513/m21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v0\
      0141/m2;v00765/m239;v00031/m1;v00167/m13;v00119/m4;v00749/m239;v00141/m7;v00765/m240;v00\
      190/m13;v00786/m239;v00348/m14;v00904/m241;v00289/m14;v00876/m241;v00317/m14;v00892/m241\
      \x3bv00904/m243;v00383/m14;v00925/m241;v00502/m16;v01293/m345;v00474/m20;v01272/m346;v01\
      309/m346"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows000From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v00127;v00817;v00063;v00210;v00153;v00780;v00151;v00834;\
    v00262;v00854;v00418;v00952;v00358;v00919;v00358;v00919;v00965;v00442;v00980;v00477;v01287;v00\
    509;v01304;v01324"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/m8;v0\
    0190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;v00200/m12;\
    v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;v00490/m21;v00514\
    /m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v00127/m3;v00817/m239;v00063/m0;v0\
    0210/m12;v00153/m2;v00780/m239;v00151/m3;v00834/m239;v00262/m13;v00854/m239;v00418/m14;v00952/\
    m241;v00358/m14;v00919/m241;v00358/m15;v00919/m242;v00965/m241;v00442/m14;v00980/m241;v00477/m\
    19;v01287/m345;v00509/m16;v01304/m345;v01324/m345"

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
    01578 v01807;v01599 v01819;v00727 v00942;v03811 v04098 v04816 v05616;v00153;v00780 v01324;v007\
    41 v00958;v03800 v04079 v04764 v05553;v00738 v00905;v03817 v04104 v04795 v05588;v00854 v01403;\
    v03823 v04109 v04822 v05637;v00952 v01631;v03854 v04180 v04886 v05780;v00919 v01572;v03843 v04\
    161 v04868 v05752;v00919 v01494;v03843 v04138 v04868 v05712;v03859 v04186 v04868 v05752;v0098\
    0 v01651;v03864 v04191 v04890 v05790;v01287 v01705;v04068 v04318 v07246 v07781;v01304 v01721;v\
    04074 v04324 v07252 v07788;v04079 v04330 v07226 v07755"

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
      819/m76;v00727/m238 v00942/m59;v03811/m1142 v04098/m1158 v04816/m1171 v05616/m1183;v0015\
      3/m2;v00780/m49 v01324/m67;v00741/m27 v00958/m59;v03800/m1142 v04079/m1158 v04764/m1171 \
      v05553/m1183;v00738/m238 v00905/m60;v03817/m1143 v04104/m1158 v04795/m1172 v05588/m1183;\
      v00854/m49 v01403/m67;v03823/m1142 v04109/m1158 v04822/m1171 v05637/m1183;v00952/m51 v01\
      631/m69;v03854/m1147 v04180/m1162 v04886/m1175 v05780/m1185;v00919/m51 v01572/m69;v03843\
      /m1147 v04161/m1162 v04868/m1173 v05752/m1184;v00919/m52 v01494/m69;v03843/m1149 v04138/\
      m1162 v04868/m1178 v05712/m1185;v03859/m1148 v04186/m1162 v04868/m1176 v05752/m1185;v009\
      80/m51 v01651/m69;v03864/m1147 v04191/m1162 v04890/m1173 v05790/m1185;v01287/m55 v01705/\
      m71;v04068/m1154 v04318/m1166 v07246/m1179 v07781/m1186;v01304/m55 v01721/m71;v04074/m11\
      54 v04324/m1166 v07252/m1179 v07788/m1186;v04079/m1155 v04330/m1166 v07226/m1180 v07755/\
      m1186"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows000From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v00153;v00780;v00040;v00173;v00130;v00760;v00153;v0\
      0780;v00196;v00797;v00358;v00919;v00299;v00887;v00324;v00900;v00919;v00393;v00936;v00509\
      \x3bv01304;v00477;v01287;v01324"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v00153/m2;v00780/m239;v00040/\
      m1;v00173/m13;v00130/m4;v00760/m239;v00153/m7;v00780/m240;v00196/m13;v00797/m239;v00358/\
      m14;v00919/m241;v00299/m14;v00887/m241;v00324/m14;v00900/m241;v00919/m243;v00393/m14;v00\
      936/m241;v00509/m16;v01304/m345;v00477/m20;v01287/m346;v01324/m346"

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
    v01807;v00741 v00958;v03800 v04079 v04764 v05553;v00130;v00760 v01287;v00730 v00944;v03795 v04\
    068 v04751 v05539;v00741 v00907;v03800 v04079 v04757 v05546;v00797 v01345;v03806 v04086 v0477\
    0 v05574;v00919 v01572;v03843 v04161 v04868 v05752;v00887 v01535;v03834 v04150 v04852 v05740;v\
    00900 v01477;v03839 v04132 v04863 v05705;v03843 v04161 v04858 v05747;v00936 v01593;v03849 v041\
    68 v04874 v05773;v01304 v01721;v04074 v04324 v07252 v07788;v01287 v01705;v04068 v04318 v07246 \
    v07781;v04079 v04330 v07226 v07755"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m6;v00\
    802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m65;v00904/m4\
    7 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;v00749/m49 v01272\
    /m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;v00892/m51 v01462/m69;v\
    00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;v01351/m56 v01738/m73;v01330/\
    m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;v01462/m58 v01759/m78;v01599/m58 v0\
    1819/m78;v01578/m58 v01807/m78;v00741/m27 v00958/m59;v03800/m1142 v04079/m1158 v04764/m1171 v0\
    5553/m1183;v00130/m4;v00760/m49 v01287/m67;v00730/m30 v00944/m61;v03795/m1142 v04068/m1158 v04\
    751/m1171 v05539/m1183;v00741/m34 v00907/m62;v03800/m1145 v04079/m1160 v04757/m1172 v05546/m11\
    83;v00797/m49 v01345/m67;v03806/m1142 v04086/m1158 v04770/m1171 v05574/m1183;v00919/m51 v01572\
    /m69;v03843/m1147 v04161/m1162 v04868/m1173 v05752/m1184;v00887/m51 v01535/m69;v03834/m1147 v0\
    4150/m1162 v04852/m1173 v05740/m1184;v00900/m51 v01477/m69;v03839/m1147 v04132/m1162 v04863/m1\
    173 v05705/m1185;v03843/m1151 v04161/m1164 v04858/m1174 v05747/m1185;v00936/m51 v01593/m69;v03\
    849/m1147 v04168/m1162 v04874/m1173 v05773/m1184;v01304/m55 v01721/m71;v04074/m1154 v04324/m11\
    66 v07252/m1179 v07788/m1186;v01287/m56 v01705/m73;v04068/m1156 v04318/m1168 v07246/m1181 v077\
    81/m1187;v04079/m1157 v04330/m1168 v07226/m1182 v07755/m1187"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows000From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541;v009\
    57 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;v00839 v01351;\
    v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v01309 v01710;v01388 v01\
    738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v01819;v01636 v01819;v0073\
    8 v00905;v03817 v04079 v04795 v05511;v00153;v00780 v01304;v00741 v00907;v03800 v04074 v04757 v\
    05497;v00738 v00893;v03817 v04079 v04789 v05504;v00854 v01366;v03823 v04092 v04802 v05532;v009\
    65 v01572;v03859 v04161 v04868 v05712;v00919 v01552;v03843 v04156 v04858 v05698;v00919 v01477;\
    v03843 v04132 v04858 v05693;v03859 v04161 v04863 v05705;v00980 v01614;v03864 v04174 v04880 v05\
    733;v01324 v01721;v04079 v04324 v07226 v07723;v01324 v01721;v04079 v04324 v07226 v07723;v0410\
    4 v04330 v07221 v07717"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m\
      64;v00839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m\
      66;v00969/m46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67\
      \x3bv00839/m50 v01351/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/\
      m70;v00969/m53 v01599/m70;v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/\
      m74;v01388/m56 v01738/m75;v01557/m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/\
      m79;v01636/m57 v01819/m79;v01636/m58 v01819/m80;v00738/m237 v00905/m59;v03817/m1142 v040\
      79/m1159 v04795/m1171 v05511/m1183;v00153/m7;v00780/m50 v01304/m67;v00741/m33 v00907/m61\
      \x3bv03800/m1144 v04074/m1158 v04757/m1171 v05497/m1183;v00738/m35 v00893/m59;v03817/m11\
      46 v04079/m1161 v04789/m1171 v05504/m1183;v00854/m50 v01366/m68;v03823/m1144 v04092/m115\
      9 v04802/m1171 v05532/m1183;v00965/m51 v01572/m70;v03859/m1147 v04161/m1163 v04868/m117\
      5 v05712/m1184;v00919/m53 v01552/m69;v03843/m1150 v04156/m1162 v04858/m1175 v05698/m1184\
      \x3bv00919/m54 v01477/m70;v03843/m1152 v04132/m1163 v04858/m1177 v05693/m1185;v03859/m11\
      53 v04161/m1165 v04863/m1175 v05705/m1184;v00980/m53 v01614/m70;v03864/m1150 v04174/m116\
      3 v04880/m1175 v05733/m1184;v01324/m55 v01721/m72;v04079/m1154 v04324/m1167 v07226/m117\
      9 v07723/m1186;v01324/m56 v01721/m75;v04079/m1156 v04324/m1170 v07226/m1181 v07723/m1187\
      \x3bv04104/m1154 v04330/m1169 v07221/m1179 v07717/m1186"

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
      0544;v00638;v00659;v00120;v00805;v00060;v00201;v00147;v00768;v00142;v00824;v00259;v00842\
      \x3bv00412;v00944;v00349;v00907;v00349;v00907;v00958;v00436;v00972;v00486;v01278;v00503;\
      v01296;v01315"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v00120/m3;v00805/m239;v00060/m0;v00201/m12;v00147/m2;v00768/m239;v00142/m5;v008\
    24/m240;v00259/m13;v00842/m239;v00412/m14;v00944/m241;v00349/m14;v00907/m241;v00349/m15;v00907\
    /m242;v00958/m243;v00436/m14;v00972/m241;v00486/m19;v01278/m345;v00503/m17;v01296/m346;v01315/\
    m345"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows008From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v01120 v0\
    2049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v02620;v0186\
    4 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v02565;v01351 v02662;v\
    02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v00750 v01273;v04694 v054\
    09 v07037 v07594;v00201;v01043 v02535;v00768 v01310;v04701 v05416 v07017 v07570;v00766 v01294;\
    v04706 v05421 v07044 v07601;v01058 v02542;v04720 v05435 v07064 v07616;v01839 v02635;v04751 v05\
    539 v07246 v07781;v01874 v02656;v04757 v05546 v07226 v07755;v01874 v02580;v04757 v05497 v0722\
    6 v07723;v04764 v05553 v07252 v07788;v01892 v02690;v04776 v05567 v07269 v07815;v01278 v02623;v\
    04990 v06207 v09744 v10276;v01336 v02699;v04994 v06214 v09747 v10281;v05001 v06221 v09747 v102\
    81"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v00750/m41 v01273/m151;v04694/m1188 v05409/m1204 v07037/m1213 v07594\
    /m1227;v00201/m8;v01043/m130 v02535/m167;v00768/m40 v01310/m151;v04701/m1188 v05416/m1205 v070\
    17/m1213 v07570/m1227;v00766/m41 v01294/m151;v04706/m1188 v05421/m1204 v07044/m1213 v07601/m12\
    27;v01058/m130 v02542/m169;v04720/m1188 v05435/m1204 v07064/m1213 v07616/m1227;v01839/m134 v02\
    635/m175;v04751/m1192 v05539/m1207 v07246/m1217 v07781/m1233;v01874/m134 v02656/m175;v04757/m1\
    192 v05546/m1207 v07226/m1217 v07755/m1233;v01874/m135 v02580/m175;v04757/m1193 v05497/m1207 v\
    07226/m1218 v07723/m1233;v04764/m1192 v05553/m1207 v07252/m1217 v07788/m1233;v01892/m134 v0269\
    0/m175;v04776/m1192 v05567/m1207 v07269/m1217 v07815/m1233;v01278/m143 v02623/m180;v04990/m120\
    2 v06207/m1210 v09744/m1223 v10276/m1238;v01336/m143 v02699/m180;v04994/m1201 v06214/m1210 v09\
    747/m1223 v10281/m1237;v05001/m1201 v06221/m1210 v09747/m1224 v10281/m1238"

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
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v001\
    47;v00768;v00032;v00170;v00120;v00750;v00142;v00766;v00193;v00787;v00349;v00907;v00290;v00877;\
    v00318;v00893;v00905;v00384;v00926;v00503;v01296;v00482;v01275;v01312"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052\
      /m0;v00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m\
      14;v00490/m17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m\
      24;v00635/m24;v00147/m2;v00768/m239;v00032/m1;v00170/m13;v00120/m6;v00750/m240;v00142/m7\
      \x3bv00766/m240;v00193/m13;v00787/m240;v00349/m14;v00907/m241;v00290/m14;v00877/m243;v00\
      318/m14;v00893/m243;v00905/m243;v00384/m14;v00926/m243;v00503/m17;v01296/m346;v00482/m20\
      \x3bv01275/m346;v01312/m346"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows008From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v02165;\
    v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717;v01975 v02\
    586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;v02107 v03034;v0223\
    9 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v00768 v01310;v04701 v05416 v07017 v07570;v\
    00236;v01003 v02516;v00805 v01373;v04694 v05409 v07011 v07564;v00824 v01310;v04706 v05421 v070\
    17 v07570;v01024 v02527;v04713 v05442 v07031 v07588;v01874 v02656;v04757 v05546 v07226 v07755;\
    v01964 v02732;v04782 v05581 v07215 v07749;v01982 v02601;v04789 v05504 v07221 v07717;v04795 v05\
    588 v07226 v07755;v02001 v02745;v04809 v05602 v07240 v07775;v01336 v02699;v04994 v06214 v0974\
    7 v10281;v01415 v02775;v05012 v06256 v09758 v10307;v05019 v06263 v09765 v10314"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v00768\
    /m40 v01310/m151;v04701/m1188 v05416/m1205 v07017/m1213 v07570/m1227;v00236/m8;v01003/m131 v02\
    516/m170;v00805/m40 v01373/m151;v04694/m1189 v05409/m1205 v07011/m1213 v07564/m1227;v00824/m4\
    1 v01310/m152;v04706/m1189 v05421/m1205 v07017/m1214 v07570/m1228;v01024/m131 v02527/m172;v047\
    13/m1189 v05442/m1205 v07031/m1213 v07588/m1227;v01874/m134 v02656/m175;v04757/m1192 v05546/m1\
    207 v07226/m1217 v07755/m1233;v01964/m134 v02732/m175;v04782/m1192 v05581/m1207 v07215/m1217 v\
    07749/m1233;v01982/m134 v02601/m175;v04789/m1192 v05504/m1207 v07221/m1217 v07717/m1233;v04795\
    /m1192 v05588/m1207 v07226/m1219 v07755/m1234;v02001/m134 v02745/m176;v04809/m1192 v05602/m120\
    7 v07240/m1217 v07775/m1233;v01336/m143 v02699/m180;v04994/m1201 v06214/m1210 v09747/m1223 v10\
    281/m1237;v01415/m143 v02775/m180;v05012/m1201 v06256/m1210 v09758/m1223 v10307/m1237;v05019/m\
    1201 v06263/m1210 v09765/m1223 v10314/m1238"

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
    ";;;;;;;;;;;v00823 v01975;v01141 v02107;v01259 v02181;v01217 v02128;v01183 v02218;v00184;v\
      01018 v02526;v00251;v01052 v02539;v01094 v02539;v01848 v02696;v01917 v02751;v01917 v0260\
      7;v01938 v02751;v01309 v02641;v01388 v02751;v01309 v02586;v01388 v02675;v02065 v03034;v0\
      2181 v03076;v02165 v02903;v02065 v02882;v02181 v02979;v00787 v01331;v04713 v05442 v0705\
      0 v07607;v00259;v01058 v02542;v00842 v01389;v04720 v05435 v07024 v07581;v00840 v01352;v0\
      4732 v05459 v07057 v07612;v01098 v02540;v04746 v05485 v07084 v07616;v01855 v02711;v0477\
      0 v05574 v07257 v07801;v01927 v02766;v04802 v05609 v07233 v07768;v01927 v02614;v04802 v0\
      5532 v07233 v07736;v04822 v05637 v07263 v07808;v01945 v02761;v04840 v05672 v07286 v07854\
      \x3bv01315 v02644;v05001 v06249 v09747 v10293;v01394 v02754;v05030 v06291 v09770 v10326;\
      v05051 v06326 v09781 v10340"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v00787/m41 v01331/m151;v0471\
    3/m1188 v05442/m1204 v07050/m1213 v07607/m1229;v00259/m9;v01058/m131 v02542/m170;v00842/m40 v0\
    1389/m151;v04720/m1189 v05435/m1205 v07024/m1213 v07581/m1227;v00840/m41 v01352/m152;v04732/m1\
    188 v05459/m1205 v07057/m1214 v07612/m1229;v01098/m130 v02540/m172;v04746/m1188 v05485/m1205 v\
    07084/m1213 v07616/m1229;v01855/m134 v02711/m175;v04770/m1192 v05574/m1207 v07257/m1217 v07801\
    /m1233;v01927/m134 v02766/m175;v04802/m1192 v05609/m1207 v07233/m1217 v07768/m1233;v01927/m13\
    5 v02614/m176;v04802/m1193 v05532/m1207 v07233/m1218 v07736/m1233;v04822/m1192 v05637/m1207 v0\
    7263/m1219 v07808/m1234;v01945/m134 v02761/m176;v04840/m1192 v05672/m1207 v07286/m1217 v07854/\
    m1233;v01315/m143 v02644/m180;v05001/m1202 v06249/m1210 v09747/m1225 v10293/m1237;v01394/m143 \
    v02754/m180;v05030/m1201 v06291/m1210 v09770/m1223 v10326/m1237;v05051/m1202 v06326/m1210 v097\
    81/m1224 v10340/m1238"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock018.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows008From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v00877 v01521;v04782 v05581 v07155 v07678;v00349;v01874 v02656;v00907 \
    v01558;v04757 v05546 v07135 v07654;v00905 v01542;v04795 v05588 v07162 v07685;v01927 v02766;v04\
    802 v05609 v07182 v07700;v02431 v02939;v04852 v05740 v07356 v07981;v02445 v02954;v04858 v0574\
    7 v07336 v07955;v02445 v02834;v04858 v05698 v07336 v07923;v04868 v05752 v07362 v07988;v02488 v\
    02994;v04880 v05766 v07379 v08015;v02559 v03104;v05490 v06655 v09855 v10474;v02580 v03141;v054\
    97 v06668 v09862 v10481;v05511 v06675 v09869 v10488"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v00877/m119 v01521/m153;v04782/m1190 v05581/m1206 \
    v07155/m1215 v07678/m1230;v00349/m10;v01874/m132 v02656/m173;v00907/m42 v01558/m153;v04757/m11\
    90 v05546/m1206 v07135/m1215 v07654/m1230;v00905/m119 v01542/m153;v04795/m1190 v05588/m1206 v0\
    7162/m1215 v07685/m1230;v01927/m132 v02766/m173;v04802/m1190 v05609/m1206 v07182/m1215 v07700/\
    m1230;v02431/m136 v02939/m177;v04852/m1194 v05740/m1208 v07356/m1220 v07981/m1235;v02445/m138 \
    v02954/m178;v04858/m1196 v05747/m1209 v07336/m1220 v07955/m1235;v02445/m137 v02834/m177;v04858\
    /m1195 v05698/m1208 v07336/m1221 v07923/m1235;v04868/m1194 v05752/m1208 v07362/m1220 v07988/m1\
    235;v02488/m136 v02994/m177;v04880/m1194 v05766/m1208 v07379/m1220 v08015/m1235;v02559/m146 v0\
    3104/m181;v05490/m1203 v06655/m1211 v09855/m1226 v10474/m1239;v02580/m145 v03141/m181;v05497/m\
    1203 v06668/m1211 v09862/m1226 v10481/m1239;v05511/m1203 v06675/m1211 v09869/m1226 v10488/m123\
    9"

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
    000 v03480;v00907 v01558;v04757 v05546 v07135 v07654;v00412;v01839 v02635;v00944 v01621;v0475\
    1 v05539 v07129 v07648;v00958 v01558;v04764 v05553 v07135 v07654;v01855 v02711;v04770 v05574 v\
    07149 v07672;v02445 v02954;v04858 v05747 v07336 v07955;v02431 v02939;v04852 v05740 v07325 v079\
    49;v02457 v02855;v04863 v05705 v07331 v07917;v04868 v05752 v07336 v07955;v02472 v03015;v04874 \
    v05773 v07350 v07975;v02580 v03141;v05497 v06668 v09862 v10481;v02635 v03229;v05539 v06710 v09\
    904 v10530;v05553 v06716 v09911 v10537"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v00329/m1\
    0;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m173;v02436/m1\
    38 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v03000/m178;v02565/\
    m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696/m145 v03234/m181;v0281\
    9/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m186;v02958/m149 v03422/m188;v03\
    000/m149 v03480/m186;v00907/m42 v01558/m153;v04757/m1190 v05546/m1206 v07135/m1215 v07654/m123\
    0;v00412/m10;v01839/m132 v02635/m173;v00944/m42 v01621/m153;v04751/m1190 v05539/m1206 v07129/m\
    1215 v07648/m1230;v00958/m119 v01558/m154;v04764/m1190 v05553/m1206 v07135/m1216 v07654/m1231;\
    v01855/m132 v02711/m173;v04770/m1190 v05574/m1206 v07149/m1215 v07672/m1230;v02445/m138 v02954\
    /m178;v04858/m1196 v05747/m1209 v07336/m1220 v07955/m1235;v02431/m138 v02939/m178;v04852/m119\
    6 v05740/m1209 v07325/m1220 v07949/m1235;v02457/m138 v02855/m177;v04863/m1196 v05705/m1208 v07\
    331/m1220 v07917/m1235;v04868/m1196 v05752/m1209 v07336/m1222 v07955/m1236;v02472/m138 v03015/\
    m178;v04874/m1196 v05773/m1209 v07350/m1220 v07975/m1235;v02580/m145 v03141/m181;v05497/m1203 \
    v06668/m1211 v09862/m1226 v10481/m1239;v02635/m145 v03229/m181;v05539/m1203 v06710/m1211 v0990\
    4/m1226 v10530/m1239;v05553/m1203 v06716/m1211 v09911/m1226 v10537/m1239"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows008From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v01917 v02\
    607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v03126;v0267\
    5 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409;v02979 v03422;v\
    00893 v01463;v04789 v05504 v07109 v07637;v00349;v01874 v02580;v00907 v01484;v04757 v05497 v071\
    03 v07631;v00905 v01463;v04795 v05511 v07109 v07637;v01927 v02614;v04802 v05532 v07123 v07644;\
    v02457 v02855;v04863 v05705 v07308 v07885;v02445 v02834;v04858 v05698 v07302 v07879;v02445 v02\
    815;v04858 v05693 v07302 v07873;v04868 v05712 v07308 v07885;v02488 v02918;v04880 v05733 v0732\
    0 v07905;v02601 v03121;v05504 v06662 v09806 v10418;v02656 v03141;v05546 v06668 v09813 v10425;v\
    05588 v06675 v09820 v10432"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v025\
      86/m173;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m1\
      78;v02436/m140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v\
      03110/m181;v02641/m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v0284\
      0/m149 v03356/m186;v02945/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m1\
      87;v02979/m150 v03422/m187;v00893/m119 v01463/m153;v04789/m1190 v05504/m1206 v07109/m121\
      5 v07637/m1230;v00349/m11;v01874/m133 v02580/m173;v00907/m120 v01484/m153;v04757/m1191 v\
      05497/m1206 v07103/m1215 v07631/m1230;v00905/m121 v01463/m154;v04795/m1191 v05511/m1206 \
      v07109/m1216 v07637/m1231;v01927/m133 v02614/m174;v04802/m1191 v05532/m1206 v07123/m121\
      5 v07644/m1230;v02457/m136 v02855/m178;v04863/m1194 v05705/m1209 v07308/m1220 v07885/m12\
      35;v02445/m140 v02834/m178;v04858/m1198 v05698/m1209 v07302/m1220 v07879/m1235;v02445/m1\
      42 v02815/m178;v04858/m1200 v05693/m1209 v07302/m1221 v07873/m1235;v04868/m1199 v05712/m\
      1209 v07308/m1222 v07885/m1236;v02488/m141 v02918/m178;v04880/m1199 v05733/m1209 v07320/\
      m1220 v07905/m1235;v02601/m145 v03121/m181;v05504/m1203 v06662/m1211 v09806/m1226 v10418\
      /m1239;v02656/m145 v03141/m182;v05546/m1203 v06668/m1212 v09813/m1226 v10425/m1239;v0558\
      8/m1203 v06675/m1212 v09820/m1226 v10432/m1239"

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
    1 v03246;v02882 v03443;v02979 v03492;v02903 v03323;v03034 v03443;v03076 v03492;v00926 v01579;v\
    04809 v05602 v07168 v07691;v00436;v01892 v02690;v00972 v01637;v04776 v05567 v07142 v07665;v009\
    70 v01600;v04828 v05630 v07175 v07696;v01945 v02761;v04840 v05672 v07202 v07700;v02472 v03015;\
    v04874 v05773 v07367 v08001;v02488 v02994;v04880 v05766 v07343 v07968;v02488 v02918;v04880 v05\
    733 v07343 v07936;v04890 v05790 v07373 v08008;v02510 v03085;v04900 v05816 v07396 v08054;v0259\
    6 v03212;v05525 v06703 v09876 v10502;v02690 v03257;v05567 v06735 v09918 v10551;v05630 v06760 v\
    09953 v10593"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v00926/m119 v01579/m153;v\
    04809/m1190 v05602/m1206 v07168/m1215 v07691/m1230;v00436/m10;v01892/m132 v02690/m173;v00972/m\
    42 v01637/m153;v04776/m1190 v05567/m1206 v07142/m1215 v07665/m1230;v00970/m119 v01600/m154;v04\
    828/m1190 v05630/m1206 v07175/m1216 v07696/m1231;v01945/m132 v02761/m174;v04840/m1190 v05672/m\
    1206 v07202/m1215 v07700/m1232;v02472/m136 v03015/m177;v04874/m1194 v05773/m1208 v07367/m1220 \
    v08001/m1235;v02488/m138 v02994/m178;v04880/m1196 v05766/m1209 v07343/m1220 v07968/m1235;v0248\
    8/m139 v02918/m177;v04880/m1197 v05733/m1208 v07343/m1221 v07936/m1235;v04890/m1194 v05790/m12\
    09 v07373/m1222 v08008/m1236;v02510/m138 v03085/m178;v04900/m1196 v05816/m1209 v07396/m1220 v0\
    8054/m1235;v02596/m146 v03212/m181;v05525/m1203 v06703/m1211 v09876/m1226 v10502/m1239;v02690/\
    m145 v03257/m181;v05567/m1203 v06735/m1211 v09918/m1226 v10551/m1239;v05630/m1203 v06760/m121\
    1 v09953/m1226 v10593/m1239"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows016From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v00115;v00812;v00058;v00206;v00144;v00775;v001\
    39;v00830;v00266;v00849;v00414;v00947;v00354;v00914;v00351;v00910;v00961;v00438;v00975;v00482;\
    v01275;v00503;v01296;v01312"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v00115/m3;v00812/m239;v00058/m0;v00206/m12;v00144/m2;v00775/m239;v0013\
    9/m3;v00830/m239;v00266/m12;v00849/m239;v00414/m15;v00947/m242;v00354/m14;v00914/m241;v00351/m\
    15;v00910/m242;v00961/m242;v00438/m15;v00975/m242;v00482/m19;v01275/m345;v00503/m16;v01296/m34\
    5;v01312/m345"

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
    055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v00812 v01375;v03882 v04514 v0504\
    4 v06298;v00206;v00793 v01859;v00775 v01315;v03876 v04497 v05001 v06221;v00830 v01312;v03888 v\
    04520 v05019 v06263;v00849 v01932;v03893 v04525 v05051 v06326;v01253 v02160;v04023 v04596 v056\
    16 v06741;v01156 v02080;v03979 v04571 v05511 v06675;v01198 v02080;v04004 v04571 v05588 v06675;\
    v04030 v04602 v05553 v06716;v01227 v02176;v04036 v04607 v05630 v06760;v01415 v02775;v05012 v06\
    256 v09758 v10307;v01336 v02699;v04994 v06214 v09747 v10281;v05019 v06263 v09765 v10314"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v00812/m239 v01375/m268;v03882/m1240 v04514/m1255 v05044/m\
    1275 v06298/m1285;v00206/m12;v00793/m253 v01859/m281;v00775/m239 v01315/m267;v03876/m1240 v044\
    97/m1255 v05001/m1275 v06221/m1285;v00830/m239 v01312/m268;v03888/m1240 v04520/m1255 v05019/m1\
    275 v06263/m1285;v00849/m254 v01932/m282;v03893/m1243 v04525/m1256 v05051/m1276 v06326/m1285;v\
    01253/m255 v02160/m283;v04023/m1247 v04596/m1262 v05616/m1278 v06741/m1287;v01156/m255 v02080/\
    m283;v03979/m1247 v04571/m1262 v05511/m1278 v06675/m1287;v01198/m255 v02080/m284;v04004/m1247 \
    v04571/m1263 v05588/m1278 v06675/m1288;v04030/m1247 v04602/m1262 v05553/m1278 v06716/m1287;v01\
    227/m256 v02176/m283;v04036/m1247 v04607/m1262 v05630/m1278 v06760/m1287;v01415/m259 v02775/m2\
    91;v05012/m1252 v06256/m1272 v09758/m1281 v10307/m1291;v01336/m259 v02699/m291;v04994/m1252 v0\
    6214/m1272 v09747/m1281 v10281/m1291;v05019/m1252 v06263/m1272 v09765/m1281 v10314/m1292"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows016From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v00144;v00775;v00034;v00177;v00123;v00756;v0014\
      4;v00775;v00206;v00793;v00354;v00914;v00295;v00883;v00320;v00896;v00914;v00389;v00932;v0\
      0503;v01296;v00486;v01278;v01315"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373/m14;\
    v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v00659/m25;v0063\
    8/m24;v00144/m2;v00775/m239;v00034/m1;v00177/m12;v00123/m4;v00756/m239;v00144/m7;v00775/m240;v\
    00206/m13;v00793/m239;v00354/m14;v00914/m241;v00295/m14;v00883/m241;v00320/m15;v00896/m242;v00\
    914/m243;v00389/m14;v00932/m241;v00503/m16;v01296/m345;v00486/m20;v01278/m346;v01315/m346"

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
    02086 v02861;v02128 v02958;v02049 v02861;v00775 v01315;v03876 v04497 v05001 v06221;v00177;v007\
    56 v01843;v00756 v01278;v03873 v04492 v04990 v06207;v00775 v01296;v03876 v04497 v04994 v06214;\
    v00775 v01879;v03876 v04503 v05001 v06249;v01156 v02080;v03979 v04571 v05511 v06675;v01114 v02\
    043;v03967 v04560 v05490 v06655;v01135 v02060;v03973 v04566 v05504 v06662;v03979 v04571 v0549\
    7 v06668;v01130 v02101;v03986 v04578 v05525 v06703;v01336 v02699;v04994 v06214 v09747 v10281;v\
    01278 v02623;v04990 v06207 v09744 v10276;v05001 v06221 v09747 v10281"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v00775/m239 v01315/m267;v03876/m1240 v04497/m1255 v05001/m127\
      5 v06221/m1285;v00177/m12;v00756/m253 v01843/m281;v00756/m239 v01278/m267;v03873/m1242 v\
      04492/m1255 v04990/m1276 v06207/m1285;v00775/m240 v01296/m268;v03876/m1241 v04497/m1257 \
      v04994/m1275 v06214/m1285;v00775/m254 v01879/m282;v03876/m1243 v04503/m1256 v05001/m127\
      6 v06249/m1285;v01156/m255 v02080/m283;v03979/m1247 v04571/m1262 v05511/m1278 v06675/m12\
      87;v01114/m256 v02043/m283;v03967/m1247 v04560/m1262 v05490/m1278 v06655/m1287;v01135/m2\
      55 v02060/m283;v03973/m1247 v04566/m1262 v05504/m1278 v06662/m1287;v03979/m1248 v04571/m\
      1264 v05497/m1278 v06668/m1287;v01130/m256 v02101/m283;v03986/m1247 v04578/m1262 v05525/\
      m1278 v06703/m1287;v01336/m259 v02699/m291;v04994/m1252 v06214/m1272 v09747/m1281 v10281\
      /m1291;v01278/m259 v02623/m291;v04990/m1253 v06207/m1272 v09744/m1281 v10276/m1292;v0500\
      1/m1252 v06221/m1272 v09747/m1282 v10281/m1292"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows016From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218\
      \x3bv01388 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;\
      v02165 v02903;v02181 v02979;v02065 v02882;v00849 v01394;v03893 v04525 v05030 v06305;v002\
      06;v00775 v01879;v00793 v01336;v03876 v04503 v04994 v06228;v00849 v01354;v03893 v04525 v\
      05026 v06270;v00830 v01986;v03888 v04544 v05019 v06354;v01266 v02196;v04043 v04613 v0562\
      3 v06747;v01151 v02122;v03992 v04584 v05518 v06682;v01232 v02143;v04017 v04590 v05595 v0\
      6689;v04043 v04613 v05560 v06722;v01193 v02233;v04056 v04625 v05651 v06786;v01394 v02754\
      \x3bv05030 v06291 v09770 v10326;v01315 v02644;v05001 v06249 v09747 v10293;v05051 v06326 \
      v09781 v10340"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m2\
      83;v01217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v\
      02641/m291;v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v0206\
      5/m263 v03034/m296;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m2\
      96;v00849/m239 v01394/m267;v03893/m1242 v04525/m1255 v05030/m1276 v06305/m1285;v00206/m1\
      3;v00775/m253 v01879/m281;v00793/m239 v01336/m267;v03876/m1242 v04503/m1255 v04994/m127\
      6 v06228/m1285;v00849/m240 v01354/m268;v03893/m1244 v04525/m1257 v05026/m1276 v06270/m12\
      85;v00830/m253 v01986/m281;v03888/m1242 v04544/m1255 v05019/m1276 v06354/m1285;v01266/m2\
      56 v02196/m283;v04043/m1247 v04613/m1262 v05623/m1278 v06747/m1287;v01151/m256 v02122/m2\
      83;v03992/m1247 v04584/m1262 v05518/m1278 v06682/m1287;v01232/m255 v02143/m284;v04017/m1\
      247 v04590/m1263 v05595/m1278 v06689/m1288;v04043/m1248 v04613/m1264 v05560/m1278 v06722\
      /m1287;v01193/m256 v02233/m283;v04056/m1247 v04625/m1262 v05651/m1278 v06786/m1287;v0139\
      4/m259 v02754/m291;v05030/m1252 v06291/m1272 v09770/m1281 v10326/m1291;v01315/m259 v0264\
      4/m291;v05001/m1253 v06249/m1272 v09747/m1283 v10293/m1291;v05051/m1253 v06326/m1272 v09\
      781/m1282 v10340/m1292"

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
      3000 v03480;v02958 v03422;v00947 v01623;v04023 v04596 v05339 v06550;v00354;v01156 v02080\
      \x3bv00914 v01563;v03979 v04571 v05234 v06473;v00961 v01560;v04030 v04602 v05311 v06515;\
      v01266 v02196;v04043 v04613 v05353 v06578;v01631 v02368;v04180 v04669 v05780 v06941;v014\
      94 v02319;v04138 v04652 v05712 v06875;v01572 v02319;v04161 v04652 v05752 v06875;v04186 v\
      04674 v05752 v06916;v01651 v02383;v04191 v04678 v05790 v06960;v02635 v03229;v05539 v0671\
      0 v09904 v10530;v02580 v03141;v05497 v06668 v09862 v10481;v05553 v06716 v09911 v10537"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v00947/m242 v01623/m\
      270;v04023/m1245 v04596/m1258 v05339/m1277 v06550/m1286;v00354/m14;v01156/m820 v02080/m8\
      25;v00914/m241 v01563/m269;v03979/m1245 v04571/m1258 v05234/m1277 v06473/m1286;v00961/m2\
      42 v01560/m270;v04030/m1245 v04602/m1258 v05311/m1277 v06515/m1286;v01266/m862 v02196/m8\
      25;v04043/m1245 v04613/m1258 v05353/m1277 v06578/m1286;v01631/m257 v02368/m285;v04180/m1\
      249 v04669/m1265 v05780/m1279 v06941/m1289;v01494/m257 v02319/m285;v04138/m1249 v04652/m\
      1265 v05712/m1279 v06875/m1289;v01572/m258 v02319/m288;v04161/m1250 v04652/m1268 v05752/\
      m1280 v06875/m1290;v04186/m1249 v04674/m1265 v05752/m1279 v06916/m1289;v01651/m258 v0238\
      3/m286;v04191/m1250 v04678/m1266 v05790/m1279 v06960/m1289;v02635/m261 v03229/m292;v0553\
      9/m1254 v06710/m1273 v09904/m1284 v10530/m1293;v02580/m261 v03141/m292;v05497/m1254 v066\
      68/m1273 v09862/m1284 v10481/m1293;v05553/m1254 v06716/m1273 v09911/m1284 v10537/m1293"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows016From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v030\
      89;v02607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v\
      02861 v03393;v00914 v01563;v03979 v04571 v05234 v06473;v00295;v01114 v02043;v00883 v0152\
      6;v03967 v04560 v05213 v06459;v00914 v01544;v03979 v04571 v05227 v06466;v01151 v02122;v0\
      3992 v04584 v05248 v06501;v01494 v02319;v04138 v04652 v05712 v06875;v01457 v02287;v0412\
      7 v04642 v05686 v06855;v01477 v02303;v04132 v04647 v05705 v06862;v04138 v04652 v05698 v0\
      6868;v01514 v02339;v04144 v04658 v05726 v06903;v02580 v03141;v05497 v06668 v09862 v10481\
      \x3bv02559 v03104;v05490 v06655 v09855 v10474;v05511 v06675 v09869 v10488"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v00914/m241 v01563/m269;v03979/m1245 v04571/m1258 v05234/m1277 v06\
    473/m1286;v00295/m14;v01114/m862 v02043/m825;v00883/m241 v01526/m269;v03967/m1245 v04560/m125\
    8 v05213/m1277 v06459/m1286;v00914/m243 v01544/m270;v03979/m1246 v04571/m1260 v05227/m1277 v06\
    466/m1286;v01151/m862 v02122/m825;v03992/m1245 v04584/m1258 v05248/m1277 v06501/m1286;v01494/m\
    257 v02319/m285;v04138/m1249 v04652/m1265 v05712/m1279 v06875/m1289;v01457/m257 v02287/m285;v0\
    4127/m1249 v04642/m1265 v05686/m1279 v06855/m1289;v01477/m258 v02303/m286;v04132/m1250 v04647/\
    m1266 v05705/m1279 v06862/m1289;v04138/m1251 v04652/m1270 v05698/m1279 v06868/m1289;v01514/m25\
    8 v02339/m286;v04144/m1250 v04658/m1266 v05726/m1279 v06903/m1289;v02580/m261 v03141/m292;v054\
    97/m1254 v06668/m1273 v09862/m1284 v10481/m1293;v02559/m262 v03104/m292;v05490/m1254 v06655/m1\
    273 v09855/m1284 v10474/m1293;v05511/m1254 v06675/m1273 v09869/m1284 v10488/m1293"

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
    02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;v00910 v014\
    86;v04004 v04571 v05276 v06424;v00320;v01135 v02060;v00896 v01468;v03973 v04566 v05220 v06410;\
    v00910 v01465;v04004 v04571 v05269 v06417;v01232 v02143;v04017 v04590 v05290 v06452;v01572 v02\
    319;v04161 v04652 v05712 v06830;v01477 v02303;v04132 v04647 v05693 v06817;v01552 v02303;v0415\
    6 v04647 v05698 v06817;v04161 v04652 v05705 v06824;v01614 v02356;v04174 v04664 v05733 v06849;v\
    02656 v03141;v05546 v06668 v09813 v10425;v02601 v03121;v05504 v06662 v09806 v10418;v05588 v066\
    75 v09820 v10432"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v00910/m242 v01486/m270;v04004/m1245 v04571/m1259 v05276/m1277 v06\
      424/m1286;v00320/m15;v01135/m820 v02060/m825;v00896/m242 v01468/m269;v03973/m1245 v04566\
      /m1258 v05220/m1277 v06410/m1286;v00910/m244 v01465/m270;v04004/m1246 v04571/m1261 v0526\
      9/m1277 v06417/m1286;v01232/m820 v02143/m826;v04017/m1245 v04590/m1259 v05290/m1277 v064\
      52/m1286;v01572/m257 v02319/m287;v04161/m1249 v04652/m1267 v05712/m1280 v06830/m1289;v01\
      477/m257 v02303/m285;v04132/m1249 v04647/m1265 v05693/m1279 v06817/m1289;v01552/m257 v02\
      303/m289;v04156/m1249 v04647/m1269 v05698/m1280 v06817/m1290;v04161/m1251 v04652/m1271 v\
      05705/m1280 v06824/m1289;v01614/m257 v02356/m287;v04174/m1249 v04664/m1267 v05733/m1280 \
      v06849/m1289;v02656/m261 v03141/m293;v05546/m1254 v06668/m1274 v09813/m1284 v10425/m1293\
      \x3bv02601/m261 v03121/m292;v05504/m1254 v06662/m1273 v09806/m1284 v10418/m1293;v05588/m\
      1254 v06675/m1274 v09820/m1284 v10432/m1293"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows016From000
end
end
end

/- ENReplay.Batches.GluingBlock018.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows024From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v0\
      3197;v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v00975 v01642\
      \x3bv04036 v04607 v05346 v06557;v00389;v01130 v02101;v00932 v01584;v03986 v04578 v05241 \
      v06480;v00975 v01602;v04036 v04607 v05318 v06522;v01193 v02233;v04056 v04625 v05374 v066\
      06;v01651 v02383;v04191 v04678 v05785 v06947;v01514 v02339;v04144 v04658 v05719 v06882;v\
      01614 v02356;v04174 v04664 v05759 v06889;v04191 v04678 v05759 v06922;v01689 v02415;v0420\
      4 v04689 v05802 v06986;v02690 v03257;v05567 v06735 v09918 v10551;v02596 v03212;v05525 v0\
      6703 v09876 v10502;v05630 v06760 v09953 v10593"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v0319\
      7/m292;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m2\
      65 v03443/m297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v\
      00975/m242 v01642/m269;v04036/m1245 v04607/m1258 v05346/m1277 v06557/m1286;v00389/m14;v0\
      1130/m862 v02101/m825;v00932/m241 v01584/m269;v03986/m1245 v04578/m1258 v05241/m1277 v06\
      480/m1286;v00975/m244 v01602/m270;v04036/m1246 v04607/m1260 v05318/m1277 v06522/m1286;v0\
      1193/m862 v02233/m825;v04056/m1245 v04625/m1258 v05374/m1277 v06606/m1286;v01651/m257 v0\
      2383/m285;v04191/m1249 v04678/m1265 v05785/m1279 v06947/m1289;v01514/m257 v02339/m285;v0\
      4144/m1249 v04658/m1265 v05719/m1279 v06882/m1289;v01614/m258 v02356/m288;v04174/m1250 v\
      04664/m1268 v05759/m1280 v06889/m1290;v04191/m1251 v04678/m1270 v05759/m1279 v06922/m128\
      9;v01689/m257 v02415/m285;v04204/m1249 v04689/m1265 v05802/m1279 v06986/m1289;v02690/m26\
      1 v03257/m292;v05567/m1254 v06735/m1273 v09918/m1284 v10551/m1293;v02596/m262 v03212/m29\
      2;v05525/m1254 v06703/m1273 v09876/m1284 v10502/m1293;v05630/m1254 v06760/m1273 v09953/m\
      1284 v10593/m1293"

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
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v01275 v01695;v05012 v0625\
      6 v07438 v07841;v00503;v01336 v02699;v01296 v01713;v04994 v06214 v07413 v07828;v01312 v0\
      1711;v05019 v06263 v07445 v07848;v01394 v02754;v05030 v06291 v07462 v07854;v02635 v03229\
      \x3bv05539 v06710 v07781 v08107;v02580 v03141;v05497 v06668 v07723 v08078;v02656 v03141;\
      v05546 v06668 v07755 v08078;v05553 v06716 v07788 v08113;v02690 v03257;v05567 v06735 v078\
      15 v08127;v01698 v03219;v07407 v09088 v10929 v11196;v01730 v03235;v07420 v09094 v10933 v\
      11203;v07432 v09099 v10939 v11209"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v01275/m345 v01695/m376;v05012/m1312 v062\
    56/m1322 v07438/m1332 v07841/m1351;v00503/m16;v01336/m863 v02699/m870;v01296/m345 v01713/m375;\
    v04994/m1312 v06214/m1322 v07413/m1332 v07828/m1351;v01312/m345 v01711/m376;v05019/m1312 v0626\
    3/m1322 v07445/m1332 v07848/m1351;v01394/m863 v02754/m870;v05030/m1312 v06291/m1322 v07462/m13\
    32 v07854/m1351;v02635/m1294 v03229/m1302;v05539/m1315 v06710/m1324 v07781/m1338 v08107/m1355;\
    v02580/m1294 v03141/m1302;v05497/m1315 v06668/m1324 v07723/m1338 v08078/m1355;v02656/m1294 v03\
    141/m1303;v05546/m1315 v06668/m1325 v07755/m1338 v08078/m1356;v05553/m1315 v06716/m1324 v07788\
    /m1338 v08113/m1355;v02690/m1294 v03257/m1302;v05567/m1315 v06735/m1324 v07815/m1338 v08127/m1\
    355;v01698/m357 v03219/m398;v07407/m1318 v09088/m1328 v10929/m1346 v11196/m1363;v01730/m357 v0\
    3235/m398;v07420/m1318 v09094/m1328 v10933/m1342 v11203/m1363;v07432/m1318 v09099/m1328 v10939\
    /m1342 v11209/m1363"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows024From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 \
      v03603;v03197 v03561;v03163 v03582;v03110 v03561;v01296 v01713;v04994 v06214 v07413 v078\
      28;v00486;v01278 v02623;v01278 v01698;v04990 v06207 v07407 v07822;v01315 v01713;v05001 v\
      06221 v07413 v07828;v01315 v02644;v05001 v06249 v07432 v07835;v02580 v03141;v05497 v0666\
      8 v07723 v08078;v02559 v03104;v05490 v06655 v07711 v08067;v02601 v03121;v05504 v06662 v0\
      7717 v08073;v05511 v06675 v07723 v08078;v02596 v03212;v05525 v06703 v07743 v08101;v0173\
      0 v03235;v07420 v09094 v10933 v11203;v01698 v03219;v07407 v09088 v10929 v11196;v07432 v0\
      9099 v10939 v11209"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v01296/m345 v01713/m375;v04994/m1312 v06214/m1322 v07413/m1332 v\
    07828/m1351;v00486/m20;v01278/m863 v02623/m870;v01278/m346 v01698/m377;v04990/m1313 v06207/m13\
    22 v07407/m1332 v07822/m1351;v01315/m346 v01713/m380;v05001/m1312 v06221/m1322 v07413/m1333 v0\
    7828/m1352;v01315/m863 v02644/m870;v05001/m1313 v06249/m1322 v07432/m1332 v07835/m1351;v02580/\
    m1294 v03141/m1302;v05497/m1315 v06668/m1324 v07723/m1338 v08078/m1355;v02559/m1295 v03104/m13\
    02;v05490/m1315 v06655/m1324 v07711/m1338 v08067/m1355;v02601/m1294 v03121/m1302;v05504/m1315 \
    v06662/m1324 v07717/m1338 v08073/m1355;v05511/m1315 v06675/m1324 v07723/m1339 v08078/m1357;v02\
    596/m1295 v03212/m1302;v05525/m1315 v06703/m1324 v07743/m1338 v08101/m1355;v01730/m357 v03235/\
    m398;v07420/m1318 v09094/m1328 v10933/m1342 v11203/m1363;v01698/m359 v03219/m400;v07407/m1319 \
    v09088/m1329 v10929/m1347 v11196/m1364;v07432/m1319 v09099/m1329 v10939/m1343 v11209/m1364"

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
    82;v03126 v03561;v03176 v03582;v01333 v01727;v05037 v06284 v07451 v07801;v00519;v01357 v02665;\
    v01357 v01741;v05008 v06242 v07425 v07794;v01391 v01739;v05055 v06319 v07457 v07808;v01391 v02\
    681;v05055 v06389 v07462 v07815;v02711 v03241;v05574 v06729 v07801 v08118;v02614 v03191;v0553\
    2 v06696 v07736 v08094;v02766 v03191;v05609 v06696 v07768 v08094;v05637 v06754 v07808 v08123;v\
    02761 v03253;v05672 v06799 v07854 v08127;v01713 v03127;v07413 v09111 v10933 v11135;v01741 v031\
    77;v07425 v09118 v10946 v11142;v07462 v09135 v10949 v11149"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v03616/\
    m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176/m368 v0358\
    2/m407;v01333/m345 v01727/m376;v05037/m1312 v06284/m1322 v07451/m1332 v07801/m1351;v00519/m21;\
    v01357/m863 v02665/m870;v01357/m346 v01741/m381;v05008/m1313 v06242/m1322 v07425/m1332 v07794/\
    m1351;v01391/m345 v01739/m378;v05055/m1312 v06319/m1322 v07457/m1333 v07808/m1351;v01391/m864 \
    v02681/m869;v05055/m1313 v06389/m1322 v07462/m1334 v07815/m1351;v02711/m1294 v03241/m1304;v055\
    74/m1315 v06729/m1324 v07801/m1338 v08118/m1355;v02614/m1295 v03191/m1302;v05532/m1315 v06696/\
    m1324 v07736/m1338 v08094/m1355;v02766/m1294 v03191/m1303;v05609/m1315 v06696/m1325 v07768/m13\
    38 v08094/m1356;v05637/m1315 v06754/m1324 v07808/m1339 v08123/m1357;v02761/m1295 v03253/m1304;\
    v05672/m1315 v06799/m1324 v07854/m1338 v08127/m1358;v01713/m1298 v03127/m398;v07413/m1318 v091\
    11/m1328 v10933/m1346 v11135/m1363;v01741/m1298 v03177/m398;v07425/m1319 v09118/m1329 v10946/m\
    1348 v11142/m1363;v07462/m1318 v09135/m1328 v10949/m1344 v11149/m1363"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows024From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v0317\
      6 v03582;v03126 v03561;v01354 v01741;v05026 v06270 v07425 v07736;v00503;v01296 v02568;v0\
      1336 v01730;v04994 v06228 v07420 v07730;v01394 v01741;v05030 v06305 v07425 v07736;v0131\
      2 v02589;v05019 v06354 v07432 v07743;v02669 v03186;v05560 v06722 v07794 v08094;v02575 v0\
      3157;v05518 v06682 v07730 v08085;v02685 v03170;v05595 v06689 v07762 v08090;v05623 v0674\
      7 v07794 v08094;v02651 v03207;v05651 v06786 v07835 v08101;v01741 v03177;v07425 v09118 v1\
      0946 v11142;v01713 v03127;v07413 v09111 v10933 v11135;v07462 v09135 v10949 v11149"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v\
      03616/m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v0135\
      4/m345 v01741/m375;v05026/m1313 v06270/m1322 v07425/m1334 v07736/m1351;v00503/m22;v01296\
      /m864 v02568/m870;v01336/m346 v01730/m377;v04994/m1313 v06228/m1322 v07420/m1332 v07730/\
      m1351;v01394/m346 v01741/m380;v05030/m1313 v06305/m1322 v07425/m1335 v07736/m1352;v01312\
      /m864 v02589/m870;v05019/m1313 v06354/m1322 v07432/m1334 v07743/m1351;v02669/m1295 v0318\
      6/m1304;v05560/m1315 v06722/m1324 v07794/m1338 v08094/m1358;v02575/m1295 v03157/m1304;v0\
      5518/m1315 v06682/m1324 v07730/m1338 v08085/m1355;v02685/m1295 v03170/m1304;v05595/m131\
      5 v06689/m1325 v07762/m1338 v08090/m1356;v05623/m1315 v06747/m1324 v07794/m1339 v08094/m\
      1359;v02651/m1295 v03207/m1304;v05651/m1315 v06786/m1324 v07835/m1338 v08101/m1358;v0174\
      1/m1299 v03177/m400;v07425/m1318 v09118/m1328 v10946/m1346 v11142/m1364;v01713/m1299 v03\
      127/m400;v07413/m1319 v09111/m1329 v10933/m1347 v11135/m1364;v07462/m1319 v09135/m1329 v\
      10949/m1345 v11149/m1364"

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
    3746;v01523 v01776;v05304 v06508 v07528 v08041;v00624;v02117 v03044;v01544 v01794;v05227 v0646\
    6 v07503 v08028;v01560 v01792;v05311 v06515 v07535 v08048;v02191 v03080;v05325 v06543 v07552 v\
    08054;v02939 v03475;v05740 v06910 v07981 v08197;v02834 v03387;v05698 v06868 v07923 v08168;v029\
    54 v03387;v05747 v06868 v07955 v08168;v05752 v06916 v07988 v08203;v02994 v03503;v05766 v06935 \
    v08015 v08217;v03095 v03606;v08337 v09217 v10995 v11421;v03153 v03623;v08344 v09224 v11002 v11\
    428;v08357 v09230 v11008 v11434"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 v0366\
    5/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v01523/m347 v01776/m386;v05304/m1314 v0\
    6508/m1323 v07528/m1336 v08041/m1353;v00624/m23;v02117/m865 v03044/m871;v01544/m347 v01794/m38\
    5;v05227/m1314 v06466/m1323 v07503/m1336 v08028/m1353;v01560/m347 v01792/m386;v05311/m1314 v06\
    515/m1323 v07535/m1336 v08048/m1353;v02191/m865 v03080/m908;v05325/m1314 v06543/m1323 v07552/m\
    1336 v08054/m1353;v02939/m1296 v03475/m1305;v05740/m1316 v06910/m1326 v07981/m1340 v08197/m136\
    0;v02834/m1296 v03387/m1305;v05698/m1316 v06868/m1326 v07923/m1340 v08168/m1360;v02954/m1297 v\
    03387/m1306;v05747/m1317 v06868/m1327 v07955/m1340 v08168/m1361;v05752/m1316 v06916/m1326 v079\
    88/m1340 v08203/m1360;v02994/m1296 v03503/m1305;v05766/m1316 v06935/m1326 v08015/m1340 v08217/\
    m1360;v03095/m1300 v03606/m1310;v08337/m1320 v09217/m1330 v10995/m1349 v11421/m1365;v03153/m13\
    00 v03623/m1308;v08344/m1320 v09224/m1330 v11002/m1349 v11428/m1365;v08357/m1320 v09230/m1330 \
    v11008/m1349 v11434/m1365"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows024From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v01\
      544 v01794;v05227 v06466 v07503 v08028;v00598;v02038 v03025;v01526 v01779;v05213 v06459 \
      v07497 v08022;v01563 v01794;v05234 v06473 v07503 v08028;v02075 v03040;v05248 v06501 v075\
      22 v08035;v02834 v03387;v05698 v06868 v07923 v08168;v02800 v03350;v05686 v06855 v07911 v\
      08157;v02855 v03367;v05705 v06862 v07917 v08163;v05712 v06875 v07923 v08168;v02897 v0345\
      8;v05726 v06903 v07943 v08191;v03153 v03623;v08344 v09224 v11002 v11428;v03095 v03606;v0\
      8337 v09217 v10995 v11421;v08357 v09230 v11008 v11434"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m37\
      2 v03746/m411;v03561/m372 v03730/m411;v01544/m347 v01794/m385;v05227/m1314 v06466/m1323 \
      v07503/m1336 v08028/m1353;v00598/m24;v02038/m865 v03025/m908;v01526/m348 v01779/m387;v05\
      213/m1314 v06459/m1323 v07497/m1336 v08022/m1353;v01563/m348 v01794/m390;v05234/m1314 v0\
      6473/m1323 v07503/m1337 v08028/m1354;v02075/m865 v03040/m908;v05248/m1314 v06501/m1323 v\
      07522/m1336 v08035/m1353;v02834/m1296 v03387/m1305;v05698/m1316 v06868/m1326 v07923/m134\
      0 v08168/m1360;v02800/m1296 v03350/m1305;v05686/m1316 v06855/m1326 v07911/m1340 v08157/m\
      1360;v02855/m1296 v03367/m1305;v05705/m1316 v06862/m1326 v07917/m1340 v08163/m1360;v0571\
      2/m1316 v06875/m1326 v07923/m1341 v08168/m1362;v02897/m1296 v03458/m1305;v05726/m1316 v0\
      6903/m1326 v07943/m1340 v08191/m1360;v03153/m1300 v03623/m1308;v08344/m1320 v09224/m133\
      0 v11002/m1349 v11428/m1365;v03095/m1301 v03606/m1311;v08337/m1321 v09217/m1331 v10995/m\
      1350 v11421/m1366;v08357/m1321 v09230/m1331 v11008/m1350 v11434/m1366"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v01465 v01760;v05269 \
    v06417 v07485 v07898;v00563;v02096 v02871;v01468 v01763;v05220 v06410 v07479 v07892;v01486 v01\
    760;v05276 v06424 v07485 v07898;v02171 v02913;v05290 v06452 v07492 v07905;v02855 v03318;v0570\
    5 v06824 v07885 v08147;v02815 v03301;v05693 v06817 v07873 v08141;v02834 v03301;v05698 v06817 v\
    07879 v08141;v05712 v06830 v07885 v08147;v02918 v03330;v05733 v06849 v07905 v08153;v03203 v035\
    71;v08350 v09184 v10976 v11281;v03203 v03571;v08350 v09184 v10976 v11281;v08398 v09191 v10983 \
    v11288"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m374 v03\
    686/m410;v01465/m347 v01760/m386;v05269/m1314 v06417/m1323 v07485/m1336 v07898/m1353;v00563/m2\
    4;v02096/m865 v02871/m871;v01468/m348 v01763/m387;v05220/m1314 v06410/m1323 v07479/m1336 v0789\
    2/m1353;v01486/m347 v01760/m388;v05276/m1314 v06424/m1323 v07485/m1337 v07898/m1354;v02171/m90\
    6 v02913/m871;v05290/m1314 v06452/m1323 v07492/m1336 v07905/m1353;v02855/m1297 v03318/m1305;v0\
    5705/m1317 v06824/m1326 v07885/m1340 v08147/m1360;v02815/m1297 v03301/m1305;v05693/m1317 v0681\
    7/m1326 v07873/m1340 v08141/m1360;v02834/m1297 v03301/m1306;v05698/m1317 v06817/m1327 v07879/m\
    1340 v08141/m1361;v05712/m1317 v06830/m1326 v07885/m1341 v08147/m1362;v02918/m1297 v03330/m130\
    7;v05733/m1317 v06849/m1326 v07905/m1340 v08153/m1360;v03203/m1300 v03571/m1308;v08350/m1320 v\
    09184/m1330 v10976/m1349 v11281/m1365;v03203/m1301 v03571/m1309;v08350/m1321 v09184/m1331 v109\
    76/m1350 v11281/m1366;v08398/m1320 v09191/m1330 v10983/m1349 v11288/m1365"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows032From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v01581 v01808;v05332 v06536 v0754\
    1 v08001;v00665;v02138 v02964;v01605 v01822;v05255 v06494 v07515 v07994;v01639 v01820;v05360 v\
    06571 v07547 v08008;v02187 v02985;v05395 v06641 v07552 v08015;v03015 v03487;v05773 v06929 v080\
    01 v08208;v02918 v03437;v05733 v06896 v07936 v08184;v02994 v03437;v05766 v06896 v07968 v08184;\
    v05790 v06954 v08008 v08213;v03085 v03499;v05816 v06999 v08054 v08217;v03113 v03564;v08364 v09\
    244 v11015 v11360;v03166 v03585;v08378 v09251 v11021 v11367;v08424 v09284 v11026 v11374"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v01581/m347 v0\
    1808/m386;v05332/m1314 v06536/m1323 v07541/m1336 v08001/m1353;v00665/m25;v02138/m865 v02964/m9\
    08;v01605/m348 v01822/m466;v05255/m1314 v06494/m1323 v07515/m1336 v07994/m1353;v01639/m347 v01\
    820/m388;v05360/m1314 v06571/m1323 v07547/m1337 v08008/m1353;v02187/m906 v02985/m908;v05395/m1\
    314 v06641/m1323 v07552/m1380 v08015/m1353;v03015/m1296 v03487/m1307;v05773/m1316 v06929/m132\
    6 v08001/m1340 v08208/m1360;v02918/m1296 v03437/m1305;v05733/m1316 v06896/m1326 v07936/m1340 v\
    08184/m1360;v02994/m1297 v03437/m1306;v05766/m1317 v06896/m1327 v07968/m1340 v08184/m1361;v057\
    90/m1317 v06954/m1326 v08008/m1341 v08213/m1362;v03085/m1297 v03499/m1307;v05816/m1317 v06999/\
    m1326 v08054/m1340 v08217/m1389;v03113/m1367 v03564/m1310;v08364/m1320 v09244/m1330 v11015/m13\
    49 v11360/m1365;v03166/m1367 v03585/m1310;v08378/m1321 v09251/m1331 v11021/m1350 v11367/m1365;\
    v08424/m1320 v09284/m1330 v11026/m1382 v11374/m1365"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v01602 v01822;v05318 v06522 v07515 v07936;v0064\
    7;v02055 v02867;v01584 v01811;v05241 v06480 v07510 v07930;v01642 v01822;v05346 v06557 v07515 v\
    07936;v02071 v02888;v05374 v06606 v07522 v07943;v02973 v03432;v05759 v06922 v07994 v08184;v028\
    76 v03403;v05719 v06882 v07930 v08175;v02973 v03416;v05759 v06889 v07962 v08180;v05785 v06947 \
    v07994 v08184;v03049 v03453;v05802 v06986 v08035 v08191;v03166 v03585;v08378 v09251 v11021 v11\
    367;v03113 v03564;v08364 v09244 v11015 v11360;v08424 v09284 v11026 v11374"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v01602/m347 v01822/m385;v05318/m1314 \
    v06522/m1323 v07515/m1380 v07936/m1353;v00647/m26;v02055/m906 v02867/m908;v01584/m348 v01811/m\
    387;v05241/m1314 v06480/m1323 v07510/m1336 v07930/m1353;v01642/m348 v01822/m390;v05346/m1314 v\
    06557/m1323 v07515/m1381 v07936/m1354;v02071/m906 v02888/m908;v05374/m1314 v06606/m1323 v07522\
    /m1380 v07943/m1353;v02973/m1296 v03432/m1307;v05759/m1316 v06922/m1326 v07994/m1340 v08184/m1\
    389;v02876/m1296 v03403/m1307;v05719/m1316 v06882/m1326 v07930/m1340 v08175/m1360;v02973/m129\
    7 v03416/m1307;v05759/m1317 v06889/m1327 v07962/m1340 v08180/m1361;v05785/m1317 v06947/m1326 v\
    07994/m1341 v08184/m1390;v03049/m1296 v03453/m1307;v05802/m1316 v06986/m1326 v08035/m1340 v081\
    91/m1389;v03166/m1368 v03585/m1311;v08378/m1320 v09251/m1330 v11021/m1349 v11367/m1366;v03113/\
    m1368 v03564/m1311;v08364/m1321 v09244/m1331 v11015/m1350 v11360/m1366;v08424/m1321 v09284/m13\
    31 v11026/m1383 v11374/m1366"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows032From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00728 v00943;v03815 v04101 v04820 v05619;v00155;v0078\
      4 v01327;v00743 v00959;v03804 v04083 v04768 v05556;v00739 v00906;v03821 v04106 v04800 v0\
      5591;v00858 v01406;v03827 v04113 v04826 v05640;v00955 v01633;v03857 v04183 v04888 v05782\
      \x3bv00923 v01575;v03847 v04165 v04872 v05755;v00922 v01496;v03846 v04141 v04870 v05714;\
      v03862 v04188 v04871 v05754;v00983 v01654;v03867 v04195 v04892 v05792;v01289 v01706;v040\
      70 v04320 v07247 v07782;v01306 v01723;v04076 v04327 v07253 v07789;v04082 v04332 v07227 v\
      07756"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00728/m238 v00943/m59;v03815/m1142 v04101/m1159 v04820/m117\
    1 v05619/m1183;v00155/m2;v00784/m49 v01327/m67;v00743/m27 v00959/m59;v03804/m1142 v04083/m115\
    8 v04768/m1171 v05556/m1183;v00739/m238 v00906/m60;v03821/m1143 v04106/m1159 v04800/m1172 v055\
    91/m1183;v00858/m49 v01406/m67;v03827/m1142 v04113/m1158 v04826/m1171 v05640/m1183;v00955/m52 \
    v01633/m70;v03857/m1149 v04183/m1163 v04888/m1178 v05782/m1185;v00923/m51 v01575/m69;v03847/m1\
    147 v04165/m1162 v04872/m1173 v05755/m1184;v00922/m52 v01496/m70;v03846/m1149 v04141/m1163 v04\
    870/m1178 v05714/m1185;v03862/m1371 v04188/m1163 v04871/m1379 v05754/m1185;v00983/m52 v01654/m\
    69;v03867/m1149 v04195/m1162 v04892/m1178 v05792/m1185;v01289/m55 v01706/m72;v04070/m1154 v043\
    20/m1167 v07247/m1179 v07782/m1186;v01306/m55 v01723/m71;v04076/m1154 v04327/m1166 v07253/m117\
    9 v07789/m1186;v04082/m1155 v04332/m1167 v07227/m1180 v07756/m1186"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15959 v16144 v16271 v16563 v16271 v16563 v18289 v18723 v16\
    412 v21697 v18040 v22205 v18040 v22205 v25655 v26298;v00784;v03881 v04502 v05007 v06227;v0380\
    4 v04083 v04768 v05556;v15957 v16141 v16262 v16552 v16262 v16552 v18279 v18711 v16401 v21693 v\
    18022 v22192 v18022 v22192 v25643 v26293;v03821 v04082 v04800 v05514;v15960 v16145 v16267 v165\
    58 v16272 v16564 v18284 v18717 v16410 v21688 v18029 v22184 v18035 v22199 v25649 v26285;v03896 \
    v04531 v05035 v06311;v15961 v16146 v16274 v16568 v16273 v16565 v18290 v18725 v16406 v21699 v18\
    042 v22210 v18041 v22208 v25656 v26301;v04029 v04601 v05345 v06556;v15984 v16158 v16365 v1662\
    9 v16322 v16600 v18328 v18770 v16763 v21722 v18268 v22380 v18185 v22305 v25713 v26354;v03985 v\
    04577 v05240 v06479;v15977 v16154 v16350 v16619 v16307 v16589 v18310 v18749 v16747 v21717 v182\
    56 v22368 v18159 v22292 v25699 v26347;v04010 v04577 v05282 v06430;v15981 v16154 v16361 v16619 \
    v16313 v16582 v18302 v18740 v16759 v21717 v18263 v22368 v18174 v22284 v25707 v26320;v15985 v16\
    159 v16356 v16625 v16323 v16601 v18317 v18757 v16754 v21711 v18256 v22360 v18180 v22299 v2569\
    9 v26330;v04042 v04612 v05352 v06563;v15986 v16160 v16368 v16633 v16324 v16602 v18329 v18772 v\
    16764 v21724 v18270 v22384 v18186 v22308 v25714 v26357;v05018 v06262 v07444 v07846;v16266 v165\
    57 v18282 v18715 v17062 v17328 v20218 v20478 v22097 v25171 v27482 v28560 v24780 v25386 v29726 \
    v30015;v05000 v06220 v07419 v07833;v16261 v16551 v18278 v18710 v17057 v17322 v20207 v20465 v22\
    082 v25165 v27475 v28545 v24759 v25374 v29711 v30009;v16267 v16558 v18283 v18716 v17064 v1733\
    0 v20213 v20472 v22099 v25158 v27467 v28536 v24774 v25381 v29702 v29991"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15959/m1401 v16144/m1410 v16271/m1420 v16563/m1424 v1\
      6271/m1429 v16563/m1434 v18289/m1439 v18723/m1442 v16412/m1445 v21697/m1452 v18040/m146\
      0 v22205/m1464 v18040/m1468 v22205/m1471 v25655/m1474 v26298/m1479;v00784/m239;v03881/m1\
      372 v04502/m1384 v05007/m1393 v06227/m1398;v03804/m300 v04083/m324 v04768/m1391 v05556/m\
      1397;v15957/m1401 v16141/m1410 v16262/m1420 v16552/m1424 v16262/m1429 v16552/m1434 v1827\
      9/m1439 v18711/m1442 v16401/m1445 v21693/m1452 v18022/m1460 v22192/m1464 v18022/m1468 v2\
      2192/m1471 v25643/m1474 v26293/m1479;v03821/m1369 v04082/m1378 v04800/m1392 v05514/m1397\
      \x3bv15960/m1402 v16145/m1411 v16267/m1420 v16558/m1424 v16272/m1429 v16564/m1434 v18284\
      /m1439 v18717/m1442 v16410/m1446 v21688/m1453 v18029/m1460 v22184/m1464 v18035/m1468 v22\
      199/m1471 v25649/m1475 v26285/m1479;v03896/m1373 v04531/m1385 v05035/m1394 v06311/m1398;\
      v15961/m1403 v16146/m1412 v16274/m1420 v16568/m1424 v16273/m1429 v16565/m1434 v18290/m14\
      39 v18725/m1442 v16406/m1447 v21699/m1454 v18042/m1460 v22210/m1464 v18041/m1468 v22208/\
      m1471 v25656/m1475 v26301/m1479;v04029/m1375 v04601/m1386 v05345/m1395 v06556/m1399;v159\
      84/m1405 v16158/m1414 v16365/m1421 v16629/m1425 v16322/m1431 v16600/m1436 v18328/m1440 v\
      18770/m1443 v16763/m1448 v21722/m1455 v18268/m1461 v22380/m1465 v18185/m1469 v22305/m147\
      2 v25713/m1476 v26354/m1480;v03985/m1375 v04577/m1386 v05240/m1395 v06479/m1399;v15977/m\
      1405 v16154/m1414 v16350/m1421 v16619/m1425 v16307/m1431 v16589/m1436 v18310/m1440 v1874\
      9/m1443 v16747/m1448 v21717/m1455 v18256/m1461 v22368/m1465 v18159/m1469 v22292/m1472 v2\
      5699/m1476 v26347/m1480;v04010/m1375 v04577/m1387 v05282/m1395 v06430/m1399;v15981/m140\
      5 v16154/m1416 v16361/m1421 v16619/m1426 v16313/m1431 v16582/m1436 v18302/m1440 v18740/m\
      1443 v16759/m1448 v21717/m1457 v18263/m1462 v22368/m1466 v18174/m1469 v22284/m1472 v2570\
      7/m1477 v26320/m1480;v15985/m1406 v16159/m1415 v16356/m1421 v16625/m1425 v16323/m1431 v1\
      6601/m1436 v18317/m1440 v18757/m1443 v16754/m1449 v21711/m1456 v18256/m1462 v22360/m146\
      5 v18180/m1469 v22299/m1472 v25699/m1477 v26330/m1480;v04042/m1375 v04612/m1386 v05352/m\
      1395 v06563/m1399;v15986/m1405 v16160/m1414 v16368/m1421 v16633/m1425 v16324/m1431 v1660\
      2/m1436 v18329/m1440 v18772/m1443 v16764/m1448 v21724/m1455 v18270/m1461 v22384/m1465 v1\
      8186/m1469 v22308/m1472 v25714/m1476 v26357/m1480;v05018/m1376 v06262/m1388 v07444/m139\
      6 v07846/m1400;v16266/m1408 v16557/m1418 v18282/m1422 v18715/m1427 v17062/m1433 v17328/m\
      1438 v20218/m1441 v20478/m1444 v22097/m1450 v25171/m1458 v27482/m1463 v28560/m1467 v2478\
      0/m1470 v25386/m1473 v29726/m1478 v30015/m1481;v05000/m1376 v06220/m1388 v07419/m1396 v0\
      7833/m1400;v16261/m1408 v16551/m1418 v18278/m1422 v18710/m1427 v17057/m1433 v17322/m143\
      8 v20207/m1441 v20465/m1444 v22082/m1450 v25165/m1458 v27475/m1463 v28545/m1467 v24759/m\
      1470 v25374/m1473 v29711/m1478 v30009/m1481;v16267/m1409 v16558/m1419 v18283/m1423 v1871\
      6/m1428 v17064/m1433 v17330/m1438 v20213/m1441 v20472/m1444 v22099/m1451 v25158/m1459 v2\
      7467/m1463 v28536/m1467 v24774/m1470 v25381/m1473 v29702/m1478 v29991/m1481"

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

end EN.Certificate.ReplayGluingRows.Block018.Rows032From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block018 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block018



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block018.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block018.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block018.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block018.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block018.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block018.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block018.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block018.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block018
end
end
