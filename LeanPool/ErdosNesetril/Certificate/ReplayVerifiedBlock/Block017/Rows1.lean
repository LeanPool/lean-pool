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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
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
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block016Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock017.B0004

/-! Check a group of gluing witnesses for block 017. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows000From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v00012;v00047;v00027;v00113;v00056;v00137;v00137;v00017;v00161;v00048;v00180;v00180;v0026\
      9;v00328;v00304;v00363;v00013;v00215;v00048;v00180;v00250;v00398;v00328;v00328;v00422;v0\
      0470;v00489;v00489;v00513;v00575;v00610;v00540;v00634;v00658;v00317;v00892;v00904;v00383\
      \x3bv00925;v00021;v00167;v00749;v00049;v00190;v00786;v00200;v00765;v00279;v01107;v00338;\
      v01141;v00308;v01120;v00373;v01120;v01141;v00028;v00235"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v00012/m0;v00047/m0;v00027/m0;v00113/m2;v00056/m0;v00137/m2;v00137/m3;v00017/m0;v00161/m8\
      \x3bv00048/m1;v00180/m8;v00180/m9;v00269/m10;v00328/m10;v00304/m10;v00363/m10;v00013/m0;\
      v00215/m12;v00048/m0;v00180/m12;v00250/m12;v00398/m14;v00328/m14;v00328/m15;v00422/m14;v\
      00470/m19;v00489/m16;v00489/m19;v00513/m19;v00575/m23;v00610/m23;v00540/m23;v00634/m23;v\
      00658/m23;v00317/m10;v00892/m42;v00904/m119;v00383/m10;v00925/m42;v00021/m0;v00167/m8;v0\
      0749/m122;v00049/m1;v00190/m8;v00786/m122;v00200/m9;v00765/m122;v00279/m10;v01107/m124;v\
      00338/m10;v01141/m124;v00308/m11;v01120/m124;v00373/m10;v01120/m125;v01141/m125;v00028/m\
      0;v00235/m12"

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
    3;v00489;v00610;v00575;v00540;v00658;v00634;v00348;v00904;v00957;v00435;v00969;v00049;v00190;v\
    00786;v00014;v00225;v00860;v00256;v00839;v00338;v01141;v00402;v01238;v00332;v01183;v00426;v012\
    17;v01259;v00057;v00200"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v00012/m1;v00056/m0;v00137/m2;v00027/m1;v00113/m4;v00137/m7;v00048/m1;v00180/m8;v00013/m\
      1;v00215/m8;v00250/m8;v00328/m10;v00398/m10;v00328/m11;v00422/m10;v00048/m0;v00180/m12;v\
      00017/m1;v00161/m12;v00180/m13;v00328/m14;v00269/m14;v00304/m14;v00363/m14;v00489/m16;v0\
      0470/m20;v00513/m21;v00489/m20;v00610/m23;v00575/m24;v00540/m24;v00658/m24;v00634/m24;v0\
      0348/m11;v00904/m120;v00957/m42;v00435/m10;v00969/m42;v00049/m1;v00190/m8;v00786/m122;v0\
      0014/m1;v00225/m8;v00860/m122;v00256/m8;v00839/m122;v00338/m10;v01141/m124;v00402/m11;v0\
      1238/m124;v00332/m11;v01183/m124;v00426/m11;v01217/m125;v01259/m124;v00057/m0;v00200/m12"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows000From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v00037;v00126;v00062;v00150;v00150;v00031;v00167;v00057;v00200;v00190;v00289;v00348;v00317;v\
    00383;v00028;v00235;v00057;v00200;v00256;v00411;v00348;v00348;v00435;v00474;v00502;v00490;v005\
    14;v00595;v00623;v00560;v00644;v00664;v00324;v00900;v00919;v00393;v00936;v00034;v00177;v00756;\
    v00058;v00206;v00793;v00206;v00775;v00295;v01114;v00354;v01156;v00320;v01135;v00389;v01130;v01\
    151;v00038;v00245"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v00037/m0;v00126/m2;v00062/m0;v00150/m2;v00150/m3;v00031/m0;v00167/m9;v00057/m1;v00200/m8;v0\
    0190/m9;v00289/m10;v00348/m10;v00317/m10;v00383/m10;v00028/m0;v00235/m12;v00057/m0;v00200/m12;\
    v00256/m13;v00411/m14;v00348/m14;v00348/m15;v00435/m14;v00474/m19;v00502/m16;v00490/m21;v00514\
    /m22;v00595/m23;v00623/m23;v00560/m23;v00644/m25;v00664/m26;v00324/m10;v00900/m42;v00919/m119;\
    v00393/m10;v00936/m42;v00034/m0;v00177/m8;v00756/m122;v00058/m1;v00206/m8;v00793/m122;v00206/m\
    9;v00775/m122;v00295/m10;v01114/m125;v00354/m10;v01156/m124;v00320/m11;v01135/m124;v00389/m10;\
    v01130/m125;v01151/m125;v00038/m0;v00245/m12"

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
      1 v01791;v01462 v01759;v01578 v01807;v01599 v01819;v00900 v01477;v03839 v04132 v04863 v0\
      5705;v03843 v04161 v04858 v05747;v00936 v01593;v03849 v04168 v04874 v05773;v00123;v0075\
      6 v01278;v03873 v04990 v04990 v07407;v00144;v00775 v01315;v03876 v05001 v05001 v07432;v0\
      0793 v01336;v03876 v04994 v05001 v07413;v00883 v01526;v03967 v05213 v05490 v08337;v0091\
      4 v01563;v03979 v05234 v05511 v08357;v00896 v01468;v03973 v05220 v05504 v08350;v00932 v0\
      1584;v03986 v05241 v05525 v08364;v03992 v05248 v05518 v08371;v00127;v00817 v01383"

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
      819/m76;v00900/m45 v01477/m65;v03839/m93 v04132/m103 v04863/m112 v05705/m118;v03843/m75\
      1 v04161/m759 v04858/m764 v05747/m118;v00936/m45 v01593/m65;v03849/m93 v04168/m103 v0487\
      4/m112 v05773/m117;v00123/m2;v00756/m43 v01278/m63;v03873/m754 v04990/m761 v04990/m766 v\
      07407/m769;v00144/m4;v00775/m43 v01315/m63;v03876/m754 v05001/m761 v05001/m766 v07432/m7\
      69;v00793/m43 v01336/m63;v03876/m756 v04994/m762 v05001/m767 v07413/m769;v00883/m45 v015\
      26/m65;v03967/m757 v05213/m763 v05490/m768 v08337/m771;v00914/m45 v01563/m65;v03979/m75\
      7 v05234/m763 v05511/m768 v08357/m771;v00896/m47 v01468/m65;v03973/m757 v05220/m763 v055\
      04/m768 v08350/m771;v00932/m45 v01584/m65;v03986/m757 v05241/m763 v05525/m768 v08364/m77\
      1;v03992/m757 v05248/m763 v05518/m768 v08371/m771;v00127/m3;v00817/m49 v01383/m67"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows000From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v00037;v00126;v00150;v00057;v00200;v00028;v00235;v00256;v00348;v00411;v00348;v00435;v\
      00057;v00200;v00031;v00167;v00190;v00348;v00289;v00317;v00383;v00502;v00474;v00514;v0049\
      0;v00623;v00595;v00560;v00664;v00644;v00358;v00919;v00965;v00442;v00980;v00058;v00206;v0\
      0793;v00029;v00241;v00867;v00266;v00849;v00354;v01156;v00414;v01253;v00351;v01198;v00438\
      \x3bv01227;v01266;v00063;v00210"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v00037/m1;v00126/m4;v00150/m7;v00057/m1;v00200/m8;v00028/m1;v00235/m8;v00256/m9;v0034\
      8/m10;v00411/m10;v00348/m11;v00435/m10;v00057/m0;v00200/m12;v00031/m1;v00167/m13;v00190/\
      m13;v00348/m14;v00289/m14;v00317/m14;v00383/m14;v00502/m16;v00474/m20;v00514/m21;v00490/\
      m22;v00623/m23;v00595/m24;v00560/m24;v00664/m25;v00644/m26;v00358/m11;v00919/m120;v00965\
      /m42;v00442/m10;v00980/m42;v00058/m1;v00206/m8;v00793/m122;v00029/m1;v00241/m8;v00867/m1\
      22;v00266/m8;v00849/m122;v00354/m10;v01156/m124;v00414/m11;v01253/m124;v00351/m11;v01198\
      /m124;v00438/m11;v01227/m125;v01266/m125;v00063/m0;v00210/m12"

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
      9;v01599 v01819;v01578 v01807;v00919 v01494;v03843 v04138 v04868 v05712;v03859 v04186 v0\
      4868 v05752;v00980 v01651;v03864 v04191 v04890 v05790;v00144;v00775 v01315;v03876 v0500\
      1 v05001 v07432;v00115;v00812 v01375;v03882 v05044 v05044 v07469;v00849 v01394;v03893 v0\
      5030 v05051 v07462;v00914 v01563;v03979 v05234 v05511 v08357;v00947 v01623;v04023 v0533\
      9 v05616 v08418;v00910 v01486;v04004 v05276 v05588 v08398;v00975 v01642;v04036 v05346 v0\
      5630 v08424;v04043 v05353 v05623 v08431;v00153;v00780 v01324"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v00726/m30 v00941/m61;v00737/m34 v00904/m62;v00141/m4;v00765/m43 v01309/m63;v00114/m6;v00\
    802/m43 v01372/m63;v00839/m43 v01388/m63;v00904/m45 v01557/m65;v00941/m45 v01620/m65;v00904/m4\
    7 v01483/m65;v00969/m45 v01636/m65;v00141/m2;v00765/m49 v01309/m67;v00119/m4;v00749/m49 v01272\
    /m67;v00786/m49 v01330/m67;v00904/m51 v01557/m69;v00876/m51 v01520/m69;v00892/m51 v01462/m69;v\
    00925/m51 v01578/m69;v01293/m55 v01710/m71;v01272/m56 v01694/m73;v01351/m56 v01738/m73;v01330/\
    m56 v01726/m73;v01541/m57 v01791/m76;v01520/m58 v01775/m78;v01462/m58 v01759/m78;v01599/m58 v0\
    1819/m78;v01578/m58 v01807/m78;v00919/m47 v01494/m65;v03843/m708 v04138/m103 v04868/m713 v0571\
    2/m118;v03859/m750 v04186/m103 v04868/m765 v05752/m118;v00980/m45 v01651/m65;v03864/m93 v04191\
    /m103 v04890/m112 v05790/m118;v00144/m4;v00775/m43 v01315/m63;v03876/m754 v05001/m761 v05001/m\
    766 v07432/m769;v00115/m6;v00812/m43 v01375/m64;v03882/m754 v05044/m761 v05044/m766 v07469/m76\
    9;v00849/m43 v01394/m63;v03893/m754 v05030/m762 v05051/m766 v07462/m769;v00914/m45 v01563/m65;\
    v03979/m757 v05234/m763 v05511/m768 v08357/m771;v00947/m47 v01623/m66;v04023/m757 v05339/m763 \
    v05616/m768 v08418/m771;v00910/m47 v01486/m66;v04004/m757 v05276/m763 v05588/m768 v08398/m771;\
    v00975/m47 v01642/m65;v04036/m757 v05346/m763 v05630/m768 v08424/m771;v04043/m757 v05353/m763 \
    v05623/m768 v08431/m771;v00153/m2;v00780/m49 v01324/m67"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows000From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v00737 v00892;v00141;v00765 v01293;v00138;v00823 v01309;v00839 v01351;v00904 v01541;v009\
    57 v01557;v00904 v01462;v00969 v01599;v00138;v00823 v01309;v00141;v00765 v01293;v00839 v01351;\
    v00957 v01557;v00904 v01541;v00904 v01462;v00969 v01599;v01309 v01710;v01309 v01710;v01388 v01\
    738;v01388 v01738;v01557 v01791;v01557 v01791;v01483 v01759;v01636 v01819;v01636 v01819;v0091\
    9 v01477;v03843 v04132 v04858 v05693;v03859 v04161 v04863 v05705;v00980 v01614;v03864 v04174 v\
    04880 v05733;v00144;v00775 v01296;v03876 v04994 v04994 v07420;v00139;v00830 v01312;v03888 v050\
    19 v05019 v07432;v00849 v01354;v03893 v05026 v05030 v07425;v00914 v01544;v03979 v05227 v05497 \
    v08344;v00961 v01560;v04030 v05311 v05553 v08357;v00910 v01465;v04004 v05269 v05546 v08350;v00\
    975 v01602;v04036 v05318 v05567 v08378;v04043 v05325 v05560 v08385;v00151;v00834 v01324"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v00737/m35 v00892/m59;v00141/m5;v00765/m44 v01293/m63;v00138/m7;v00823/m43 v01309/m\
      64;v00839/m44 v01351/m64;v00904/m46 v01541/m65;v00957/m45 v01557/m66;v00904/m48 v01462/m\
      66;v00969/m46 v01599/m66;v00138/m3;v00823/m49 v01309/m68;v00141/m7;v00765/m50 v01293/m67\
      \x3bv00839/m50 v01351/m68;v00957/m51 v01557/m70;v00904/m53 v01541/m69;v00904/m54 v01462/\
      m70;v00969/m53 v01599/m70;v01309/m55 v01710/m72;v01309/m56 v01710/m75;v01388/m55 v01738/\
      m74;v01388/m56 v01738/m75;v01557/m57 v01791/m77;v01557/m58 v01791/m80;v01483/m57 v01759/\
      m79;v01636/m57 v01819/m79;v01636/m58 v01819/m80;v00919/m48 v01477/m66;v03843/m753 v04132\
      /m104 v04858/m712 v05693/m118;v03859/m752 v04161/m760 v04863/m113 v05705/m117;v00980/m4\
      6 v01614/m66;v03864/m94 v04174/m104 v04880/m113 v05733/m117;v00144/m5;v00775/m44 v01296/\
      m64;v03876/m755 v04994/m761 v04994/m766 v07420/m769;v00139/m7;v00830/m43 v01312/m64;v038\
      88/m754 v05019/m761 v05019/m766 v07432/m770;v00849/m44 v01354/m64;v03893/m755 v05026/m76\
      1 v05030/m766 v07425/m770;v00914/m46 v01544/m66;v03979/m758 v05227/m763 v05497/m768 v083\
      44/m771;v00961/m47 v01560/m66;v04030/m757 v05311/m763 v05553/m768 v08357/m772;v00910/m4\
      8 v01465/m66;v04004/m758 v05269/m763 v05546/m768 v08350/m772;v00975/m48 v01602/m66;v0403\
      6/m758 v05318/m763 v05567/m768 v08378/m772;v04043/m758 v05325/m763 v05560/m768 v08385/m7\
      72;v00151/m3;v00834/m49 v01324/m68"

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
      0544;v00638;v00659;v00320;v00896;v00914;v00389;v00932;v00024;v00173;v00760;v00050;v00196\
      \x3bv00797;v00210;v00780;v00285;v01114;v00344;v01151;v00311;v01130;v00379;v01135;v01156;\
      v00032;v00236"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v00021/m0;v00167/m8;v00049/m1;v00190/m8;v00200/m9;v00279/m10;v00338/m10;v00308/m11;v003\
    73/m10;v00018/m0;v00216/m12;v00052/m0;v00181/m12;v00251/m12;v00399/m14;v00329/m14;v00329/m15;v\
    00423/m14;v00474/m16;v00490/m17;v00502/m19;v00514/m18;v00579/m23;v00611/m24;v00544/m23;v00638/\
    m23;v00659/m26;v00320/m11;v00896/m120;v00914/m119;v00389/m10;v00932/m42;v00024/m0;v00173/m8;v0\
    0760/m122;v00050/m1;v00196/m8;v00797/m122;v00210/m9;v00780/m122;v00285/m10;v01114/m124;v00344/\
    m10;v01151/m124;v00311/m11;v01130/m124;v00379/m10;v01135/m125;v01156/m125;v00032/m0;v00236/m12"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows000From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows008From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v00749 v01832;v00190;v00786 v01848;v00765 v01864;v01107 v02028;v01141 v02065;v011\
      20 v02049;v01120 v02086;v00162;v00997 v02513;v00181;v01039 v02526;v01052 v02539;v01832 v\
      02620;v01864 v02641;v01864 v02565;v01885 v02675;v01272 v02620;v01330 v02696;v01293 v0256\
      5;v01351 v02662;v02028 v03021;v02107 v03034;v02086 v02861;v02049 v02861;v02128 v02958;v0\
      1135 v02060;v03973 v04566 v05504 v06662;v03979 v04571 v05497 v06668;v01130 v02101;v0398\
      6 v04578 v05525 v06703;v00173;v00760 v01839;v03795 v04751 v04751 v07129;v00196;v00797 v0\
      1855;v03806 v04770 v04770 v07149;v00780 v01874;v03800 v04757 v04764 v07135;v01114 v02038\
      \x3bv03967 v05213 v06069 v08656;v01151 v02075;v03992 v05248 v06081 v08670;v01130 v02055;\
      v03986 v05241 v06075 v08663;v01135 v02096;v03973 v05220 v06094 v08684;v03979 v05234 v060\
      87 v08691;v00170;v01003 v02516"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v00749/m122 v01832/m155;v00190/m8;v00786/m122 v01848/m155;v00765/m123 v01864/m156;v011\
    07/m126 v02028/m159;v01141/m126 v02065/m159;v01120/m126 v02049/m159;v01120/m127 v02086/m159;v0\
    0162/m8;v00997/m130 v02513/m166;v00181/m8;v01039/m130 v02526/m167;v01052/m130 v02539/m169;v018\
    32/m134 v02620/m175;v01864/m134 v02641/m175;v01864/m135 v02565/m175;v01885/m134 v02675/m175;v0\
    1272/m143 v02620/m180;v01330/m143 v02696/m180;v01293/m143 v02565/m180;v01351/m143 v02662/m180;\
    v02028/m147 v03021/m184;v02107/m147 v03034/m184;v02086/m147 v02861/m184;v02049/m147 v02861/m18\
    5;v02128/m147 v02958/m185;v01135/m126 v02060/m159;v03973/m202 v04566/m215 v05504/m225 v06662/m\
    234;v03979/m774 v04571/m786 v05497/m225 v06668/m234;v01130/m127 v02101/m159;v03986/m202 v04578\
    /m215 v05525/m225 v06703/m234;v00173/m8;v00760/m122 v01839/m155;v03795/m777 v04751/m793 v04751\
    /m801 v07129/m808;v00196/m8;v00797/m122 v01855/m155;v03806/m777 v04770/m793 v04770/m801 v07149\
    /m808;v00780/m123 v01874/m156;v03800/m778 v04757/m794 v04764/m801 v07135/m808;v01114/m126 v020\
    38/m159;v03967/m780 v05213/m796 v06069/m803 v08656/m811;v01151/m126 v02075/m159;v03992/m780 v0\
    5248/m796 v06081/m803 v08670/m811;v01130/m126 v02055/m160;v03986/m780 v05241/m796 v06075/m803 \
    v08663/m811;v01135/m127 v02096/m159;v03973/m780 v05220/m796 v06094/m803 v08684/m811;v03979/m78\
    1 v05234/m796 v06087/m804 v08691/m811;v00170/m9;v01003/m130 v02516/m169"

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
    00329;v00270;v00305;v00364;v00490;v00471;v00514;v00495;v00611;v00576;v00541;v00659;v00635;v003\
    51;v00910;v00961;v00438;v00975;v00050;v00196;v00797;v00015;v00231;v00871;v00262;v00854;v00344;\
    v01151;v00405;v01248;v00335;v01193;v00429;v01232;v01266;v00060;v00201"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v00014/m1;v00225/m8;v00256/m8;v00338/m10;v00402/m11;v00332/m11;v00426/m11;v00052/m0;v\
    00181/m12;v00018/m1;v00162/m12;v00184/m13;v00329/m14;v00270/m14;v00305/m14;v00364/m14;v00490/m\
    17;v00471/m17;v00514/m17;v00495/m20;v00611/m24;v00576/m24;v00541/m24;v00659/m24;v00635/m24;v00\
    351/m11;v00910/m120;v00961/m120;v00438/m11;v00975/m120;v00050/m1;v00196/m8;v00797/m122;v00015/\
    m1;v00231/m8;v00871/m122;v00262/m8;v00854/m122;v00344/m10;v01151/m124;v00405/m11;v01248/m124;v\
    00335/m11;v01193/m124;v00429/m11;v01232/m125;v01266/m124;v00060/m0;v00201/m12"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows008From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v00860 v01901;v00839 v01917;v01141 v02065;v01238 v02149;v01183 v02065;v01217 v0\
      2165;v00181;v01039 v02526;v00216;v00997 v02513;v01018 v02526;v01864 v02641;v01954 v02717\
      \x3bv01975 v02586;v01991 v02738;v01330 v02696;v01409 v02772;v01351 v02607;v01430 v02696;\
      v02107 v03034;v02239 v03055;v02218 v02882;v02128 v02903;v02260 v03000;v01198 v02080;v040\
      04 v04571 v05588 v06675;v04030 v04602 v05553 v06716;v01227 v02176;v04036 v04607 v05630 v\
      06760;v00196;v00797 v01855;v03806 v04770 v04770 v07149;v00231;v00871 v01908;v03829 v0483\
      4 v04834 v07209;v00854 v01927;v03823 v04802 v04822 v07182;v01151 v02075;v03992 v05248 v0\
      6081 v08670;v01248 v02155;v04062 v05388 v06137 v08761;v01193 v02071;v04056 v05374 v0611\
      2 v08719;v01232 v02171;v04017 v05290 v06150 v08775;v04043 v05353 v06143 v08782;v00201;v0\
      1043 v02535"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v00860/m122 v01901/m155;v00839/m123 v01917/m156;v01141/m126 v02065/m159;v01238/m126 \
    v02149/m159;v01183/m126 v02065/m160;v01217/m127 v02165/m159;v00181/m8;v01039/m130 v02526/m167;\
    v00216/m8;v00997/m131 v02513/m170;v01018/m131 v02526/m170;v01864/m134 v02641/m175;v01954/m134 \
    v02717/m175;v01975/m134 v02586/m175;v01991/m134 v02738/m175;v01330/m143 v02696/m180;v01409/m14\
    3 v02772/m180;v01351/m144 v02607/m180;v01430/m143 v02696/m179;v02107/m147 v03034/m184;v02239/m\
    147 v03055/m184;v02218/m147 v02882/m184;v02128/m148 v02903/m185;v02260/m147 v03000/m185;v01198\
    /m126 v02080/m160;v04004/m202 v04571/m787 v05588/m225 v06675/m806;v04030/m202 v04602/m215 v055\
    53/m225 v06716/m234;v01227/m127 v02176/m159;v04036/m202 v04607/m215 v05630/m225 v06760/m234;v0\
    0196/m8;v00797/m122 v01855/m155;v03806/m777 v04770/m793 v04770/m801 v07149/m808;v00231/m8;v008\
    71/m122 v01908/m155;v03829/m777 v04834/m793 v04834/m801 v07209/m808;v00854/m123 v01927/m156;v0\
    3823/m778 v04802/m794 v04822/m801 v07182/m808;v01151/m126 v02075/m159;v03992/m780 v05248/m796 \
    v06081/m803 v08670/m811;v01248/m126 v02155/m160;v04062/m780 v05388/m796 v06137/m803 v08761/m81\
    1;v01193/m126 v02071/m160;v04056/m780 v05374/m796 v06112/m803 v08719/m811;v01232/m127 v02171/m\
    160;v04017/m780 v05290/m796 v06150/m803 v08775/m811;v04043/m781 v05353/m796 v06143/m804 v08782\
    /m811;v00201/m8;v01043/m130 v02535/m167"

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
    65 v02903;v02065 v02882;v02181 v02979;v01232 v02143;v04017 v04590 v05595 v06689;v04043 v04613 \
    v05560 v06722;v01193 v02233;v04056 v04625 v05651 v06786;v00210;v00780 v01874;v03800 v04757 v04\
    757 v07103;v00262;v00854 v01927;v03823 v04802 v04802 v07123;v00834 v01982;v03817 v04789 v0479\
    5 v07109;v01156 v02117;v03979 v05227 v06087 v08677;v01266 v02191;v04043 v05325 v06143 v08768;v\
    01227 v02134;v04036 v05318 v06118 v08726;v01198 v02228;v04004 v05269 v06175 v08810;v04030 v053\
    11 v06169 v08817;v00193;v01024 v02527"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;v00823/m122 v01975/m155;v01141/m127 v02107/m159;v01259/m126 v02181/m159;v01217/m12\
    6 v02128/m160;v01183/m127 v02218/m159;v00184/m9;v01018/m130 v02526/m171;v00251/m8;v01052/m131 \
    v02539/m168;v01094/m130 v02539/m172;v01848/m134 v02696/m175;v01917/m134 v02751/m175;v01917/m13\
    5 v02607/m175;v01938/m134 v02751/m176;v01309/m143 v02641/m180;v01388/m143 v02751/m180;v01309/m\
    144 v02586/m180;v01388/m144 v02675/m179;v02065/m147 v03034/m185;v02181/m147 v03076/m184;v02165\
    /m147 v02903/m184;v02065/m148 v02882/m185;v02181/m148 v02979/m185;v01232/m126 v02143/m160;v040\
    17/m202 v04590/m787 v05595/m225 v06689/m806;v04043/m774 v04613/m786 v05560/m225 v06722/m234;v0\
    1193/m127 v02233/m159;v04056/m202 v04625/m215 v05651/m225 v06786/m234;v00210/m9;v00780/m122 v0\
    1874/m155;v03800/m777 v04757/m793 v04757/m801 v07103/m808;v00262/m8;v00854/m122 v01927/m155;v0\
    3823/m777 v04802/m793 v04802/m801 v07123/m808;v00834/m122 v01982/m155;v03817/m777 v04789/m793 \
    v04795/m801 v07109/m808;v01156/m127 v02117/m159;v03979/m780 v05227/m796 v06087/m803 v08677/m81\
    1;v01266/m126 v02191/m159;v04043/m780 v05325/m796 v06143/m803 v08768/m811;v01227/m126 v02134/m\
    160;v04036/m780 v05318/m796 v06118/m803 v08726/m811;v01198/m127 v02228/m159;v04004/m780 v05269\
    /m796 v06175/m803 v08810/m811;v04030/m780 v05311/m796 v06169/m803 v08817/m811;v00193/m9;v01024\
    /m130 v02527/m171"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows008From000

end
